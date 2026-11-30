"""Configurazione, file I/O, editorconfig, recovery.

Funzioni:
  - load_config / save_config: gestione config.json
  - decode_bytes / encode_text: gestione codifica e fine riga
  - FileFmt: classe per metadata del formato file
  - read_file / write_atomic / write_text_file / create_text_file: I/O file
  - editorconfig / ec_eol / ec_indent_unit / ec_prepare_save: parsing .editorconfig
  - recovery_write / recovery_drop / recovery_list: recupero crash
"""

import codecs
import hashlib
import json
import os
import re
import shutil
import tempfile
import time
from pathlib import Path

# Percorsi e configurazione di default
CONFIG_PATH = Path.home() / ".config" / "cppide" / "config.json"


def load_config():
    try:
        return {**DEFAULT_CONFIG, **json.loads(CONFIG_PATH.read_text())}
    except Exception:
        return dict(DEFAULT_CONFIG)


def save_config(cfg):
    CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
    CONFIG_PATH.write_text(json.dumps(cfg, indent=2))


AUTOSAVE_MS = 5000
DEFAULT_CONFIG = {
    "base_url": "http://localhost:1234/v1",  # deve includere /v1
    "api_key": "",
    "model": "qwen2.5-coder",
    "clangd": "clangd",
    "compiler": "auto",  # auto | g++ | clang++
    "last_project": "",  # ultima cartella di progetto aperta
    "unused_vars": True,  # evidenzia le variabili non usate
    "format_on_save": False,  # clang-format al salvataggio
    "sanitizer": "none",  # none | address | thread | undefined
    "build_type": "Debug",  # Debug | RelWithDebInfo | Release
    "debug_adapter": "auto",  # auto | lldb-dap | gdb
    "asm_enabled": False,  # scheda Assembly: spenta di default perche' compila di continuo
    "asm_compiler": "auto",  # auto | g++ | clang++
    "asm_opt": "-O0",
    "asm_syntax": "intel",  # intel | att
    "asm_scope": "funzione",  # funzione | file
}

# Recovery directory per crash recovery
RECOVERY_DIR = Path.home() / ".cache" / "cppide" / "recovery"
class FileFmt:
    """Come era scritto il file su disco: il testo nell'editor ha sempre \\n, qui si ricorda il resto."""
    __slots__ = ("enc", "bom", "eol", "mixed")

    def __init__(self, enc="utf-8", bom=b"", eol="\n", mixed=False):
        self.enc, self.bom, self.eol, self.mixed = enc, bom, eol, mixed

    @property
    def label(self):
        name = {"utf-8": "UTF-8", "utf-16-le": "UTF-16 LE", "utf-16-be": "UTF-16 BE"}.get(self.enc, self.enc)
        if self.bom and self.enc == "utf-8":
            name += " BOM"
        return name + "  " + {"\n": "LF", "\r\n": "CRLF", "\r": "CR"}[self.eol]


def decode_bytes(raw, default_eol="\n"):
    """bytes -> (testo con soli \\n, FileFmt). Non perde nulla: se non e' UTF-8 usa cp1252 o latin-1."""
    bom, enc, text = b"", None, None
    for b, e in ((codecs.BOM_UTF8, "utf-8"), (codecs.BOM_UTF16_LE, "utf-16-le"), (codecs.BOM_UTF16_BE, "utf-16-be")):
        if raw.startswith(b):
            try:
                text, bom, enc = raw[len(b):].decode(e), b, e
                break
            except UnicodeDecodeError:
                pass
    if enc is None:
        if b"\0" in raw[:8192]:
            raise ValueError("sembra un file binario")
        for e in ("utf-8", "cp1252", "latin-1"):  # latin-1 decodifica qualunque byte
            try:
                text, enc = raw.decode(e), e
                break
            except UnicodeDecodeError:
                pass
    crlf = text.count("\r\n")
    lf, cr = text.count("\n") - crlf, text.count("\r") - crlf
    counts = {"\r\n": crlf, "\n": lf, "\r": cr}
    eol = max(counts, key=lambda k: (counts[k], k == "\n")) if any(counts.values()) else default_eol
    mixed = sum(1 for v in counts.values() if v) > 1
    if crlf or cr:
        text = text.replace("\r\n", "\n").replace("\r", "\n")
    return text, FileFmt(enc, bom, eol, mixed)


def encode_text(text, fmt):
    """Testo dell'editor -> bytes con fine riga e codifica originali. Se un carattere non entra nella
    codifica del file (es. un '→' incollato in un file cp1252) si passa a UTF-8: fmt.enc cambia."""
    if fmt.eol != "\n":
        text = text.replace("\n", fmt.eol)
    try:
        return fmt.bom + text.encode(fmt.enc)
    except UnicodeEncodeError:
        fmt.enc, fmt.bom = "utf-8", b""
        return text.encode("utf-8")


CHARSETS = {"utf-8": ("utf-8", b""), "utf-8-bom": ("utf-8", codecs.BOM_UTF8), "latin1": ("latin-1", b""),
            "utf-16le": ("utf-16-le", codecs.BOM_UTF16_LE), "utf-16be": ("utf-16-be", codecs.BOM_UTF16_BE)}


def fmt_from_props(props):
    """Formato di un file nuovo o vuoto: charset ed end_of_line di .editorconfig (altrimenti UTF-8 + LF)."""
    enc, bom = CHARSETS.get(props.get("charset", ""), ("utf-8", b""))
    return FileFmt(enc, bom, ec_eol(props))


def read_file(path, props=None):
    """Legge un file senza perdere nulla: (testo con soli \\n, FileFmt). Un file vuoto prende il formato
    di .editorconfig; per gli altri vale quello che c'e' davvero sul disco."""
    raw = Path(path).read_bytes()
    if not raw:
        return "", fmt_from_props(props or {})
    return decode_bytes(raw, ec_eol(props or {}))


def write_atomic(path, data):
    """Scrive su un file temporaneo nella stessa cartella e poi lo rinomina sopra l'originale: un crash a
    meta' non lascia mai un file troncato. Mantiene permessi e proprietario e segue i symlink."""
    real = os.path.realpath(path)
    d = os.path.dirname(real)
    try:
        st = os.stat(real)
    except FileNotFoundError:
        st = None
    try:
        fd, tmp = tempfile.mkstemp(prefix=".cppide-", suffix=".tmp", dir=d)
    except OSError:  # cartella non scrivibile ma file si': ripiego non atomico
        with open(real, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        return
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        if st:
            shutil.copymode(real, tmp)
            try:
                os.chown(tmp, st.st_uid, st.st_gid)
            except OSError:
                pass
        else:
            um = os.umask(0)
            os.umask(um)
            os.chmod(tmp, 0o666 & ~um)
        os.replace(tmp, real)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    try:  # rende duraturo anche il rename
        dfd = os.open(d, os.O_RDONLY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    except OSError:
        pass


def write_text_file(path, text, fmt=None):
    """Per i file modificati senza passare da un editor (rinomina simboli, CMakeLists...)."""
    write_atomic(path, encode_text(text, fmt or FileFmt()))


def create_text_file(path, text):
    """File nuovo (da modello): fine riga, codifica e riga finale secondo .editorconfig."""
    props = editorconfig(path)
    write_text_file(path, ec_prepare_save(text, props), fmt_from_props(props))


# --- .editorconfig
def _ec_conv(p):
    """Glob di .editorconfig -> frammento di regex."""
    out, i, n = [], 0, len(p)
    while i < n:
        c = p[i]
        if c == "*":
            if p[i:i + 2] == "**":
                out.append(".*")
                i += 2
                continue
            out.append("[^/]*")
        elif c == "?":
            out.append("[^/]")
        elif c == "\\" and i + 1 < n:
            i += 1
            out.append(re.escape(p[i]))
        elif c == "[":
            j = p.find("]", i + 1)
            if j == -1:
                out.append(r"\[")
            else:
                body = p[i + 1:j].replace("\\", "\\\\")
                out.append("[" + ("^" + body[1:] if body.startswith("!") else body) + "]")
                i = j
        elif c == "{":
            depth, j = 0, i
            while j < n:
                depth += (p[j] == "{") - (p[j] == "}")
                if depth == 0:
                    break
                j += 1
            inner = p[i + 1:j] if j < n else None
            m = re.fullmatch(r"(-?\d+)\.\.(-?\d+)", inner or "")
            if m:
                lo, hi = sorted((int(m[1]), int(m[2])))
                out.append("(?:" + "|".join(str(k) for k in range(lo, min(hi, lo + 2000) + 1)) + ")")
                i = j
            elif inner is not None and "," in inner:
                parts, cur, d = [], "", 0
                for ch in inner:
                    if ch == "," and d == 0:
                        parts.append(cur)
                        cur = ""
                        continue
                    d += (ch == "{") - (ch == "}")
                    cur += ch
                parts.append(cur)
                out.append("(?:" + "|".join(_ec_conv(x) for x in parts) + ")")
                i = j
            else:
                out.append(r"\{")
        else:
            out.append(re.escape(c))
        i += 1
    return "".join(out)


def _ec_parse(txt):
    root, sections, cur = False, [], None
    for raw in txt.splitlines():
        line = raw.strip()
        if not line or line[0] in "#;":
            continue
        if line.startswith("[") and line.endswith("]"):
            cur = {}
            sections.append((line[1:-1], cur))
        elif "=" in line:
            k, v = (s.strip() for s in line.split("=", 1))
            k, v = k.lower(), v.lower()
            if cur is None:
                root = root or (k == "root" and v == "true")
            else:
                cur[k] = v
    return root, sections


def editorconfig(path):
    """Proprieta' di .editorconfig valide per il file (indent_style, indent_size, tab_width, end_of_line,
    charset, trim_trailing_whitespace, insert_final_newline). Le piu' vicine al file vincono."""
    path = os.path.abspath(path)
    chain, d = [], os.path.dirname(path)
    while True:
        f = os.path.join(d, ".editorconfig")
        if os.path.isfile(f):
            try:
                root, secs = _ec_parse(Path(f).read_text(encoding="utf-8", errors="replace"))
            except OSError:
                root, secs = False, []
            chain.append((d, secs))
            if root:
                break
        parent = os.path.dirname(d)
        if parent == d:
            break
        d = parent
    props = {}
    for d, secs in reversed(chain):
        rel = os.path.relpath(path, d).replace(os.sep, "/")
        for pat, kv in secs:
            if "/" in pat:
                rx = _ec_conv(pat.lstrip("/"))
            else:
                rx = "(?:.*/)?" + _ec_conv(pat)
            try:
                if re.fullmatch(rx, rel):
                    props.update(kv)
            except re.error:
                continue
    props = {k: v for k, v in props.items() if v != "unset"}
    if props.get("indent_size") == "tab":
        props["indent_size"] = props.get("tab_width", "4")
    return props


def ec_eol(props, fallback="\n"):
    return {"lf": "\n", "crlf": "\r\n", "cr": "\r"}.get(props.get("end_of_line", ""), fallback)


def ec_indent_unit(props):
    """Cosa inserisce un livello di indentazione: '\\t' oppure N spazi (default 4)."""
    if props.get("indent_style") == "tab":
        return "\t"
    try:
        return " " * max(1, min(16, int(props.get("indent_size", "4"))))
    except ValueError:
        return "    "


def ec_prepare_save(text, props):
    """trim_trailing_whitespace e insert_final_newline (il testo ha soli \\n)."""
    if props.get("trim_trailing_whitespace") == "true":
        text = re.sub(r"[ \t]+$", "", text, flags=re.M)
    if props.get("insert_final_newline") == "true" and text and not text.endswith("\n"):
        text += "\n"
    elif props.get("insert_final_newline") == "false":
        text = text.rstrip("\n") if text.strip("\n") else text
    return text


# --- recupero dopo un crash
def _recovery_file(path):
    return RECOVERY_DIR / (hashlib.sha1(os.fsencode(path)).hexdigest()[:20] + ".json")


def recovery_write(path, text):
    """Copia del buffer non salvato (JSON; scritta in modo atomico)."""
    try:
        RECOVERY_DIR.mkdir(parents=True, exist_ok=True)
        data = {"path": path, "text": text, "base_mtime": _mtime(path), "time": time.time()}
        write_atomic(_recovery_file(path), json.dumps(data).encode("utf-8"))
    except (OSError, ValueError):
        pass


def recovery_drop(path):
    try:
        _recovery_file(path).unlink()
    except OSError:
        pass


def recovery_list():
    out = []
    try:
        files = sorted(RECOVERY_DIR.glob("*.json"))
    except OSError:
        return out
    for f in files:
        try:
            d = json.loads(f.read_text(encoding="utf-8"))
            if isinstance(d.get("path"), str) and isinstance(d.get("text"), str):
                out.append(d)
        except (OSError, ValueError):
            try:
                f.unlink()
            except OSError:
                pass
    return out


def _mtime(path):
    try:
        return os.stat(path).st_mtime_ns
    except OSError:
        return None
