"""Funzioni pure e costanti condivise della UI Qt di CppIDE.

Portate da UI/tk/app.py (stessa semantica): configurazione, I/O file con
codifica/fine-riga/.editorconfig/scrittura atomica/recupero crash, parsing
documentazione Doxygen, parsing assembly, utilita' file del progetto,
costanti di terminale/git/test e la coda UI per i thread.
"""
import bisect
import codecs
import glob
import json
import os
import platform
import queue
import re
import shlex
import shutil
import subprocess
import tempfile
import time
import urllib.parse
from pathlib import Path

# ----------------------------------------------------------------------------
# Coda per passare i risultati dai thread al thread Qt (Qt non e' thread-safe)
# ----------------------------------------------------------------------------
UI = queue.Queue()


def ui(fn, *args):
    UI.put((fn, args))


# ----------------------------------------------------------------------------
# PySide6 6.12 bug: QListWidget.addItem DECREFs None without INCREF
# (fatal "none_dealloc" when refcount reaches 0). We bilanciare with a
# persistent reference.
# ----------------------------------------------------------------------------
_NONE_KEEP = []


def keep_none(n=1):
    """Hold n references to None: bilanciare the leaked DECREF of None by PySide6."""
    for _ in range(n):
        _NONE_KEEP.append(None)


# ----------------------------------------------------------------------------
# Configurazione
# ----------------------------------------------------------------------------
DEFAULT_ZOOM = {"editor": 11, "tree": 10, "problems": 10, "output": 10, "chat": 10, "help": 10, "diagram": 10}  # punti
ZOOM_NAMES = {"editor": "editor", "tree": "file", "problems": "problemi", "output": "output", "chat": "chat AI", "help": "help", "diagram": "diagram"}
CONFIG_PATH = Path.home() / ".config" / "cppide" / "config.json"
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
    "diagram_mode": "auto",  # auto | manual
    "diagram_enabled": True,  # diagramma visivo delle funzioni
}
COMPILERS = {  # chiave: (etichetta, cartella di build, compilatore C abbinato)
    "auto": ("Predefinito di CMake", "build", None),
    "g++": ("GCC (g++)", "build-gcc", "gcc"),
    "clang++": ("Clang (clang++)", "build-clang", "clang"),
}
SANITIZERS = {  # chiave: (etichetta, suffisso cartella di build, valore di -fsanitize=)
    "none": ("Nessuno", "", ""),
    "address": ("ASan + UBSan (address,undefined)", "-asan", "address,undefined"),
    "thread": ("TSan (thread)", "-tsan", "thread"),
    "undefined": ("Solo UBSan (undefined)", "-ubsan", "undefined"),
}
BUILD_TYPES = ("Debug", "RelWithDebInfo", "Release")
SYSTEM_PROMPT = ("Sei un assistente esperto di C++ moderno (C++17/20/23). "
                 "Rispondi in italiano, in modo conciso; il codice va in blocchi markdown ```cpp.")

# Warning che fanno comparire a clangd le variabili non usate (aggiunti ai flag solo se l'opzione e' attiva)
UNUSED_FLAGS = ["-Wunused-variable", "-Wunused-but-set-variable"]
UNUSED_RX = re.compile(r"unused[- ](but[- ]set[- ])?variable|set but not used", re.I)
HEADER_EXT = (".h", ".hpp", ".hh", ".hxx", ".h++", ".inl", ".ipp", ".tpp")
ERR_RX = re.compile(r":\s*(fatal )?error|undefined reference|ERROR: \w*Sanitizer|runtime error:|"
                    r"WARNING: ThreadSanitizer|SUMMARY: \w*Sanitizer")
SYM_GLYPH = {2: "N ", 3: "N ", 5: "C ", 6: "ƒ ", 7: "v ", 8: "v ", 9: "ƒ ", 10: "E ", 11: "I ",
             12: "ƒ ", 13: "v ", 14: "c ", 22: "e ", 23: "S "}
PAIRS = {"(": ")", "[": "]", "{": "}", '"': '"', "'": "'"}
OPENERS = {"(": ")", "[": "]", "{": "}"}
CLOSERS = {v: k for k, v in OPENERS.items()}


def load_config():
    try:
        return {**DEFAULT_CONFIG, **json.loads(CONFIG_PATH.read_text())}
    except Exception:
        return dict(DEFAULT_CONFIG)


def save_config(cfg):
    CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
    CONFIG_PATH.write_text(json.dumps(cfg, indent=2))


# --- file: fine riga, codifica, .editorconfig, scrittura atomica, recupero dopo crash
RECOVERY_DIR = Path.home() / ".cache" / "cppide" / "recovery"
AUTOSAVE_MS = 5000  # ogni quanto si salvano i buffer modificati nella cartella di recupero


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
    import hashlib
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


def uri_to_path(uri):
    return urllib.parse.unquote(urllib.parse.urlparse(uri).path)


def is_unused_diag(d):
    return bool(UNUSED_RX.search(str(d.get("code", "")) + " " + d.get("message", "")))


def make_idx(src):
    """(inizi_riga, idx(offset)) dove idx ritorna (riga_0based, colonna)."""
    starts = [0] + [m.end() for m in re.finditer("\n", src)]

    def idx(off):
        ln = bisect.bisect_right(starts, off) - 1
        return ln, off - starts[ln]

    return starts, idx


def apply_text_edits(text, edits):
    """Applica TextEdit LSP a una stringa (per i file non aperti in un editor)."""
    starts = [0] + [m.end() for m in re.finditer("\n", text)]

    def off(p):
        ln = min(p["line"], len(starts) - 1)
        return min(starts[ln] + p["character"], len(text))

    spans = sorted(((off(e["range"]["start"]), off(e["range"]["end"]), e.get("newText", "")) for e in edits),
                   key=lambda s: s[0], reverse=True)
    for a, b, new in spans:
        text = text[:a] + new + text[b:]
    return text


# ----------------------------------------------------------------------------
# Syntax highlighting (regole condivise tra highlighter e ricerca parentesi)
# ----------------------------------------------------------------------------
KW = (r"\b(?:alignas|alignof|auto|bool|break|case|catch|char|class|concept|const|consteval|constexpr|"
      r"continue|decltype|default|delete|do|double|else|enum|explicit|extern|false|final|float|for|friend|"
      r"if|inline|int|long|namespace|new|noexcept|nullptr|operator|override|private|protected|public|"
      r"requires|return|short|signed|sizeof|static|struct|switch|template|this|throw|true|try|typedef|"
      r"typename|union|unsigned|using|virtual|void|volatile|while)\b")
STR = r'"(?:\\.|[^"\\\n])*"' + "|" + r"'(?:\\.|[^'\\\n])*'"
RULES = [  # l'ordine = priorita' crescente
    ("kw", re.compile(KW)),
    ("num", re.compile(r"\b\d[\w.']*")),
    ("pre", re.compile(r"^[ \t]*#[ \t]*\w+[^\n]*", re.M)),
    ("str", re.compile(STR)),
    ("com", re.compile(r"//[^\n]*|/\*.*?\*/", re.S)),
]
RULE_RX = dict(RULES)
PRE_LINE_RX = re.compile(r"^[ \t]*#[ \t]*\w+[^\n]*")
COLORS = {"kw": "#569cd6", "num": "#b5cea8", "pre": "#c586c0", "str": "#ce9178", "com": "#6a9955"}


def fold_regions(src):
    """List of (open_line, close_line) 1-based for each '{...}' block spanning >=2 lines.
    Ignores braces inside strings/comments (same mask as match_bracket). Used for code folding."""
    mask = bytearray(len(src))
    for name in ("str", "com"):
        for m in RULE_RX[name].finditer(src):
            mask[m.start():m.end()] = b"\1" * (m.end() - m.start())
    # line index (1-based) for each char offset
    line = 1
    starts = [1]  # starts[i] = char offset of line i+1
    for i, ch in enumerate(src):
        if ch == "\n":
            starts.append(i + 1)
    stack = []
    out = []
    for i, ch in enumerate(src):
        if mask[i]:
            continue
        if ch == "{":
            stack.append(i)
        elif ch == "}":
            if stack:
                o = stack.pop()
                lo = bisect.bisect_right(starts, o)  # 1-based line of '{'
                hi = bisect.bisect_right(starts, i)  # 1-based line of '}'
                if hi > lo:
                    out.append((lo, hi))
    return out


def md_to_text(contents):
    """Converte la risposta textDocument/hover (markdown) in testo semplice per il tooltip."""
    if isinstance(contents, dict):
        contents = contents.get("value", "")
    elif isinstance(contents, list):
        contents = "\n".join(c if isinstance(c, str) else c.get("value", "") for c in contents)
    out = []
    for ln in str(contents or "").splitlines():
        s = ln.rstrip()
        if s.strip().startswith("```"):
            continue
        if s.strip() == "---":
            s = ""
        s = re.sub(r"^\s*#+\s*", "", s).replace("`", "")
        s = re.sub(r"\\(.)", r"\1", s)
        if not s and (not out or not out[-1]):
            continue
        out.append(s)
    lines = "\n".join(out).strip().splitlines()
    if len(lines) > 30:
        lines = lines[:30] + ["…"]
    return "\n".join(lines)


# ----------------------------------------------------------------------------
# Parser della documentazione (Javadoc/Doxygen)
# ----------------------------------------------------------------------------
KIND_LABELS = {"file": "File", "class": "Classe", "struct": "Struct", "enum": "Enum", "union": "Union",
               "namespace": "Namespace", "concept": "Concept", "alias": "Alias",
               "funzione": "Funzione", "membro": "Dichiarazione"}
DOC_LABELS = {"return": "Ritorna", "returns": "Ritorna", "retval": "Valori restituiti",
              "throws": "Eccezioni", "throw": "Eccezioni", "exception": "Eccezioni",
              "tparam": "Parametri template", "note": "Nota", "warning": "Attenzione",
              "see": "Vedi anche", "sa": "Vedi anche", "since": "Dalla versione",
              "deprecated": "Deprecato", "author": "Autore", "version": "Versione",
              "pre": "Precondizioni", "post": "Postcondizioni", "todo": "Da fare", "bug": "Bug",
              "example": "Esempio"}
DOC_HIDDEN = {"file", "class", "struct", "fn", "ingroup", "defgroup", "addtogroup", "name", "brief",
              "details", "param"}


def _strip_doc_block(block):
    block = re.sub(r"^\s*/\*[*!]+", "", block.strip())
    block = re.sub(r"\*+/\s*$", "", block)
    return "\n".join(re.sub(r"^\s*\*\s?", "", ln).rstrip() for ln in block.splitlines()).strip("\n")


def split_doc(text):
    """Separa descrizione e tag (@param, @return, ...). Ritorna (descrizione, [[tag, testo], ...])."""
    desc, tags, cur = [], [], None
    for ln in text.splitlines():
        m = re.match(r"^\s*[@\\](\w+)(?:\[[^\]]*\])?\s*(.*)$", ln)
        if m:
            cur = [m.group(1).lower(), m.group(2).strip()]
            tags.append(cur)
        elif cur is not None and ln.strip():
            cur[1] = (cur[1] + " " + ln.strip()).strip()
        else:
            cur = None
            desc.append(ln)
    for t in tags:  # "@file nome.h descrizione": il nome si scarta, il resto e' descrizione
        if t[0] in ("file", "class", "struct", "fn", "defgroup"):
            rest = t[1].partition(" ")[2].strip()
            if rest:
                desc.append(rest)
    return "\n".join(desc).strip(), tags


def _doc_kind(decl):
    if not decl:
        return "file"
    m = re.search(r"\b(class|struct|enum|union|namespace|concept)\b", decl.split("(")[0])
    if m:
        return m.group(1)
    if re.match(r"(using|typedef)\b", decl):
        return "alias"
    return "funzione" if "(" in decl else "membro"


def parse_docs(src):
    """Estrae i commenti /** */, /*! */, /// e //! con la dichiarazione che li segue.
    Ritorna [{line, goline, decl, kind, desc, tags}]. Non e' un parser C++ completo."""
    lines = src.splitlines()
    n, i, out = len(lines), 0, []

    def is_line_doc(t):
        return (t.startswith("///") and not t.startswith("////")) or t.startswith("//!")

    while i < n:
        s = lines[i].strip()
        if s.startswith("/**") or s.startswith("/*!"):
            j, first = i, s[3:]
            while "*/" not in (first if j == i else lines[j]) and j < n - 1:
                j += 1
            doc, start, i = _strip_doc_block("\n".join(lines[i:j + 1])), i, j + 1
        elif is_line_doc(s):
            j, buf = i, []
            while j < n and is_line_doc(lines[j].strip()):
                t = lines[j].strip()[3:]
                buf.append(t[1:] if t.startswith(" ") else t)
                j += 1
            doc, start, i = "\n".join(buf).strip("\n"), i, j
        else:
            i += 1
            continue
        if not doc.strip():
            continue
        k = i + 1 if (i < n and not lines[i].strip()) else i  # al massimo una riga vuota
        decl_lines, m = [], k
        while m < n and len(decl_lines) < 8:
            t = lines[m].strip()
            if not t or t.startswith("//") or t.startswith("/*"):
                break
            decl_lines.append(t)
            if re.search(r"[{;]", t):
                break
            m += 1
        decl = re.split(r"[{;]", " ".join(decl_lines))[0].strip() if decl_lines else ""
        if decl.startswith("#"):
            decl = ""
        desc, tags = split_doc(doc)
        out.append({"line": start + 1, "goline": (k + 1) if decl else start + 1, "decl": decl,
                    "kind": _doc_kind(decl), "desc": desc, "tags": tags})
    return out


# ----------------------------------------------------------------------------
# Assembly
# ----------------------------------------------------------------------------
ASM_SRC_EXT = (".c", ".cc", ".cpp", ".cxx", ".c++", ".cp")
ASM_OPTS = ("-O0", "-O1", "-O2", "-O3", "-Os", "-Og")
ASM_LABEL = re.compile(r"^([A-Za-z_.$][\w.$@]*):")
ASM_LOC = re.compile(r"^\s*\.loc\s+(\d+)\s+(\d+)")
ASM_NOISE = re.compile(r"^\.L(FB\d+|FE\d+|VL\d+|func_\w+|tmp\d+|BB\d+|BE\d+|BI\d+|etext\d+|text\d+|ASF\d+|"
                       r"VUS\d+|LST\d+|LRL\d+|debug\w*|DW\w*|info\w*|line\w*|cu_\w+)$")
ASM_X86 = platform.machine().lower() in ("x86_64", "amd64", "i386", "i686")
ASM_MAIN = "__cppide_asm__"  # nome del file temporaneo: serve a riconoscere le righe del nostro sorgente


def parse_asm(text, main=ASM_MAIN):
    """Pulisce l'assembly del compilatore (gcc o clang) e lo divide in funzioni.
    Ritorna [{name, lines: [(testo, riga_sorgente|None, 'ins'|'lbl')], min, max}] con solo le funzioni
    che hanno istruzioni collegate al nostro file (il codice di libreria istanziato viene scartato)."""
    main_idx = {int(m.group(1)) for m in re.finditer(r"^\s*\.file\s+(\d+)\s+(.*)$", text, re.M)
                if main in m.group(2)}
    raw = text.splitlines()
    refs = set()  # etichette locali davvero usate (salti, tabelle)
    for ln in raw:
        m = ASM_LABEL.match(ln)
        refs.update(re.findall(r"\.L[\w.$]+", ln[m.end():] if m else ln))
    blocks, cur, src, in_code = [], None, None, True
    for ln in raw:
        m = ASM_LOC.match(ln)
        if m:
            src = int(m.group(2)) if int(m.group(1)) in main_idx else None
            continue
        s = ln.strip()
        if not s or s[0] in "#;@" or s.startswith("//"):
            continue
        m = re.match(r"\.(text|data|bss|section)\b\s*([^\s,]*)", s)  # solo le sezioni di codice contano
        if m:
            in_code = m.group(1) == "text" or (m.group(1) == "section" and m.group(2).startswith(".text"))
            continue
        if not in_code:
            continue
        m = ASM_LABEL.match(s)
        if m:
            name = m.group(1)
            if name.startswith(".L"):
                if cur is not None and name in refs and not ASM_NOISE.match(name):
                    cur["lines"].append((name + ":", None, "lbl"))
            else:
                cur = {"name": name, "lines": []}
                blocks.append(cur)
                src = None
            s = s[m.end():].strip()
            if not s or s[0] == "#":
                continue
        if s.startswith("."):  # direttive
            continue
        if cur is not None:
            cur["lines"].append((re.sub(r"\s+#.*$", "", s), src, "ins"))
    out = []
    for b in blocks:
        mapped = [s for _t, s, k in b["lines"] if k == "ins" and s]
        if mapped:
            b["min"], b["max"] = min(mapped), max(mapped)
            out.append(b)
    return out


def demangle_blocks(blocks):
    toks = set()
    for b in blocks:
        toks.update(re.findall(r"_Z[\w$]+", b["name"]))
        for t, _s, _k in b["lines"]:
            toks.update(re.findall(r"_Z[\w$]+", t))
    if not toks or not shutil.which("c++filt"):
        return
    names = sorted(toks)
    try:
        out = subprocess.run(["c++filt"], input="\n".join(names), capture_output=True, text=True,
                             timeout=10).stdout.splitlines()
    except (OSError, subprocess.SubprocessError):
        return
    if len(out) != len(names):
        return
    mp = dict(zip(names, out))

    def sub(s):
        return re.sub(r"_Z[\w$]+", lambda m: mp.get(m.group(0), m.group(0)), s)

    for b in blocks:
        b["name"] = sub(b["name"])
        b["lines"] = [(sub(t), s, k) for t, s, k in b["lines"]]


def pick_block(blocks, line):
    """La funzione che contiene la riga di sorgente (la piu' stretta); se nessuna, la piu' vicina sopra."""
    inside = [b for b in blocks if b["min"] <= line <= b["max"]]
    if inside:
        return min(inside, key=lambda b: b["max"] - b["min"])
    above = [b for b in blocks if b["min"] <= line]
    return max(above, key=lambda b: b["min"]) if above else None


# ----------------------------------------------------------------------------
# Test (ctest)
# ----------------------------------------------------------------------------
TEST_RX = re.compile(r"^\s*\d+/\d+\s+Test\s+#\d+:\s+(.+?)\s+\.{2,}\s*\**\s*(.+?)\s+([\d.]+)\s+sec\s*$")
TEST_LIST_RX = re.compile(r"^\s*Test\s+#\d+:\s+(.+?)\s*$")


# ----------------------------------------------------------------------------
# Terminale integrato
# ----------------------------------------------------------------------------
TERM_PALETTE = {30: "#2e3436", 31: "#cc0000", 32: "#4e9a06", 33: "#c4a000", 34: "#3465a4", 35: "#75507b",
                36: "#06989a", 37: "#d3d7cf", 90: "#555753", 91: "#ef2929", 92: "#8ae234", 93: "#fce94f",
                94: "#729fcf", 95: "#ad7fa8", 96: "#34e2e2", 97: "#eeeeec"}
TERM_TOK = re.compile(r"[^\x00-\x1f\x7f\x1b]+|\x1b\[([0-9;?:]*)[ -/]*([@-~])|\x1b\].*?(?:\x07|\x1b\\)|"
                      r"\x1b[()][0-9A-Za-z]|\x1b[=>78DEHMc]|[\x00-\x1a\x1c-\x1f\x7f]", re.S)


# ----------------------------------------------------------------------------
# Git
# ----------------------------------------------------------------------------
GIT_COLORS = {"M": "#e2c08d", "A": "#73c991", "U": "#73c991", "D": "#c74e39", "R": "#73c991", "!": "#f14c4c"}
GIT_RANK = {"!": 5, "D": 4, "M": 3, "A": 2, "R": 2, "U": 1}


# ----------------------------------------------------------------------------
# File del progetto: fuzzy search, elenco, gemelli header/sorgente, template, CMake
# ----------------------------------------------------------------------------
SRC_EXT = (".cpp", ".cc", ".cxx", ".c++", ".cp", ".c")
FILE_SKIP_EXT = {".o", ".obj", ".a", ".so", ".dll", ".dylib", ".exe", ".pyc", ".class", ".png", ".jpg",
                 ".jpeg", ".gif", ".ico", ".webp", ".pdf", ".zip", ".gz", ".xz", ".bz2", ".tar", ".7z",
                 ".mp3", ".mp4", ".ttf", ".woff", ".woff2"}
CMAKE_TARGET_RX = re.compile(r"\b(add_executable|add_library)\s*\(([^()]*)\)", re.I)
CMAKE_SRC_RX = re.compile(r"[^\s()]+\.(?:cpp|cc|cxx|c\+\+|c)(?=\s|$)", re.I)
AI_PROMPTS = (
    ("Spiega questo codice", "Spiega cosa fa questo codice, in modo chiaro e conciso."),
    ("Trova bug e proponi la correzione", "Cerca eventuali bug o problemi in questo codice e proponi la correzione."),
    ("Scrivi i test (GoogleTest)", "Scrivi dei test GoogleTest per questo codice."),
    ("Genera il commento Doxygen", "Scrivi il commento di documentazione Doxygen (/** ... */) per questa funzione o classe."),
    ("Proponi un refactoring", "Proponi un refactoring piu' pulito ed efficiente, mantenendo lo stesso comportamento."),
)


def _mtime(path):
    try:
        return os.stat(path).st_mtime_ns
    except OSError:
        return None


def fuzzy_score(q, t):
    """q e t gia' in minuscolo. None se q non e' una sottosequenza di t; piu' alto = piu' pertinente."""
    if not q:
        return 0
    base = t.rfind("/") + 1
    i = t.find(q, base)
    if i >= 0:  # il nome del file contiene il testo cercato
        return 3000 - len(t) + (800 if i == base else 0)
    if q in t:
        return 2000 - len(t)
    pos, last, score = 0, -2, 0
    for ch in q:
        j = t.find(ch, pos)
        if j < 0:
            return None
        if j == last + 1:
            score += 15
        if j == 0 or t[j - 1] in "/_-. ":
            score += 10
        if j >= base:
            score += 3
        last, pos = j, j + 1
    return score - len(t) // 10


def _skip_rel(rel):
    parts = rel.split("/")
    if any(p == "build" or p.startswith("build-") or p in ("node_modules", "__pycache__", "CMakeFiles", ".git")
           for p in parts[:-1]):
        return True
    return os.path.splitext(parts[-1])[1].lower() in FILE_SKIP_EXT


def list_project_files(root, limit=60000):
    """File del progetto (percorsi assoluti). Con git rispetta .gitignore; altrimenti visita le cartelle."""
    out = []
    try:
        p = subprocess.run(["git", "ls-files", "-z", "-co", "--exclude-standard"], cwd=root,
                           capture_output=True, timeout=20, stdin=subprocess.DEVNULL)
        if p.returncode == 0 and p.stdout:
            for rel in p.stdout.decode("utf-8", "replace").split("\0"):
                if rel and not _skip_rel(rel):
                    f = os.path.join(root, rel)
                    if os.path.isfile(f):
                        out.append(f)
                        if len(out) >= limit:
                            break
            return out
    except (OSError, subprocess.SubprocessError):
        pass
    skip = ("node_modules", "__pycache__", "CMakeFiles")
    for dirpath, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d != "build"
                   and not d.startswith("build-") and d not in skip]
        for n in names:
            rel = os.path.relpath(os.path.join(dirpath, n), root).replace(os.sep, "/")
            if not _skip_rel(rel):
                out.append(os.path.join(dirpath, n))
        if len(out) >= limit:
            break
    return out


def find_counterpart(path, files):
    """Il file 'gemello' (header <-> sorgente) tra quelli del progetto, oppure None."""
    stem, ext = os.path.splitext(os.path.basename(path))
    ext = ext.lower()
    if ext in HEADER_EXT:
        want = SRC_EXT
    elif ext in SRC_EXT:
        want = HEADER_EXT
    else:
        return None
    here = os.path.dirname(path)
    best = None
    for f in files:
        s, e = os.path.splitext(os.path.basename(f))
        e = e.lower()
        if s != stem or e not in want or f == path:
            continue
        d = os.path.dirname(f)
        try:
            common = len(os.path.commonpath([d, here]))
        except ValueError:
            common = 0
        key = (d == here, common, -want.index(e))
        if best is None or key > best[0]:
            best = (key, f)
    return best[1] if best else None


def new_file_template(path):
    ext = os.path.splitext(path)[1].lower()
    stem = os.path.splitext(os.path.basename(path))[0]
    if ext in HEADER_EXT:
        return "#pragma once\n\n"
    if ext in (".cpp", ".cc", ".cxx", ".c++"):
        d = os.path.dirname(path)
        for h in (".h", ".hpp", ".hh", ".hxx"):
            if os.path.isfile(os.path.join(d, stem + h)):
                return f'#include "{stem}{h}"\n\n'
    return ""


def class_files_text(cls, ns):
    """(testo dell'header, testo del sorgente) per una classe vuota, con namespace opzionale."""
    if ns:
        full = "::".join(ns)
        top, bot = f"namespace {full} {{\n\n", f"}}  // namespace {full}\n"
    else:
        top = bot = ""
    header = (f"#pragma once\n\n{top}class {cls} {{\npublic:\n    {cls}();\n    ~{cls}();\n}};\n"
              + (f"\n{bot}" if bot else ""))
    source = (f'#include "{cls}.h"\n\n{top}{cls}::{cls}() {{}}\n\n{cls}::~{cls}() {{}}\n'
              + (f"\n{bot}" if bot else ""))
    return header, source


def cmake_add_source(text, rel):
    """Aggiunge 'rel' all'elenco dei sorgenti di un add_executable/add_library.
    Ritorna (nuovo_testo, nome_target), oppure None se nessun target ha un elenco esplicito di sorgenti
    (per esempio se usa file(GLOB))."""
    cands = []
    for m in CMAKE_TARGET_RX.finditer(text):
        body = m.group(2)
        words = body.split()
        if not words or "ALIAS" in words or "IMPORTED" in words:
            continue
        srcs = list(CMAKE_SRC_RX.finditer(body))
        if srcs:
            cands.append((m, words[0], srcs))
    if not cands:
        return None
    want = os.path.dirname(rel)
    pick = next((c for c in cands if any(os.path.dirname(s.group(0).replace("\\", "/")) == want
                                         for s in c[2])), cands[0])
    m, name, srcs = pick
    if any(s.group(0) == rel for s in srcs):
        return text, name  # c'e' gia'
    base = m.start(2)
    last = srcs[-1]
    line_start = text.rfind("\n", 0, base + last.start()) + 1
    prefix = text[line_start:base + last.start()]
    ins = ("\n" + prefix + rel) if (prefix.strip() == "" and "\n" in m.group(2)) else (" " + rel)
    pos = base + last.end()
    return text[:pos] + ins + text[pos:], name
