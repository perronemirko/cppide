#!/usr/bin/env python3
"""CppIDE - mini IDE per C++ in Python + Tkinter (solo libreria standard).

Backend Tkinter dell'IDE: contiene tutta la logica dell'interfaccia.
Avviato da main.py tramite il selettore UI (UI/__init__.py):
    python3 main.py [--ui tk|qt] [cartella_progetto]

Funzioni:
  - editor a schede con numeri di riga e syntax highlighting
  - client LSP scritto da zero (JSON-RPC su stdio) che parla con clangd:
    completamento (Ctrl+Spazio, oppure dopo '.', '->', '::'), diagnostica,
    Ctrl+click = vai alla definizione (Ctrl+Shift+click = dichiarazione, Alt+Sinistra/Destra o tasti laterali del mouse = indietro/avanti),
    tooltip al passaggio del mouse (firma + commento di documentazione), F12 vai a definizione
  - trova riferimenti (Shift+F12), rinomina simbolo (F2), correzioni rapide (Ctrl+. o Alt+Invio),
    suggerimenti sui parametri mentre digiti una chiamata, formattazione con clang-format (Ctrl+Shift+I)
  - evidenziazione delle variabili non usate (opzione in Impostazioni)
  - build CMake con output cliccabile (doppio click sull'errore) ed Esegui (F5) con scelta del target e argomenti
  - Trova / Sostituisci nel file (Ctrl+F, Ctrl+H) e cerca nel progetto con ripgrep (Ctrl+Shift+F)
  - pannello Struttura (classi e funzioni del file), scheda Help con la documentazione Javadoc/Doxygen
  - Ctrl+/ commenta/decommenta, chiusura automatica di parentesi e virgolette, parentesi corrispondente evidenziata
  - pulsante di chiusura su ogni scheda; riapre l'ultimo progetto e i file aperti nell'ultima sessione
  - Nuovo file/classe/cartella, Salva con nome, menu tasto destro (albero ed editor), Ctrl+P apri file,
    Ctrl+T cerca simbolo, F4 header<->sorgente, ricarica dei file modificati fuori dall'IDE
  - debugger via DAP (lldb-dap o gdb >= 14): breakpoint (F9 o click sul numero di riga), F8 avvia/continua,
    F10/F11/Shift+F11 passo sopra/dentro/fuori, stack, variabili, valutazione di espressioni, tooltip con i valori
  - terminale integrato (Ctrl+`), Git (stato nell'albero, diff, stage, commit), pannello Test (ctest/GoogleTest)
  - sanitizer (ASan+UBSan, TSan, UBSan) e tipo di build (Debug/Release) dal menu Build
  - chat AI verso un server OpenAI-compatible (LM Studio, Ollama, llama.cpp, vLLM...)

Requisiti (Linux):  sudo apt install python3-tk clangd cmake ripgrep lldb gdb git
Uso:                python3 main.py [--ui tk|qt] [cartella_progetto]
"""
import bisect
import codecs
import fcntl
import glob
import json
import os
import platform
import queue
import re
import shlex
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time
import traceback
import urllib.parse
import urllib.request
from pathlib import Path
import tkinter as tk
import tkinter.font as tkfont
from tkinter import ttk, filedialog, messagebox, simpledialog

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
    """(inizi_riga, idx) dove idx(offset) = indice Tk 'riga.colonna'."""
    starts = [0] + [m.end() for m in re.finditer("\n", src)]

    def idx(off):
        ln = bisect.bisect_right(starts, off) - 1
        return f"{ln + 1}.{off - starts[ln]}"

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


# Coda per passare i risultati dai thread al thread Tk (Tk non e' thread-safe)
UI = queue.Queue()


def ui(fn, *args):
    UI.put((fn, args))


# ----------------------------------------------------------------------------
# Client LSP
# ----------------------------------------------------------------------------
class LspClient:
    def __init__(self, cmd, root, on_diag, extra=(), init_opts=None, on_apply=None):
        self.on_diag = on_diag
        self.on_apply = on_apply
        argv = shlex.split(cmd) + ["--background-index", "--header-insertion=never"] + list(extra)
        self.proc = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL)
        self.next_id = 1
        self.pending = {}
        self.wlock = threading.Lock()
        threading.Thread(target=self._reader, daemon=True).start()
        caps = {"textDocument": {
                    "completion": {"completionItem": {"snippetSupport": False}},
                    "publishDiagnostics": {},
                    "documentSymbol": {"hierarchicalDocumentSymbolSupport": True},
                    "signatureHelp": {"signatureInformation": {
                        "documentationFormat": ["plaintext"], "activeParameterSupport": True,
                        "parameterInformation": {"labelOffsetSupport": True}}},
                    "codeAction": {"codeActionLiteralSupport": {
                        "codeActionKind": {"valueSet": ["quickfix", "refactor", "source"]}}},
                    "rename": {"prepareSupport": False},
                    "references": {}, "formatting": {}, "rangeFormatting": {}},
                "workspace": {"applyEdit": True, "workspaceEdit": {"documentChanges": True},
                              "didChangeConfiguration": {}}}
        params = {"processId": os.getpid(), "rootUri": Path(root).as_uri(), "capabilities": caps}
        if init_opts:
            params["initializationOptions"] = init_opts
        self.request("initialize", params, lambda _r: self.notify("initialized", {}))

    def _send(self, msg):
        body = json.dumps(msg).encode()
        with self.wlock:
            try:
                self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
                self.proc.stdin.flush()
            except OSError:
                pass

    def request(self, method, params, cb=None):
        rid = self.next_id
        self.next_id += 1
        self.pending[rid] = cb
        msg = {"jsonrpc": "2.0", "id": rid, "method": method}
        if params is not None:
            msg["params"] = params
        self._send(msg)

    def notify(self, method, params=None):
        msg = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self._send(msg)

    def _reader(self):
        out = self.proc.stdout
        while True:
            length = None
            while True:
                line = out.readline()
                if not line:
                    return
                line = line.strip()
                if not line:
                    break
                if line.lower().startswith(b"content-length:"):
                    try:
                        length = int(line.split(b":", 1)[1])
                    except ValueError:  # intestazione malformata (puo' capitare mentre il server si chiude)
                        length = None
            if length is None:
                continue
            try:
                self._dispatch(json.loads(out.read(length)))
            except ValueError:
                pass

    def _dispatch(self, msg):
        if "method" in msg:
            if "id" in msg:  # richiesta dal server
                if msg["method"] == "workspace/applyEdit" and self.on_apply:
                    ui(self.on_apply, (msg.get("params") or {}).get("edit") or {})
                    self._send({"jsonrpc": "2.0", "id": msg["id"], "result": {"applied": True}})
                else:  # altre richieste: rispondiamo "null"
                    self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            elif msg["method"] == "textDocument/publishDiagnostics":
                ui(self.on_diag, msg["params"])
        elif "id" in msg:
            cb = self.pending.pop(msg["id"], None)
            if cb:
                ui(cb, msg.get("result"))

    def stop(self):
        try:
            self.request("shutdown", None)
            self.notify("exit")
            self.proc.terminate()
        except Exception:
            pass


# ----------------------------------------------------------------------------
# Client DAP (Debug Adapter Protocol) per lldb-dap / gdb
# ----------------------------------------------------------------------------
class DapClient:
    """Stessa cornice di LSP (Content-Length + JSON). Callback e eventi arrivano nel thread Tk via ui()."""

    def __init__(self, argv, cwd, on_event, on_exit, on_log, env=None):
        self.on_event, self.on_exit, self.on_log = on_event, on_exit, on_log
        self.proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.seq = 1
        self.pending = {}
        self.wlock = threading.RLock()
        threading.Thread(target=self._reader, daemon=True).start()
        threading.Thread(target=self._errors, daemon=True).start()

    def _send(self, msg):
        with self.wlock:
            msg["seq"] = self.seq
            self.seq += 1
            body = json.dumps(msg).encode()
            try:
                self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
                self.proc.stdin.flush()
            except OSError:
                pass

    def request(self, command, args=None, cb=None):
        with self.wlock:
            self.pending[self.seq] = cb
            msg = {"type": "request", "command": command}
            if args is not None:
                msg["arguments"] = args
            self._send(msg)

    def _reader(self):
        out = self.proc.stdout
        while True:
            length = None
            while True:
                line = out.readline()
                if not line:
                    ui(self.on_exit, self)
                    return
                line = line.strip()
                if not line:
                    break
                if line.lower().startswith(b"content-length:"):
                    try:
                        length = int(line.split(b":", 1)[1])
                    except ValueError:  # intestazione malformata (puo' capitare mentre il server si chiude)
                        length = None
            if length is None:
                continue
            try:
                self._dispatch(json.loads(out.read(length)))
            except ValueError:
                pass

    def _errors(self):
        for raw in self.proc.stderr:
            ui(self.on_log, raw.decode("utf-8", "replace"))

    def _dispatch(self, msg):
        kind = msg.get("type")
        if kind == "event":
            ui(self.on_event, self, msg.get("event"), msg.get("body") or {})
        elif kind == "response":
            cb = self.pending.pop(msg.get("request_seq"), None)
            if cb:
                ui(cb, bool(msg.get("success")), msg.get("body") or {}, msg.get("message") or "")
        elif kind == "request":  # richieste inverse (runInTerminal...): non supportate
            self._send({"type": "response", "request_seq": msg.get("seq"), "success": False,
                        "command": msg.get("command"), "message": "non supportato"})

    def stop(self):
        self.request("disconnect", {"terminateDebuggee": True})

        def kill():
            try:
                self.proc.terminate()
            except OSError:
                pass

        threading.Timer(1.0, kill).start()


def find_dap_adapter(pref="auto"):
    """Ritorna (argv, tipo) con tipo 'lldb' o 'gdb', oppure (None, messaggio d'errore)."""
    def lldb():
        for n in ("lldb-dap", "lldb-vscode"):
            p = shutil.which(n)
            if p:
                return [p]
        c = sorted(glob.glob("/usr/bin/lldb-dap-*") + glob.glob("/usr/bin/lldb-vscode-*")
                   + glob.glob("/usr/lib/llvm-*/bin/lldb-dap") + glob.glob("/usr/lib/llvm-*/bin/lldb-vscode"),
                   reverse=True)
        return [c[0]] if c else None

    def gdb():
        p = shutil.which("gdb")
        if not p:
            return None
        try:
            first = subprocess.run([p, "--version"], capture_output=True, text=True, timeout=5).stdout.splitlines()[0]
            ver = int(re.search(r"(\d+)\.\d+(?:\.\d+)*\S*\s*$", first).group(1))
        except Exception:
            return None
        return [p, "--interpreter=dap"] if ver >= 14 else None

    if pref in ("auto", "lldb-dap"):
        a = lldb()
        if a:
            return a, "lldb"
    if pref in ("auto", "gdb"):
        a = gdb()
        if a:
            return a, "gdb"
    return None, ("Nessun adattatore DAP trovato: installa lldb ('sudo apt install lldb') "
                  "oppure gdb 14 o successivo ('sudo apt install gdb').")


# ----------------------------------------------------------------------------
# Syntax highlighting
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
COLORS = {"kw": "#569cd6", "num": "#b5cea8", "pre": "#c586c0", "str": "#ce9178", "com": "#6a9955"}


def fold_regions(src):
    """List of (open_line, close_line) 1-based for each '{...}' block spanning >=2 lines.
    Ignores braces inside strings/comments (same mask as match_bracket). Used for code folding."""
    mask = bytearray(len(src))
    for name in ("str", "com"):
        for m in RULE_RX[name].finditer(src):
            mask[m.start():m.end()] = b"\1" * (m.end() - m.start())
    starts = [1]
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
                lo = bisect.bisect_right(starts, o)
                hi = bisect.bisect_right(starts, i)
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
# Editor
# ----------------------------------------------------------------------------
class Editor(ttk.Frame):
    def __init__(self, master, app, path):
        super().__init__(master)
        self.app, self.path, self.version = app, path, 1
        self.uri = Path(path).as_uri()
        self.dirty = False
        self.fmt = FileFmt()      # codifica e fine riga del file su disco
        self.ec = {}              # proprieta' di .editorconfig
        self._job = None
        self._n = 0
        self.pop = None
        self.pop_items, self.pop_shown, self.pop_start = [], [], "1.0"
        self.tip = None
        self._hover_job = None
        self._hover_key = None
        self._hover_token = 0
        self._link = None
        self.sig = None           # popup suggerimenti parametri
        self._sig_job = None
        self._sig_token = 0
        self._sig_bold = None
        self._edits_n = 0         # contatore modifiche (per scartare risposte LSP obsolete)
        self._matches = []
        self._mask_cache = None
        self.bp_n = 0             # contatore per i nomi dei segnaposto dei breakpoint
        self.pc_line = None       # riga corrente del debugger
        self.folded = set()       # open_line (1-based) dei blocos collapsed
        self._fold_regions = []   # [(open_line, close_line)] collapsible blocos
        self._fold_open = set()   # open_line (1-based) dei blocos collapsible
        self._hidden_lines = set()  # riges visualmente hidden (inner of a folded block)
        self._fold_n = 0          # contatore for the fold marker column

        self.lines = tk.Text(self, width=5, padx=4, takefocus=0, borderwidth=0, cursor="arrow",
                             background="#252526", foreground="#858585", state="disabled", font=self.app.fonts["editor"])
        self.lines.tag_configure("r", justify="right")
        for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.lines.bind(ev, lambda e: "break")
        self.lines.bind("<Button-1>", self._gutter_click)  # click sul numero di riga = breakpoint
        self.text = tk.Text(self, undo=True, wrap="none", font=self.app.fonts["editor"], background="#1e1e1e",
                            foreground="#d4d4d4", insertbackground="#ffffff",
                            selectbackground="#264f78", borderwidth=0, padx=6)
        self.ysb = ttk.Scrollbar(self, command=self._yview)
        xsb = ttk.Scrollbar(self, orient="horizontal", command=self.text.xview)
        self.text.configure(yscrollcommand=self._on_yscroll, xscrollcommand=xsb.set)
        self.fold = tk.Text(self, width=1, padx=2, takefocus=0, borderwidth=0, cursor="arrow",
                            background="#252526", foreground="#c8c8c8", state="disabled", font=self.app.fonts["editor"])
        self.fold.tag_configure("fm", justify="left")
        for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.fold.bind(ev, lambda e: "break")
        self.fold.bind("<Button-1>", self._fold_click)  # click sul marker = fold/unfold
        self.fold.grid(row=0, column=0, sticky="ns")
        self.lines.grid(row=0, column=1, sticky="ns")
        self.text.grid(row=0, column=2, sticky="nsew")
        self.ysb.grid(row=0, column=3, sticky="ns")
        xsb.grid(row=1, column=2, sticky="ew")
        self.rowconfigure(0, weight=1)
        self.columnconfigure(2, weight=1)
        self._build_find_bar()

        for name, color in COLORS.items():
            self.text.tag_configure(name, foreground=color)
        self.text.tag_configure("d_err", background="#5a1d1d")
        self.text.tag_configure("d_warn", background="#4d3f12")
        self.text.tag_configure("d_unused", foreground="#7c7c7c", underline=True)  # variabili non usate
        self.text.tag_configure("find", background="#5c4a1a")
        self.text.tag_configure("brk", background="#3f5a7a")
        self.text.tag_configure("brk_bad", background="#7a2f2f")
        self.text.tag_configure("link", foreground="#4fc1ff", underline=True)
        self.text.tag_configure("pc", background="#4a4a1f")
        self.text.tag_configure("fold", background="#1e1e1e", foreground="#1e1e1e")  # collapsed: invisible
        self.lines.tag_configure("bpg", background="#b02a2a", foreground="#ffffff")
        self.lines.tag_configure("pcg", background="#d7ba3a", foreground="#000000")
        self.lines.tag_raise("pcg")
        self.text.tag_raise("sel")

        t = self.text
        t.bind("<<Modified>>", self._modified)
        t.bind("<KeyPress>", self._keypress)
        t.bind("<KeyRelease>", self._key_release)
        t.bind("<BackSpace>", self._backspace)
        t.bind("<Control-space>", self.complete)
        t.bind("<F12>", self.goto_def)
        t.bind("<Shift-F12>", self.find_refs)
        t.bind("<F2>", self.rename)
        t.bind("<F9>", lambda e: self.toggle_bp())
        t.bind("<Control-I>", self.format)
        t.bind("<Control-period>", self.quick_fix)
        t.bind("<Alt-Return>", self.quick_fix)
        t.bind("<Control-slash>", self.toggle_comment)
        t.bind("<Control-f>", lambda e: self.show_find(False))
        t.bind("<Control-h>", lambda e: self.show_find(True))
        t.bind("<Down>", lambda e: self._pop_move(1))
        t.bind("<Up>", lambda e: self._pop_move(-1))
        t.bind("<Return>", self._return)
        t.bind("<Tab>", self._tab)
        t.bind("<Escape>", self._escape)
        t.bind("<Button-1>", lambda e: self.close_pop())
        t.bind("<ButtonRelease-1>", lambda e: self.after_idle(self.match_bracket), add="+")
        t.bind("<FocusOut>", lambda e: self.hide_sig(), add="+")
        t.bind("<Control-o>", lambda e: (app.open_file_dialog(), "break")[1])  # evita il default di Tk
        app.bind_zoom(t)
        app.bind_zoom(self.lines)
        t.bind("<Control-Button-1>", lambda e: self._ctrl_click(e, "textDocument/definition"))
        t.bind("<Control-Shift-Button-1>", lambda e: self._ctrl_click(e, "textDocument/declaration"))
        t.bind("<Motion>", self._motion)
        t.bind("<Leave>", self._leave)
        for k in ("Control_L", "Control_R"):
            t.bind(f"<KeyPress-{k}>", self._ctrl_down)
            t.bind(f"<KeyRelease-{k}>", self._ctrl_up)
        for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            t.bind(ev, lambda e: self.hide_tip(), add="+")

    # --- scroll / numeri di riga
    def _yview(self, *a):
        self.text.yview(*a)
        self.lines.yview(*a)
        self.fold.yview(*a)

    def _on_yscroll(self, first, last):
        self.ysb.set(first, last)
        self.lines.yview_moveto(first)
        self.fold.yview_moveto(first)

    def update_lines(self):
        n = int(self.text.index("end-1c").split(".")[0])
        if n != self._n:
            self._n = n
            self.lines.configure(state="normal")
            self.lines.delete("1.0", "end")
            self.lines.insert("1.0", "\n".join(map(str, range(1, n + 1))), "r")
            self.lines.configure(state="disabled")
            self._build_fold_column()
        self.draw_gutter()
        self.lines.yview_moveto(self.text.yview()[0])
        self.fold.yview_moveto(self.text.yview()[0])

    def _build_fold_column(self):
        """Fill the fold marker column: '+' expandable / '-' collapsed on each block start."""
        n = self._n
        rows = [" "] * (n + 1)  # 1-based
        for lo in self._fold_open:
            if 1 <= lo <= n:
                rows[lo] = "-" if lo in self.folded else "+"
        self.fold.configure(state="normal")
        self.fold.delete("1.0", "end")
        self.fold.insert("1.0", "\n".join(rows[1:]), "fm")
        self.fold.configure(state="disabled")

    # --- breakpoint (segnaposto nel testo, quindi seguono le modifiche) e riga corrente del debugger
    def bp_lines(self):
        t = self.text
        return sorted({int(t.index(m).split(".")[0]) for m in t.mark_names() if m.startswith("bp_")})

    def add_bp(self, line):
        if line <= int(self.text.index("end-1c").split(".")[0]):
            self.bp_n += 1
            self.text.mark_set(f"bp_{self.bp_n}", f"{line}.0")

    def toggle_bp(self, line=None):
        t = self.text
        line = line or int(t.index("insert").split(".")[0])
        if line > int(t.index("end-1c").split(".")[0]):
            return "break"
        hit = [m for m in t.mark_names() if m.startswith("bp_") and int(t.index(m).split(".")[0]) == line]
        if hit:
            for m in hit:
                t.mark_unset(m)
        else:
            self.add_bp(line)
        self.draw_gutter()
        self.app.bps_changed(self)
        return "break"

    def _gutter_click(self, e):
        try:
            self.toggle_bp(int(self.lines.index(f"@0,{e.y}").split(".")[0]))
        except tk.TclError:
            pass
        return "break"

    def draw_gutter(self):
        g = self.lines
        g.tag_remove("bpg", "1.0", "end")
        g.tag_remove("pcg", "1.0", "end")
        for ln in self.bp_lines():
            g.tag_add("bpg", f"{ln}.0", f"{ln}.end")
        if self.pc_line:
            g.tag_add("pcg", f"{self.pc_line}.0", f"{self.pc_line}.end")

    # --- folding: collapse/expand a {...} block (function, namespace, ...)
    def recompute_fold(self):
        """Recompute collapsible regions and the set of visually hidden lines."""
        src = self.text.get("1.0", "end-1c")
        self._fold_regions = fold_regions(src)
        self._fold_open = {lo for lo, _hi in self._fold_regions}
        self.folded &= self._fold_open
        hidden = set()
        for lo, hi in self._fold_regions:
            if lo in self.folded:
                hidden.update(range(lo + 1, hi + 1))
        self._hidden_lines = hidden

    def apply_fold_tags(self):
        """Hide inner lines of folded blocks (fg == background -> invisible)."""
        t = self.text
        t.tag_remove("fold", "1.0", "end")
        for ln in self._hidden_lines:
            t.tag_add("fold", f"{ln}.0", f"{ln}.end+1c")

    def toggle_fold(self, line=None):
        """Fold/unfold the block whose '{' is on 'line' (default: cursor line)."""
        t = self.text
        line = line or int(t.index("insert").split(".")[0])
        if line not in self._fold_open:
            return "break"
        if line in self.folded:
            self.folded.discard(line)
        else:
            self.folded.add(line)
        self.recompute_fold()
        self.apply_fold_tags()
        self._build_fold_column()
        self.fold.yview_moveto(t.yview()[0])
        return "break"

    def _fold_click(self, e):
        try:
            self.toggle_fold(int(self.fold.index(f"@0,{e.y}").split(".")[0]))
        except tk.TclError:
            pass
        return "break"

    def set_pc(self, line):
        self.clear_pc()
        self.pc_line = line
        self.text.tag_add("pc", f"{line}.0", f"{line}.end+1c")
        self.text.see(f"{line}.0")
        self.draw_gutter()

    def clear_pc(self):
        if self.pc_line:
            self.text.tag_remove("pc", "1.0", "end")
            self.pc_line = None
            self.draw_gutter()

    # --- highlighting
    def highlight(self):
        src = self.text.get("1.0", "end-1c")
        _starts, idx = make_idx(src)
        for name, rx in RULES:
            self.text.tag_remove(name, "1.0", "end")
            for m in rx.finditer(src):
                self.text.tag_add(name, idx(m.start()), idx(m.end()))
        self.recompute_fold()
        self.apply_fold_tags()

    # --- modifiche e sync con il server
    def _modified(self, _e):
        if not self.text.edit_modified():
            return
        self.text.edit_modified(False)
        self._edits_n += 1
        self.hide_tip()
        if not self.dirty:
            self.dirty = True
            self.app.refresh_tab(self)
        if self._job:
            self.after_cancel(self._job)
        self._job = self.after(300, self.refresh)

    def refresh(self):
        self._job = None
        self.highlight()
        self.update_lines()
        self._build_fold_column()
        self.fold.yview_moveto(self.text.yview()[0])
        self.sync()
        self.app.update_help(self)
        self.app.update_outline(self)
        self.app.bps_refresh(self)
        self.app.asm_refresh(self)
        if self.fbar.winfo_ismapped():
            self.find_mark()

    def _flush(self):
        if self._job:
            self.after_cancel(self._job)
            self.refresh()

    def lsp_open(self):
        if self.app.lsp:
            self.app.unused_prepare(self.path)  # flag extra per le variabili non usate (se attivo)
            self.app.lsp.notify("textDocument/didOpen", {"textDocument": {
                "uri": self.uri, "languageId": "cpp", "version": self.version,
                "text": self.text.get("1.0", "end-1c")}})

    def sync(self):
        if self.app.lsp:
            self.version += 1
            self.app.lsp.notify("textDocument/didChange", {
                "textDocument": {"uri": self.uri, "version": self.version},
                "contentChanges": [{"text": self.text.get("1.0", "end-1c")}]})

    def _ec_fix_buffer(self):
        """trim_trailing_whitespace / insert_final_newline di .editorconfig, applicati nel buffer
        (cosi' l'editor mostra quello che va su disco). Ritorna True se ha cambiato qualcosa."""
        t, ec = self.text, self.ec
        text = t.get("1.0", "end-1c")
        new = ec_prepare_save(text, ec)
        if new == text:
            return False
        if ec.get("trim_trailing_whitespace") == "true":
            _, idx = make_idx(text)
            for m in reversed(list(re.finditer(r"[ \t]+$", text, re.M))):
                t.delete(idx(m.start()), idx(m.end()))
            text = t.get("1.0", "end-1c")
        if ec.get("insert_final_newline") == "true" and text and not text.endswith("\n"):
            t.insert("end-1c", "\n")
        elif ec.get("insert_final_newline") == "false":
            n = len(text) - len(text.rstrip("\n"))
            if n and text.strip("\n"):
                t.delete(f"end-1c-{n}c", "end-1c")
        t.edit_modified(False)  # la modifica fa parte del salvataggio: non deve riaccendere il pallino
        return True

    def save(self):
        self.ec = editorconfig(self.path)
        changed = self._ec_fix_buffer()
        old_enc = self.fmt.enc
        data = encode_text(self.text.get("1.0", "end-1c"), self.fmt)
        write_atomic(self.path, data)
        recovery_drop(self.path)
        if self.fmt.enc != old_enc:
            self.app.status.set(f"{os.path.basename(self.path)} contiene caratteri che non esistono in "
                                f"{old_enc}: salvato in UTF-8")
            self.app.update_fmt()
        if changed:
            self._edits_n += 1
            if self._job:
                self.after_cancel(self._job)
            self.refresh()  # didChange a clangd + evidenziazione
        self.dirty = False
        self.app.refresh_tab(self)
        if self.app.lsp:
            self.app.lsp.notify("textDocument/didSave", {"textDocument": {"uri": self.uri}})

    def apply_edits(self, edits):
        """Applica TextEdit LSP (in ordine inverso, cosi' le posizioni restano valide)."""
        t = self.text
        t.edit_separator()
        for e in sorted(edits, key=lambda e: (e["range"]["start"]["line"], e["range"]["start"]["character"]),
                        reverse=True):
            s, en = e["range"]["start"], e["range"]["end"]
            a, b = f"{s['line'] + 1}.{s['character']}", f"{en['line'] + 1}.{en['character']}"
            if t.compare(a, "!=", b):
                t.delete(a, b)
            if e.get("newText"):
                t.insert(a, e["newText"])
        t.edit_separator()

    # --- Trova / Sostituisci
    def _build_find_bar(self):
        self.fbar = ttk.Frame(self)
        self.fvar, self.rvar = tk.StringVar(), tk.StringVar()
        self.fcase, self.fre = tk.BooleanVar(value=False), tk.BooleanVar(value=False)
        r1 = ttk.Frame(self.fbar)
        r1.pack(fill="x")
        ttk.Label(r1, text="Trova:", width=11).pack(side="left", padx=(4, 0))
        self.fent = ttk.Entry(r1, textvariable=self.fvar, width=34, exportselection=False)
        self.fent.pack(side="left", padx=2, pady=2)
        ttk.Button(r1, text="▲", width=3, command=lambda: self.find_step(-1)).pack(side="left")
        ttk.Button(r1, text="▼", width=3, command=lambda: self.find_step(1)).pack(side="left")
        ttk.Checkbutton(r1, text="Maiuscole", variable=self.fcase, command=self.find_mark).pack(side="left", padx=4)
        ttk.Checkbutton(r1, text="Regex", variable=self.fre, command=self.find_mark).pack(side="left")
        self.fcount = ttk.Label(r1, text="")
        self.fcount.pack(side="left", padx=8)
        ttk.Button(r1, text="✕", width=3, command=self.hide_find).pack(side="right", padx=4)
        self.rrow = ttk.Frame(self.fbar)
        ttk.Label(self.rrow, text="Sostituisci:", width=11).pack(side="left", padx=(4, 0))
        self.rent = ttk.Entry(self.rrow, textvariable=self.rvar, width=34, exportselection=False)
        self.rent.pack(side="left", padx=2, pady=2)
        ttk.Button(self.rrow, text="Sostituisci", command=self.replace_one).pack(side="left", padx=2)
        ttk.Button(self.rrow, text="Sostituisci tutto", command=self.replace_all).pack(side="left")
        self.fbar.grid(row=2, column=0, columnspan=3, sticky="ew")
        self.fbar.grid_remove()
        self.fvar.trace_add("write", lambda *a: self.find_mark())
        for ent in (self.fent, self.rent):
            ent.bind("<Return>", lambda e: (self.find_step(1), "break")[1])
            ent.bind("<Shift-Return>", lambda e: (self.find_step(-1), "break")[1])
            ent.bind("<Escape>", lambda e: (self.hide_find(), "break")[1])
            ent.bind("<Control-f>", lambda e: (self.show_find(False), "break")[1])
            ent.bind("<Control-h>", lambda e: (self.show_find(True), "break")[1])

    def show_find(self, replace=False):
        self.fbar.grid()
        if replace:
            self.rrow.pack(fill="x")
        else:
            self.rrow.pack_forget()
        try:
            sel = self.text.get("sel.first", "sel.last")
            if sel and "\n" not in sel:
                self.fvar.set(sel)
        except tk.TclError:
            pass
        self.fent.focus_set()
        self.fent.selection_range(0, "end")
        self.find_mark()
        return "break"

    def hide_find(self):
        self.fbar.grid_remove()
        self.text.tag_remove("find", "1.0", "end")
        self._matches = []
        self.text.focus_set()

    def _pattern(self):
        s = self.fvar.get()
        if not s:
            return None
        try:
            return re.compile(s if self.fre.get() else re.escape(s),
                              re.M | (0 if self.fcase.get() else re.I))
        except re.error:
            return False

    def find_mark(self):
        t = self.text
        t.tag_remove("find", "1.0", "end")
        self._matches = []
        rx = self._pattern()
        if rx is False:
            self.fcount.configure(text="regex non valida")
            return
        if not rx:
            self.fcount.configure(text="")
            return
        src = t.get("1.0", "end-1c")
        _starts, idx = make_idx(src)
        for m in rx.finditer(src):
            if m.end() == m.start():
                continue
            a, b = idx(m.start()), idx(m.end())
            self._matches.append((a, b))
            t.tag_add("find", a, b)
            if len(self._matches) >= 5000:
                break
        n = len(self._matches)
        self.fcount.configure(text=f"{n} risultati" if n else "nessun risultato")

    def find_step(self, d=1):
        self.find_mark()
        ms, t = self._matches, self.text
        if not ms:
            return
        if d > 0:
            ref = t.index("sel.last") if t.tag_ranges("sel") else t.index("insert")
            pick = next((m for m in ms if t.compare(m[0], ">=", ref)), ms[0])
        else:
            ref = t.index("sel.first") if t.tag_ranges("sel") else t.index("insert")
            pick = next((m for m in reversed(ms) if t.compare(m[0], "<", ref)), ms[-1])
        t.tag_remove("sel", "1.0", "end")
        t.tag_add("sel", pick[0], pick[1])
        t.mark_set("insert", pick[0])
        t.see(pick[0])

    def _expand(self, m):
        rep = self.rvar.get()
        if self.fre.get():
            try:
                return m.expand(rep)
            except (re.error, IndexError):
                pass
        return rep

    def replace_one(self):
        rx = self._pattern()
        if not rx:
            return
        t = self.text
        if t.tag_ranges("sel"):
            m = rx.fullmatch(t.get("sel.first", "sel.last"))
            if m:
                a, b = t.index("sel.first"), t.index("sel.last")
                new = self._expand(m)
                t.delete(a, b)
                t.insert(a, new)
                t.tag_remove("sel", "1.0", "end")
                t.mark_set("insert", t.index(f"{a}+{len(new)}c"))
        self.find_step(1)

    def replace_all(self):
        rx = self._pattern()
        if not rx:
            return
        t = self.text
        src = t.get("1.0", "end-1c")
        ms = [m for m in rx.finditer(src) if m.end() > m.start()]
        if not ms:
            return
        _starts, idx = make_idx(src)
        t.edit_separator()
        for m in reversed(ms):
            a, b = idx(m.start()), idx(m.end())
            t.delete(a, b)
            t.insert(a, self._expand(m))
        t.edit_separator()
        self.app.status.set(f"{len(ms)} sostituzioni")

    # --- tasti
    def _return(self, _e):
        if self.pop:
            self.accept()
            return "break"
        t = self.text
        line = t.get("insert linestart", "insert")
        indent = re.match(r"[ \t]*", line).group()
        if line.rstrip().endswith("{"):
            if t.get("insert", "insert+1c") == "}":  # {|}  ->  apre un blocco con la } sotto
                t.insert("insert", "\n" + indent + ec_indent_unit(self.ec) + "\n" + indent)
                t.mark_set("insert", t.index("insert -1 lines lineend"))
                t.see("insert")
                return "break"
            indent += ec_indent_unit(self.ec)
        t.insert("insert", "\n" + indent)
        t.see("insert")
        return "break"

    def _tab(self, _e):
        if self.pop:
            self.accept()
        else:
            self.text.insert("insert", ec_indent_unit(self.ec))
        return "break"

    def _escape(self, _e):
        had = self.pop or self.sig
        self.close_pop()
        self.hide_sig()
        if had:
            return "break"

    def _keypress(self, e):
        """Chiusura automatica di parentesi e virgolette (e 'scavalca' il carattere di chiusura)."""
        ch = e.char
        if not ch or len(ch) != 1 or (e.state & 0x4) or (e.state & 0x8):  # niente Ctrl/Alt (AltGr ok)
            return None
        t = self.text
        sel = bool(t.tag_ranges("sel"))
        nxt = t.get("insert", "insert+1c")
        if (ch in CLOSERS or ch in "\"'") and nxt == ch and not sel:
            t.mark_set("insert", "insert+1c")
            return "break"
        if ch not in PAIRS:
            return None
        close = PAIRS[ch]
        if sel:  # racchiude la selezione
            a, b = t.index("sel.first"), t.index("sel.last")
            t.mark_set("_pe", b)
            t.mark_gravity("_pe", "left")
            t.insert(b, close)
            t.insert(a, ch)
            t.tag_remove("sel", "1.0", "end")
            t.mark_set("insert", t.index("_pe+1c"))
            t.mark_unset("_pe")
            return "break"
        before = t.get("insert linestart", "insert")
        if ch in "\"'":
            if before.endswith("\\") or (ch == "'" and before[-1:].isalnum()):
                return None
            if len(re.findall(r"(?<!\\)" + ch, before)) % 2 == 1:  # siamo dentro una stringa
                return None
        if nxt.strip() and nxt not in ")]};,>":
            return None
        t.insert("insert", ch + close)
        t.mark_set("insert", "insert-1c")
        return "break"

    def _backspace(self, _e):
        t = self.text
        if t.tag_ranges("sel") or t.compare("insert", "==", "1.0"):
            return None
        prev, nxt = t.get("insert-1c", "insert"), t.get("insert", "insert+1c")
        if prev in PAIRS and PAIRS[prev] == nxt:
            t.delete("insert-1c", "insert+1c")
            return "break"
        return None

    def _key_release(self, e):
        self.after_idle(self.match_bracket)
        if self.sig and e.keysym in ("Up", "Down", "Left", "Right", "BackSpace", "Delete"):
            self._sig_soon()
        if e.keysym in ("Up", "Down", "Return", "Tab", "Escape", "Shift_L", "Shift_R",
                        "Control_L", "Control_R", "Alt_L", "Alt_R", "ISO_Level3_Shift"):
            return
        self.hide_tip()
        before = self.text.get("insert-2c", "insert")
        if e.char in ("(", ",", ")"):
            self._sig_soon()
        if e.char == "." or before in ("->", "::"):
            self.complete()
        elif self.pop:
            if e.keysym != "BackSpace" and not (e.char.isalnum() or e.char == "_"):
                self.close_pop()
            else:
                self.render_pop()

    # --- commenta / decommenta
    def toggle_comment(self, _e=None):
        t = self.text
        try:
            a, b = t.index("sel.first"), t.index("sel.last")
            l1, l2 = int(a.split(".")[0]), int(b.split(".")[0])
            if b.endswith(".0") and l2 > l1:
                l2 -= 1
            sel = True
        except tk.TclError:
            l1 = l2 = int(t.index("insert").split(".")[0])
            sel = False
        rows = list(range(l1, l2 + 1))
        texts = {r: t.get(f"{r}.0", f"{r}.end") for r in rows}
        body = [r for r in rows if texts[r].strip()]
        if not body:
            return "break"
        t.edit_separator()
        if all(texts[r].lstrip().startswith("//") for r in body):
            for r in body:
                m = re.match(r"([ \t]*)// ?", texts[r])
                t.delete(f"{r}.{len(m.group(1))}", f"{r}.{m.end()}")
        else:
            col = min(len(texts[r]) - len(texts[r].lstrip()) for r in body)
            for r in body:
                t.insert(f"{r}.{col}", "// ")
        t.edit_separator()
        if sel:
            t.tag_remove("sel", "1.0", "end")
            t.tag_add("sel", f"{l1}.0", f"{l2}.end")
        return "break"

    # --- parentesi corrispondente
    def _mask(self, src):
        """Maschera dei caratteri dentro stringhe e commenti (da ignorare nella ricerca della parentesi)."""
        if self._mask_cache and self._mask_cache[0] == src:
            return self._mask_cache[1]
        mask = bytearray(len(src))
        for name in ("str", "com"):
            for m in RULE_RX[name].finditer(src):
                mask[m.start():m.end()] = b"\1" * (m.end() - m.start())
        self._mask_cache = (src, mask)
        return mask

    def match_bracket(self):
        self.app.asm_cursor(self)  # dopo ogni tasto/click: l'assembly segue il cursore (esce subito se spento)
        self.app.diagram_cursor(self)  # il diagramma segue il cursore
        t = self.text
        t.tag_remove("brk", "1.0", "end")
        t.tag_remove("brk_bad", "1.0", "end")
        ins = t.index("insert")
        cands = ([t.index("insert-1c")] if ins != "1.0" else []) + [ins]
        for idx_ in cands:
            ch = t.get(idx_)
            if ch not in OPENERS and ch not in CLOSERS:
                continue
            src = t.get("1.0", "end-1c")
            starts, idx = make_idx(src)
            ln, col = map(int, idx_.split("."))
            off = starts[ln - 1] + col
            mask = self._mask(src)
            if off >= len(src) or mask[off]:
                continue
            if ch in OPENERS:
                target, step, stop = OPENERS[ch], 1, min(len(src), off + 60000)
            else:
                target, step, stop = CLOSERS[ch], -1, max(-1, off - 60000)
            depth, found = 0, None
            for i in range(off + step, stop, step):
                if mask[i]:
                    continue
                c = src[i]
                if c == ch:
                    depth += 1
                elif c == target:
                    if depth == 0:
                        found = i
                        break
                    depth -= 1
            if found is None:
                t.tag_add("brk_bad", idx(off), idx(off + 1))
            else:
                t.tag_add("brk", idx(off), idx(off + 1))
                t.tag_add("brk", idx(found), idx(found + 1))
            return

    # --- completamento
    def complete(self, _e=None):
        if not self.app.lsp:
            return "break"
        self._flush()
        line, col = map(int, self.text.index("insert").split("."))
        self.app.lsp.request("textDocument/completion", {
            "textDocument": {"uri": self.uri},
            "position": {"line": line - 1, "character": col}}, self.show_pop)
        return "break"

    def _word_start(self):
        before = self.text.get("insert linestart", "insert")
        n = len(re.search(r"\w*$", before).group())
        return self.text.index(f"insert-{n}c")

    def show_pop(self, result):
        items = result.get("items", []) if isinstance(result, dict) else (result or [])
        if not items:
            return
        items.sort(key=lambda i: i.get("sortText") or i.get("label", ""))
        self.pop_items = items
        self.pop_start = self._word_start()
        self.render_pop()

    def render_pop(self):
        if not self.pop_items:
            return
        prefix = self.text.get(self.pop_start, "insert").lower()
        shown = [i for i in self.pop_items
                 if prefix in (i.get("filterText") or i.get("label", "")).strip().lower()]
        if not shown:
            return self.close_pop()
        self.pop_shown = shown[:200]
        if not self.pop:
            self.pop = tk.Toplevel(self)
            self.pop.wm_overrideredirect(True)
            self.lb = tk.Listbox(self.pop, height=10, width=52, font=self.app.fonts["editor"], activestyle="none",
                                 exportselection=False, background="#252526", foreground="#d4d4d4",
                                 selectbackground="#094771")
            self.lb.pack()
            self.app.bind_zoom(self.lb)
            self.lb.bind("<Double-Button-1>", lambda e: self.accept())
        self.lb.delete(0, "end")
        for i in self.pop_shown:
            detail = i.get("detail", "")[:28]
            self.lb.insert("end", i.get("label", "").strip() + (("   " + detail) if detail else ""))
        self.lb.selection_set(0)
        bbox = self.text.bbox("insert")
        if bbox:
            x = self.text.winfo_rootx() + bbox[0]
            y = self.text.winfo_rooty() + bbox[1] + bbox[3]
            self.pop.wm_geometry(f"+{x}+{y}")

    def _pop_move(self, d):
        if not self.pop:
            return None
        cur = self.lb.curselection()
        i = max(0, min(len(self.pop_shown) - 1, (cur[0] if cur else 0) + d))
        self.lb.selection_clear(0, "end")
        self.lb.selection_set(i)
        self.lb.see(i)
        return "break"

    def accept(self):
        sel = self.lb.curselection() if self.pop else ()
        if not sel:
            return self.close_pop()
        it = self.pop_shown[sel[0]]
        txt = (it.get("textEdit") or {}).get("newText") or it.get("insertText") \
            or it.get("label", "").strip()
        self.close_pop()
        self.text.delete(self.pop_start, "insert")
        self.text.insert("insert", txt)

    def close_pop(self):
        if self.pop:
            self.pop.destroy()
            self.pop = None

    # --- suggerimenti sui parametri
    def _sig_soon(self):
        if self._sig_job:
            self.after_cancel(self._sig_job)
        self._sig_job = self.after(120, self.show_sig)

    def show_sig(self):
        self._sig_job = None
        if not self.app.lsp:
            return
        self._flush()
        self._sig_token += 1
        token = self._sig_token
        line, col = map(int, self.text.index("insert").split("."))
        self.app.lsp.request("textDocument/signatureHelp", {
            "textDocument": {"uri": self.uri},
            "position": {"line": line - 1, "character": col}},
            lambda r: self._render_sig(r, token))

    def _render_sig(self, res, token):
        if token != self._sig_token:
            return
        sigs = (res or {}).get("signatures") or []
        if not sigs:
            return self.hide_sig()
        n = len(sigs)
        i = min(max(res.get("activeSignature") or 0, 0), n - 1)
        sig = sigs[i]
        label = sig.get("label", "")
        params = sig.get("parameters") or []
        ap = sig.get("activeParameter", res.get("activeParameter"))
        hl = None
        if isinstance(ap, int) and 0 <= ap < len(params):
            pl = params[ap].get("label")
            if isinstance(pl, list) and len(pl) == 2:
                hl = (pl[0], pl[1])
            elif isinstance(pl, str):
                s = label.find(pl, max(label.find("(") + 1, 0))
                if s >= 0:
                    hl = (s, s + len(pl))
        doc = md_to_text(sig["documentation"]) if sig.get("documentation") else ""
        prefix = f"({i + 1}/{n}) " if n > 1 else ""
        head = prefix + label
        if self.sig:
            self.sig.destroy()
            self.sig = None
        if self._sig_bold is None:
            self._sig_bold = tkfont.Font(font=self.app.fonts["editor"])
        self._sig_bold.configure(size=self.app.zoom["editor"], weight="bold")
        lines = (head + ("\n" + doc if doc else "")).splitlines() or [head]
        width = min(max(len(x) for x in lines) + 1, 110)
        height = min(sum(max(1, -(-len(x) // width)) for x in lines), 12)
        self.sig = tk.Toplevel(self)
        self.sig.wm_overrideredirect(True)
        tb = tk.Text(self.sig, width=width, height=height, wrap="word", font=self.app.fonts["editor"],
                     background="#252526", foreground="#d4d4d4", relief="solid", borderwidth=1,
                     padx=8, pady=4, cursor="arrow", highlightthickness=0)
        tb.tag_configure("cur", foreground="#ffcb6b", font=self._sig_bold)
        tb.tag_configure("doc", foreground="#9d9d9d")
        tb.insert("end", head)
        if hl:
            tb.tag_add("cur", f"1.{hl[0] + len(prefix)}", f"1.{hl[1] + len(prefix)}")
        if doc:
            tb.insert("end", "\n" + doc, "doc")
        tb.configure(state="disabled")
        tb.pack()
        bbox = self.text.bbox("insert")
        if bbox:
            self.sig.update_idletasks()
            x = self.text.winfo_rootx() + bbox[0]
            top = self.text.winfo_rooty() + bbox[1]
            y = top - self.sig.winfo_reqheight() - 4
            if y < 0:
                y = top + bbox[3] + 4
            self.sig.wm_geometry(f"+{x}+{y}")

    def hide_sig(self):
        self._sig_token += 1
        if self._sig_job:
            self.after_cancel(self._sig_job)
            self._sig_job = None
        if self.sig:
            self.sig.destroy()
            self.sig = None

    # --- correzioni rapide (code action)
    def quick_fix(self, _e=None):
        if not self.app.lsp:
            return "break"
        self._flush()
        t = self.text
        try:
            a, b = t.index("sel.first"), t.index("sel.last")
        except tk.TclError:
            a = b = t.index("insert")
        (l1, c1), (l2, c2) = (map(int, a.split(".")), map(int, b.split(".")))
        start, end = (l1 - 1, c1), (l2 - 1, c2)
        diags = self.app.diags.get(self.uri, [])

        def pos(p):
            return p["line"], p["character"]

        hit = [d for d in diags if pos(d["range"]["start"]) <= end and pos(d["range"]["end"]) >= start]
        rng = {"start": {"line": start[0], "character": start[1]}, "end": {"line": end[0], "character": end[1]}}
        if not hit:  # cursore sulla riga giusta ma fuori dalla colonna: usa la diagnostica della riga
            hit = [d for d in diags if d["range"]["start"]["line"] <= end[0] <= d["range"]["end"]["line"]]
            if hit:
                rng = hit[0]["range"]
        bbox = t.bbox("insert")
        x = t.winfo_rootx() + (bbox[0] if bbox else 0)
        y = t.winfo_rooty() + (bbox[1] + bbox[3] if bbox else 0)
        self.app.lsp.request("textDocument/codeAction", {
            "textDocument": {"uri": self.uri}, "range": rng, "context": {"diagnostics": hit}},
            lambda r: self._show_actions(r, x, y))
        return "break"

    def _show_actions(self, actions, x, y):
        actions = [a for a in (actions or []) if a.get("title")]
        if not actions:
            self.app.status.set("Nessuna correzione rapida disponibile qui")
            return
        actions.sort(key=lambda a: (0 if a.get("kind", "").startswith("quickfix") else 1))
        menu = tk.Menu(self, tearoff=0)
        for a in actions:
            menu.add_command(label=a["title"], command=lambda a=a: self.app.run_code_action(a))
        try:
            menu.tk_popup(x, y)
        finally:
            menu.grab_release()

    # --- formattazione (clang-format via clangd)
    def format(self, _e=None, then=None):
        done = []

        def finish():
            if not done:
                done.append(1)
                if then:
                    then()

        if not self.app.lsp:
            finish()
            return "break"
        self._flush()
        t = self.text
        n0, pos = self._edits_n, t.index("insert")
        params = {"textDocument": {"uri": self.uri}, "options": {"tabSize": 4, "insertSpaces": True}}
        method = "textDocument/formatting"
        if t.tag_ranges("sel"):
            (l1, c1), (l2, c2) = (map(int, t.index(i).split(".")) for i in ("sel.first", "sel.last"))
            params["range"] = {"start": {"line": l1 - 1, "character": c1}, "end": {"line": l2 - 1, "character": c2}}
            method = "textDocument/rangeFormatting"

        def cb(edits):
            if done:
                return
            if edits and self._edits_n == n0:
                self.apply_edits(edits)
                t.mark_set("insert", pos)
                t.see("insert")
                self.app.status.set("Formattato")
            elif edits:
                self.app.status.set("Formattazione saltata: il file e' cambiato nel frattempo")
            finish()

        self.app.lsp.request(method, params, cb)
        if then:
            self.after(3000, finish)  # se clangd non risponde, salva comunque
        return "break"

    # --- trova riferimenti / rinomina
    def find_refs(self, _e=None):
        if not self.app.lsp:
            return "break"
        self._flush()
        line, col = map(int, self.text.index("insert").split("."))
        self.app.lsp.request("textDocument/references", {
            "textDocument": {"uri": self.uri}, "position": {"line": line - 1, "character": col},
            "context": {"includeDeclaration": True}}, self.app.show_refs)
        return "break"

    def rename(self, _e=None):
        if not self.app.lsp:
            return "break"
        self._flush()
        w = self._word_at("insert") or self._word_at("insert-1c")
        old = w[2] if w else ""
        new = simpledialog.askstring("Rinomina simbolo", f"Nuovo nome per '{old}':", initialvalue=old, parent=self)
        if not new or new == old:
            return "break"
        line, col = map(int, (w[0] if w else self.text.index("insert")).split("."))
        self.app.lsp.request("textDocument/rename", {
            "textDocument": {"uri": self.uri}, "position": {"line": line - 1, "character": col},
            "newName": new.strip()}, self.app.rename_done)
        return "break"

    # --- definizione, Ctrl+click, link e tooltip
    def goto_def(self, _e=None, index=None, method="textDocument/definition"):
        if not self.app.lsp:
            return "break"
        self._flush()
        line, col = map(int, (index or self.text.index("insert")).split("."))
        params = {"textDocument": {"uri": self.uri},
                  "position": {"line": line - 1, "character": col}}

        def cb(res):
            if not res and method.endswith("definition"):  # nessuna definizione: prova la dichiarazione
                self.app.lsp.request("textDocument/declaration", params, self._on_def)
            else:
                self._on_def(res)

        self.app.lsp.request(method, params, cb)
        return "break"

    def _word_at(self, index):
        """(inizio, fine, parola) dell'identificatore sotto 'index', oppure None."""
        line, col = map(int, self.text.index(index).split("."))
        src = self.text.get(f"{line}.0", f"{line}.end")
        for m in re.finditer(r"[A-Za-z_]\w*", src):
            if m.start() <= col < m.end():
                return f"{line}.{m.start()}", f"{line}.{m.end()}", m.group()
        return None

    def _ctrl_click(self, e, method):
        self.close_pop()
        self.hide_tip()
        w = self._word_at(f"@{e.x},{e.y}")
        if w:
            self.text.mark_set("insert", w[0])
            self.goto_def(index=w[0], method=method)
        return "break"

    def _set_link(self, w):
        if self._link == w[:2]:
            return
        self._clear_link()
        self.text.tag_add("link", w[0], w[1])
        self.text.configure(cursor="hand2")
        self._link = w[:2]

    def _clear_link(self):
        if self._link:
            self.text.tag_remove("link", "1.0", "end")
            self.text.configure(cursor="xterm")
            self._link = None

    def _ctrl_down(self, _e):
        x = self.text.winfo_pointerx() - self.text.winfo_rootx()
        y = self.text.winfo_pointery() - self.text.winfo_rooty()
        if 0 <= x < self.text.winfo_width() and 0 <= y < self.text.winfo_height():
            w = self._word_at(f"@{x},{y}")
            if w:
                self._set_link(w)

    def _ctrl_up(self, _e):
        self._clear_link()

    def _leave(self, _e):
        self._clear_link()
        self.hide_tip()

    def _motion(self, e):
        w = self._word_at(f"@{e.x},{e.y}")
        if (e.state & 0x4) and w:  # Ctrl premuto
            self._set_link(w)
        else:
            self._clear_link()
        key = w[0] if w else None
        if key == self._hover_key:
            return
        self.hide_tip()
        self._hover_key = key
        if w and self.app.lsp and not self.pop:
            self._hover_job = self.after(450, lambda: self._do_hover(w, e.x_root, e.y_root))

    def hide_tip(self):
        self._hover_token += 1  # invalida le risposte hover ancora in volo
        self._hover_key = None
        if self._hover_job:
            self.after_cancel(self._hover_job)
            self._hover_job = None
        if self.tip:
            self.tip.destroy()
            self.tip = None

    def _do_hover(self, w, xr, yr):
        self._hover_job = None
        token = self._hover_token
        if self.app.dbg_can_eval():  # in debug il tooltip mostra il valore della variabile
            def got(val, _msg):
                if token != self._hover_token:
                    return
                if val is not None:
                    self._tip_box(f"{w[2]} = {val}", xr, yr)
                else:
                    self._hover_lsp(w, xr, yr, token)
            self.app.dbg_eval(w[2], "hover", got)
        else:
            self._hover_lsp(w, xr, yr, token)

    def _hover_lsp(self, w, xr, yr, token):
        if not self.app.lsp:
            return
        self._flush()
        line, col = map(int, w[0].split("."))
        self.app.lsp.request("textDocument/hover", {
            "textDocument": {"uri": self.uri},
            "position": {"line": line - 1, "character": col}},
            lambda r: self._show_tip(r, token, xr, yr))

    def _show_tip(self, res, token, xr, yr):
        if token != self._hover_token or not res or self.pop:
            return
        txt = md_to_text(res.get("contents"))
        if not txt:
            return
        self._tip_box(txt, xr, yr)

    def _tip_box(self, txt, xr, yr):
        if self.tip:
            self.tip.destroy()
        self.tip = tk.Toplevel(self)
        self.tip.wm_overrideredirect(True)
        tk.Label(self.tip, text=txt, justify="left", anchor="w", font=self.app.fonts["editor"],
                 background="#252526", foreground="#d4d4d4", relief="solid", borderwidth=1,
                 padx=8, pady=6, wraplength=700).pack()
        self.tip.wm_geometry(f"+{xr + 14}+{yr + 20}")

    def _on_def(self, res):
        if not res:
            self.app.status.set("Nessuna definizione/dichiarazione trovata")
            return
        loc = res[0] if isinstance(res, list) else res
        uri = loc.get("uri") or loc.get("targetUri")
        rng = loc.get("range") or loc.get("targetSelectionRange")
        self.app.goto(uri_to_path(uri), rng["start"]["line"] + 1, rng["start"]["character"])

    def set_diags(self, diags):
        for tag in ("d_err", "d_warn", "d_unused"):
            self.text.tag_remove(tag, "1.0", "end")
        unused_on = self.app.cfg.get("unused_vars", True)
        for d in diags:
            s, e = d["range"]["start"], d["range"]["end"]
            a, b = f"{s['line'] + 1}.{s['character']}", f"{e['line'] + 1}.{e['character']}"
            if self.text.compare(a, "==", b):
                b = f"{a}+1c"
            if unused_on and is_unused_diag(d):
                tag = "d_unused"
            else:
                tag = "d_err" if d.get("severity", 1) == 1 else "d_warn"
            self.text.tag_add(tag, a, b)


# ----------------------------------------------------------------------------
# Notebook con pulsante di chiusura e parser della documentazione (Javadoc/Doxygen)
# ----------------------------------------------------------------------------
class CloseableNotebook(ttk.Notebook):
    """ttk.Notebook con una X su ogni scheda (click sinistro sulla X o click centrale sulla scheda)."""
    _style_ready = False
    _imgs = ()

    def __init__(self, master, on_close, **kw):
        self.on_close = on_close
        if self._init_style(master):
            kw["style"] = "CustomNotebook"
        super().__init__(master, **kw)
        self._pressed = None
        self.bind("<ButtonPress-1>", self._press, True)
        self.bind("<ButtonRelease-1>", self._release)
        self.bind("<ButtonRelease-2>", self._middle)

    @classmethod
    def _init_style(cls, master):
        if cls._style_ready:
            return True
        try:
            def x_image(name, color):
                im = tk.PhotoImage(master=master, name=name, width=10, height=10)
                for i in range(1, 9):
                    for x in (i, min(i + 1, 9)):
                        im.put(color, to=(x, i))
                        im.put(color, to=(9 - x, i))
                return im

            cls._imgs = (x_image("img_close", "#8a8a8a"), x_image("img_closeactive", "#e04848"),
                         x_image("img_closepressed", "#a02020"))
            st = ttk.Style(master)
            st.element_create("close", "image", "img_close",
                              ("active", "pressed", "!disabled", "img_closepressed"),
                              ("active", "!disabled", "img_closeactive"), border=8, sticky="")
            st.layout("CustomNotebook", [("CustomNotebook.client", {"sticky": "nswe"})])
            st.layout("CustomNotebook.Tab", [("CustomNotebook.tab", {"sticky": "nswe", "children": [
                ("CustomNotebook.padding", {"side": "top", "sticky": "nswe", "children": [
                    ("CustomNotebook.focus", {"side": "top", "sticky": "nswe", "children": [
                        ("CustomNotebook.label", {"side": "left", "sticky": ""}),
                        ("CustomNotebook.close", {"side": "left", "sticky": ""})]})]})]})])
            cls._style_ready = True
            return True
        except tk.TclError:
            return False

    def _tab_at(self, x, y):
        try:
            return self.index(f"@{x},{y}")
        except tk.TclError:
            return None

    def _press(self, e):
        if "close" in self.identify(e.x, e.y):
            self._pressed = self._tab_at(e.x, e.y)
            self.state(["pressed"])
            return "break"

    def _release(self, e):
        if not self.instate(["pressed"]):
            return
        self.state(["!pressed"])
        idx = self._tab_at(e.x, e.y)
        if idx is not None and idx == self._pressed and "close" in self.identify(e.x, e.y):
            self.on_close(self.nametowidget(self.tabs()[idx]))
        self._pressed = None

    def _middle(self, e):
        idx = self._tab_at(e.x, e.y)
        if idx is not None:
            self.on_close(self.nametowidget(self.tabs()[idx]))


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
# Applicazione
# ----------------------------------------------------------------------------
class DebugMixin:
    """Debugger via DAP: breakpoint, passo-passo, stack, variabili, console."""

    def dbg_init(self):
        self.dbg = None
        self.dbg_kind = ""
        self.dbg_state = None  # None | "starting" | "running" | "stopped"
        self.dbg_ready = False
        self.dbg_thread = None
        self.dbg_frames = []
        self.dbg_frame = None
        self.dbg_exit_code = None
        self._dbg_stopped_once = False
        self._dbg_tok = 0
        self._bp_sent = {}
        self._var_refs = {}

    def _build_debug(self, parent):
        f = ttk.Frame(parent)
        pw = tk.PanedWindow(f, orient="horizontal", sashwidth=4)
        pw.pack(fill="both", expand=True)
        sf = ttk.Frame(pw)
        ttk.Label(sf, text="Stack").pack(anchor="w", padx=4)
        self.dbg_stack = tk.Listbox(sf, font=self.fonts["problems"], activestyle="none", exportselection=False)
        self.dbg_stack.pack(fill="both", expand=True)
        self.dbg_stack.bind("<<ListboxSelect>>", self._dbg_pick_frame)
        pw.add(sf, width=300)
        vf = ttk.Frame(pw)
        ttk.Label(vf, text="Variabili").pack(anchor="w", padx=4)
        self.dbg_vars = ttk.Treeview(vf, columns=("value", "type"), selectmode="browse")
        for col, txt, w in (("#0", "Nome", 160), ("value", "Valore", 260), ("type", "Tipo", 120)):
            self.dbg_vars.heading(col, text=txt)
            self.dbg_vars.column(col, width=w, stretch=(col == "value"))
        vsb = ttk.Scrollbar(vf, command=self.dbg_vars.yview)
        self.dbg_vars.configure(yscrollcommand=vsb.set)
        vsb.pack(side="right", fill="y")
        self.dbg_vars.pack(fill="both", expand=True)
        self.dbg_vars.bind("<<TreeviewOpen>>", self._dbg_var_open)
        pw.add(vf, width=560)
        cf = ttk.Frame(pw)
        ttk.Label(cf, text="Valuta espressione (Invio)").pack(anchor="w", padx=4)
        self.dbg_expr = ttk.Entry(cf)
        self.dbg_expr.pack(side="bottom", fill="x", padx=2, pady=2)
        self.dbg_expr.bind("<Return>", self._dbg_repl)
        self.dbg_con = tk.Text(cf, height=6, width=30, wrap="word", font=self.fonts["output"],
                               background="#1e1e1e", foreground="#d4d4d4", borderwidth=0)
        self.dbg_con.pack(fill="both", expand=True)
        pw.add(cf)
        return f

    # --- breakpoint
    def get_bps(self, path):
        ed = self.editors.get(path)
        return ed.bp_lines() if ed else list(self.cfg.get("breakpoints", {}).get(path, []))

    def store_bps(self, ed):
        d = self.cfg.setdefault("breakpoints", {})
        lines = ed.bp_lines()
        if lines:
            d[ed.path] = lines
        else:
            d.pop(ed.path, None)

    def _bp_paths(self):
        return set(self.cfg.get("breakpoints", {})) | set(self.editors)

    def bps_changed(self, ed):
        if self.dbg_ready:
            self.dbg_send_bps(ed.path)

    def bps_refresh(self, ed):  # righe spostate dalle modifiche: riallinea il debugger
        if self.dbg_ready and tuple(ed.bp_lines()) != self._bp_sent.get(ed.path):
            self.dbg_send_bps(ed.path)

    def dbg_send_bps(self, path):
        lines = self.get_bps(path)
        if not lines and path not in self._bp_sent:
            return
        self._bp_sent[path] = tuple(lines)
        self.dbg.request("setBreakpoints", {"source": {"path": path}, "lines": lines,
                                            "breakpoints": [{"line": n} for n in lines]},
                         lambda ok, _b, msg: None if ok else self._con_write(f"breakpoint rifiutati: {msg}\n"))

    def dbg_clear_bps(self):
        for ed in self.editors.values():
            for m in [m for m in ed.text.mark_names() if m.startswith("bp_")]:
                ed.text.mark_unset(m)
            ed.draw_gutter()
        self.cfg["breakpoints"] = {}
        if self.dbg_ready:
            for p in list(self._bp_sent):
                self.dbg_send_bps(p)
        self.status.set("Breakpoint rimossi")

    # --- avvio e fine sessione
    def dbg_launch(self, exe, args, cwd):
        if self.dbg:
            self.status.set("Debug gia' in corso (Shift+F5 per fermarlo)")
            return
        argv, kind = find_dap_adapter(self.cfg.get("debug_adapter", "auto"))
        if not argv:
            messagebox.showerror("CppIDE", kind, parent=self)
            return
        try:
            client = DapClient(argv, cwd, self._dbg_event, self._dbg_exit, self._dbg_log,
                               env=self.run_env(debug=True))
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile avviare {argv[0]}: {e}", parent=self)
            return
        self.dbg, self.dbg_kind, self.dbg_state = client, kind, "starting"
        self.dbg_ready, self.dbg_exit_code, self._dbg_stopped_once = False, None, False
        self._bp_sent = {}
        self.dbg_stack.delete(0, "end")
        self.dbg_vars.delete(*self.dbg_vars.get_children())
        self.bottom.select(self.debug_frame)
        self.out_write(f"[debug con {os.path.basename(argv[0])}] {exe} {' '.join(args)}\n")
        self.status.set("Debug: avvio...")

        def after_init(ok, _body, msg):
            if client is not self.dbg:
                return
            if not ok:
                return self._dbg_finish("initialize non riuscita: " + msg)
            la = {"program": exe, "args": args, "cwd": cwd}
            if kind == "lldb":
                la["stopOnEntry"] = False
            client.request("launch", la, lambda ok2, _b, m2: None if ok2 else self._dbg_finish("launch: " + m2))

        client.request("initialize", {"clientID": "cppide", "clientName": "CppIDE", "adapterID": kind,
                                      "pathFormat": "path", "linesStartAt1": True, "columnsStartAt1": True,
                                      "supportsVariableType": True, "supportsRunInTerminalRequest": False},
                       after_init)

    def dbg_stop(self):
        self._dbg_finish("interrotto")

    def dbg_shutdown(self):
        c, self.dbg = self.dbg, None
        if c:
            c.stop()

    def _dbg_log(self, text):
        self.out_write("[adattatore] " + text)

    def _dbg_exit(self, client):
        if client is self.dbg:
            self._dbg_finish("adattatore terminato")

    def _dbg_finish(self, why=""):
        c = self.dbg
        if not c:
            return
        had_bps = any(self.get_bps(p) for p in self._bp_paths())
        self.dbg, self.dbg_state, self.dbg_ready = None, None, False
        self.dbg_frames, self.dbg_frame, self._bp_sent, self._var_refs = [], None, {}, {}
        c.stop()
        self.dbg_clear_pc()
        self.dbg_stack.delete(0, "end")
        self.dbg_vars.delete(*self.dbg_vars.get_children())
        msg = "debug terminato" + (f" ({why})" if why else "") + \
              (f", codice {self.dbg_exit_code}" if self.dbg_exit_code is not None else "")
        self.out_write(f"[{msg}]\n")
        if had_bps and not self._dbg_stopped_once and why != "interrotto":
            self.out_write("[nessun breakpoint raggiunto: il progetto e' compilato con simboli di debug (-g)? "
                           "Usa Build > Tipo di build > Debug e F6]\n")
        self.status.set(msg)

    # --- eventi dall'adattatore
    def _dbg_event(self, client, ev, body):
        if client is not self.dbg:
            return
        if ev == "initialized":
            self.dbg_ready = True
            for p in self._bp_paths():
                if self.get_bps(p):
                    self.dbg_send_bps(p)
            client.request("configurationDone", {}, None)
            self.dbg_state = "running"
            self.status.set("Debug: in esecuzione")
        elif ev == "stopped":
            self._dbg_stopped_once = True
            self.dbg_state = "stopped"
            self._dbg_tok += 1
            self.dbg_thread = body.get("threadId") or self.dbg_thread or 1
            desc = body.get("text") or body.get("description") or body.get("reason", "")
            self.status.set(f"Debug: fermo ({desc})")
            self.bottom.select(self.debug_frame)
            self._dbg_fetch_stack(self.dbg_thread, self._dbg_tok)
        elif ev == "continued":
            self.dbg_state = "running"
        elif ev == "output":
            banner = self.dbg_state == "starting" and self.dbg_kind == "gdb"  # gdb stampa il suo banner
            if body.get("category") != "telemetry" and not banner:
                self.out_write(body.get("output", ""))
        elif ev == "exited":
            self.dbg_exit_code = body.get("exitCode")
        elif ev == "terminated":
            self._dbg_finish("")

    def _dbg_fetch_stack(self, tid, tok):
        def cb(ok, body, _msg):
            if tok != self._dbg_tok or not self.dbg:
                return
            self.dbg_frames = body.get("stackFrames", []) if ok else []
            self.dbg_stack.delete(0, "end")
            pick = None
            for i, fr in enumerate(self.dbg_frames):
                src = (fr.get("source") or {}).get("path", "")
                where = f"   {os.path.basename(src)}:{fr.get('line', '')}" if src else ""
                self.dbg_stack.insert("end", f"#{i}  {fr.get('name', '?')}{where}")
                if pick is None and src and os.path.isfile(src):
                    pick = i  # il primo frame con sorgente (salta libc, ecc.)
            if pick is None and self.dbg_frames:
                pick = 0
            if pick is not None:
                self.dbg_stack.selection_clear(0, "end")
                self.dbg_stack.selection_set(pick)
                self._dbg_select(pick, tok)

        self.dbg.request("stackTrace", {"threadId": tid, "startFrame": 0, "levels": 50}, cb)

    def _dbg_pick_frame(self, _e):
        sel = self.dbg_stack.curselection()
        if sel and self.dbg_state == "stopped":
            self._dbg_select(sel[0], self._dbg_tok)

    def _dbg_select(self, i, tok):
        fr = self.dbg_frames[i]
        self.dbg_frame = fr.get("id")
        src = (fr.get("source") or {}).get("path", "")
        line = fr.get("line") or 1
        self.dbg_clear_pc()
        if src and os.path.isfile(src):
            self.goto(src, line, 0, record=False)
            ed = self.editors.get(str(Path(src).resolve()))
            if ed:
                ed.set_pc(line)
        self.dbg.request("scopes", {"frameId": self.dbg_frame}, lambda ok, b, _m: self._dbg_scopes(ok, b, tok))

    def dbg_clear_pc(self):
        for ed in self.editors.values():
            ed.clear_pc()

    def _dbg_scopes(self, ok, body, tok):
        if tok != self._dbg_tok or not ok or not self.dbg:
            return
        self.dbg_vars.delete(*self.dbg_vars.get_children())
        self._var_refs = {}
        for n, sc in enumerate(body.get("scopes", [])):
            iid = self.dbg_vars.insert("", "end", text=sc.get("name", "?"), values=("", ""))
            ref = sc.get("variablesReference", 0)
            if not ref:
                continue
            self._var_refs[iid] = ref
            self.dbg_vars.insert(iid, "end", text="…")
            if n == 0:  # il primo scope (variabili locali) si apre da solo
                self.dbg_vars.item(iid, open=True)
                self._dbg_expand(iid)

    def _dbg_expand(self, iid):
        ref = self._var_refs.get(iid)
        if not ref or not self.dbg:
            return
        tok = self._dbg_tok

        def cb(ok, body, msg):
            if tok != self._dbg_tok or not self.dbg_vars.exists(iid):
                return
            for k in self.dbg_vars.get_children(iid):
                self.dbg_vars.delete(k)
            if not ok:
                self.dbg_vars.insert(iid, "end", text="(errore)", values=(msg, ""))
                return
            for v in body.get("variables", []):
                val = str(v.get("value", "")).replace("\n", " ")[:300]
                k = self.dbg_vars.insert(iid, "end", text=v.get("name", "?"), values=(val, v.get("type", "")))
                r = v.get("variablesReference", 0)
                if r:
                    self._var_refs[k] = r
                    self.dbg_vars.insert(k, "end", text="…")

        self.dbg.request("variables", {"variablesReference": ref}, cb)

    def _dbg_var_open(self, _e):
        iid = self.dbg_vars.focus()
        kids = self.dbg_vars.get_children(iid)
        if len(kids) == 1 and self.dbg_vars.item(kids[0], "text") == "…":
            self._dbg_expand(iid)

    # --- comandi
    def dbg_cmd(self, cmd):
        """continue (o avvia), next, stepIn, stepOut, pause."""
        if not self.dbg:
            if cmd == "continue":
                self.run_target(debug=True)
            return
        if cmd == "pause":
            if self.dbg_state == "running":
                self.dbg.request("pause", {"threadId": self.dbg_thread or 1})
            return
        if self.dbg_state != "stopped":
            return
        self.dbg_clear_pc()
        self.dbg_state = "running"
        self.status.set("Debug: in esecuzione")
        self.dbg.request(cmd, {"threadId": self.dbg_thread or 1})

    def dbg_can_eval(self):
        return bool(self.dbg and self.dbg_state == "stopped" and self.dbg_frame is not None)

    def dbg_eval(self, expr, context, cb):
        self.dbg.request("evaluate", {"expression": expr, "frameId": self.dbg_frame, "context": context},
                         lambda ok, body, msg: cb(str(body.get("result", "")) if ok else None, msg))

    def _con_write(self, text):
        self.dbg_con.insert("end", text)
        self.dbg_con.see("end")

    def _dbg_repl(self, _e=None):
        expr = self.dbg_expr.get().strip()
        if not expr:
            return
        self.dbg_expr.delete(0, "end")
        self._con_write(f"> {expr}\n")
        if not self.dbg_can_eval():
            self._con_write("(il programma deve essere fermo su un breakpoint)\n")
            return
        self.dbg_eval(expr, "repl", lambda val, msg: self._con_write(
            (val if val is not None else f"errore: {msg}") + "\n"))

    def set_adapter(self):
        self.cfg["debug_adapter"] = self.adapter_var.get()
        save_config(self.cfg)
        self.status.set(f"Adattatore di debug: {self.adapter_var.get()}")


TERM_PALETTE = {30: "#2e3436", 31: "#cc0000", 32: "#4e9a06", 33: "#c4a000", 34: "#3465a4", 35: "#75507b",
                36: "#06989a", 37: "#d3d7cf", 90: "#555753", 91: "#ef2929", 92: "#8ae234", 93: "#fce94f",
                94: "#729fcf", 95: "#ad7fa8", 96: "#34e2e2", 97: "#eeeeec"}
TERM_TOK = re.compile(r"[^\x00-\x1f\x7f\x1b]+|\x1b\[([0-9;?:]*)[ -/]*([@-~])|\x1b\].*?(?:\x07|\x1b\\)|"
                      r"\x1b[()][0-9A-Za-z]|\x1b[=>78DEHMc]|[\x00-\x1a\x1c-\x1f\x7f]", re.S)
TERM_KEYS = {"Up": "\x1b[A", "Down": "\x1b[B", "Right": "\x1b[C", "Left": "\x1b[D", "Home": "\x1b[H",
             "End": "\x1b[F", "Delete": "\x1b[3~", "Prior": "\x1b[5~", "Next": "\x1b[6~", "Insert": "\x1b[2~",
             "Return": "\r", "KP_Enter": "\r", "BackSpace": "\x7f", "Tab": "\t", "ISO_Left_Tab": "\x1b[Z",
             "Escape": "\x1b"}
TERM_IGNORE = {"Shift_L", "Shift_R", "Control_L", "Control_R", "Alt_L", "Alt_R", "Meta_L", "Meta_R", "Super_L",
               "Super_R", "Caps_Lock", "Num_Lock", "Scroll_Lock", "ISO_Level3_Shift"}


class TermMixin:
    """Terminale integrato: shell su pty con una piccola emulazione ANSI (non e' un emulatore completo:
    niente programmi a schermo intero come vim o top)."""

    def term_init(self):
        self.term_proc = None
        self.term_master = None
        self._term_rest = ""
        self._term_fg = None

    def _build_term(self, parent):
        f = ttk.Frame(parent)
        self.term = tk.Text(f, wrap="char", font=self.fonts["output"], background="#1e1e1e",
                            foreground="#d4d4d4", insertbackground="#ffffff", insertwidth=2, borderwidth=0,
                            padx=4, undo=False)
        sb = ttk.Scrollbar(f, command=self.term.yview)
        self.term.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.term.pack(fill="both", expand=True)
        for code, col in TERM_PALETTE.items():
            self.term.tag_configure(f"t{code}", foreground=col)
        self.term.mark_set("tcur", "1.0")
        self.term.bind("<Key>", self._term_key)
        self.term.bind("<Button-1>", lambda e: self.term.focus_set())
        self.term.bind("<Button-2>", self._term_middle)
        self.term.bind("<Configure>", lambda e: self._term_resize())
        return f

    # --- processo
    def term_start(self):
        if self.term_proc:
            return
        master, slave = os.openpty()
        shell = os.environ.get("SHELL") or "/bin/bash"
        env = dict(os.environ, TERM="xterm", COLORTERM="")
        try:
            proc = subprocess.Popen([shell, "-i"], stdin=slave, stdout=slave, stderr=slave, env=env,
                                    cwd=self.root_dir or os.getcwd(), start_new_session=True,
                                    preexec_fn=lambda: fcntl.ioctl(0, termios.TIOCSCTTY, 1))
        except OSError as e:
            os.close(master)
            os.close(slave)
            self.term.insert("end", f"[impossibile avviare {shell}: {e}]\n")
            return
        os.close(slave)
        self.term_proc, self.term_master = proc, master
        self._term_rest, self._term_fg = "", None
        self._term_resize()

        def reader():
            dec = codecs.getincrementaldecoder("utf-8")(errors="replace")
            while True:
                try:
                    data = os.read(master, 4096)
                except OSError:
                    break
                if not data:
                    break
                ui(self.term_feed, dec.decode(data))
            ui(self._term_dead, proc, master)

        threading.Thread(target=reader, daemon=True).start()

    def _term_dead(self, proc, master):
        try:
            os.close(master)
        except OSError:
            pass
        if self.term_proc is proc:
            self.term_proc = self.term_master = None
            self.term_feed("\r\n[shell terminata - premi Invio per riavviarla]\r\n")

    def term_restart(self):
        self.term_shutdown()
        self.term.delete("1.0", "end")
        self.term.mark_set("tcur", "1.0")
        self.term_start()

    def term_shutdown(self):
        p, self.term_proc = self.term_proc, None
        if p:
            try:
                os.killpg(os.getpgid(p.pid), signal.SIGHUP)
            except OSError:
                pass

    def term_focus(self):
        self.bottom.select(self.term_frame)
        self.term_start()
        self.term.focus_set()
        return "break"

    def term_send(self, s):
        if self.term_master is None:
            return
        try:
            os.write(self.term_master, s.encode("utf-8", "replace"))
        except OSError:
            pass

    def _term_resize(self):
        if self.term_master is None:
            return
        f = self.fonts["output"]
        cols = max(20, self.term.winfo_width() // max(1, f.measure("0")))
        rows = max(5, self.term.winfo_height() // max(1, f.metrics("linespace")))
        try:
            fcntl.ioctl(self.term_master, termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))
        except OSError:
            pass

    # --- tastiera
    def _term_key(self, e):
        ks = e.keysym
        ctrl, shift, alt = e.state & 0x4, e.state & 0x1, e.state & 0x8
        if ks in TERM_IGNORE or (ks.startswith("F") and ks[1:].isdigit()):
            return None  # i tasti funzione restano ai comandi dell'IDE
        if ctrl and ks in ("plus", "minus", "equal", "0", "KP_Add", "KP_Subtract"):
            return None  # zoom
        if ctrl and shift and ks in ("C", "c"):
            try:
                self.clipboard_clear()
                self.clipboard_append(self.term.get("sel.first", "sel.last"))
            except tk.TclError:
                pass
            return "break"
        if ctrl and shift and ks in ("V", "v"):
            try:
                self.term_send(self.clipboard_get())
            except tk.TclError:
                pass
            return "break"
        if self.term_proc is None:
            if ks in ("Return", "KP_Enter"):
                self.term_restart()
            return "break"
        s = TERM_KEYS.get(ks) or e.char
        if s:
            self.term_send(("\x1b" + s) if alt and len(s) == 1 else s)
        return "break"

    def _term_middle(self, _e):
        try:
            self.term_send(self.selection_get())
        except tk.TclError:
            pass
        return "break"

    # --- emulazione dell'uscita
    def term_feed(self, data):
        s, self._term_rest = self._term_rest + data, ""
        t, i, n = self.term, 0, len(s)
        while i < n:
            m = TERM_TOK.match(s, i)
            if not m:
                nxt = s[i + 1:i + 2]
                if s[i] == "\x1b" and (not nxt or nxt in "[]"):  # sequenza spezzata: aspetta il resto
                    self._term_rest = s[i:]
                    break
                i += 1
                continue
            tok, i = m.group(0), m.end()
            if m.group(2):
                self._term_csi(m.group(1), m.group(2))
            elif tok[0] == "\x1b":
                continue
            elif tok[0] == "\r":
                t.mark_set("tcur", "tcur linestart")
            elif tok[0] == "\n":
                t.insert("end-1c", "\n")
                t.mark_set("tcur", "end-1c")
            elif tok[0] == "\b":
                if t.index("tcur").split(".")[1] != "0":
                    t.mark_set("tcur", "tcur-1c")
            elif tok[0] == "\t":
                col = int(t.index("tcur").split(".")[1])
                self._term_write(" " * (8 - col % 8))
            elif tok[0] >= " " and tok[0] != "\x7f":
                self._term_write(tok)
        if int(t.index("end-1c").split(".")[0]) > 4000:
            t.delete("1.0", "1000.0")
        t.mark_set("insert", "tcur")
        t.see("tcur")

    def _term_write(self, txt):
        t = self.term
        cur = t.index("tcur")
        rest = int(t.index("tcur lineend").split(".")[1]) - int(cur.split(".")[1])
        if rest:
            t.delete("tcur", f"tcur+{min(rest, len(txt))}c")
        t.insert("tcur", txt, (f"t{self._term_fg}",) if self._term_fg else ())
        t.mark_set("tcur", f"{cur}+{len(txt)}c")

    def _term_col(self, col):
        t = self.term
        ls = t.index("tcur linestart")
        end = int(t.index("tcur lineend").split(".")[1])
        if col > end:
            t.insert("tcur lineend", " " * (col - end))
        t.mark_set("tcur", f"{ls}+{max(0, col)}c")

    def _term_csi(self, params, final):
        t = self.term
        p = [int(x) if x.isdigit() else 0 for x in params.lstrip("?").split(";")] if params else []
        n = p[0] if p and p[0] else 1
        col = int(t.index("tcur").split(".")[1])
        if final == "m":
            k = 0
            while k < max(1, len(p)):
                v = p[k] if p else 0
                if v == 0 or v == 39:
                    self._term_fg = None
                elif v in TERM_PALETTE:
                    self._term_fg = v
                elif v in (38, 48):  # colori a 256 / true color: si saltano i parametri
                    k += 2 if k + 1 < len(p) and p[k + 1] == 5 else 4
                k += 1
        elif final == "K":
            mode = p[0] if p else 0
            if mode == 0:
                t.delete("tcur", "tcur lineend")
            elif mode == 1:
                ls = t.index("tcur linestart")
                t.delete(ls, "tcur")
                t.insert(ls, " " * col)
                t.mark_set("tcur", f"{ls}+{col}c")
            else:
                ls = t.index("tcur linestart")
                t.delete(ls, "tcur lineend")
                t.mark_set("tcur", ls)
        elif final == "J":
            mode = p[0] if p else 0
            if mode == 0:
                t.delete("tcur", "end-1c")
            else:
                t.delete("1.0", "end-1c")
                t.mark_set("tcur", "1.0")
        elif final == "C":
            self._term_col(col + n)
        elif final == "D":
            self._term_col(max(0, col - n))
        elif final == "G":
            self._term_col(max(0, n - 1))
        elif final == "P":
            avail = int(t.index("tcur lineend").split(".")[1]) - col
            if avail > 0:
                t.delete("tcur", f"tcur+{min(n, avail)}c")
        elif final == "@":
            pos = t.index("tcur")
            t.insert("tcur", " " * n)
            t.mark_set("tcur", pos)
        elif final == "X":
            avail = int(t.index("tcur lineend").split(".")[1]) - col
            k = min(n, max(avail, 0))
            if k:
                pos = t.index("tcur")
                t.delete("tcur", f"tcur+{k}c")
                t.insert("tcur", " " * k)
                t.mark_set("tcur", pos)
        elif final in "Hf" and (not p or p[:2] in ([1], [1, 1], [0], [0, 0], [1, 0])):
            t.mark_set("tcur", "1.0")


GIT_COLORS = {"M": "#e2c08d", "A": "#73c991", "U": "#73c991", "D": "#c74e39", "R": "#73c991", "!": "#f14c4c"}
GIT_RANK = {"!": 5, "D": 4, "M": 3, "A": 2, "R": 2, "U": 1}


class GitMixin:
    """Stato dei file nell'albero, diff, stage e commit (usa il comando git)."""

    def git_init(self):
        self.git_root = None
        self.git_files = []   # [(X, Y, percorso nell'albero, percorso relativo al repository)]
        self.git_codes = {}   # percorso -> lettera di stato
        self.git_dirs = {}    # cartella -> lettera piu' grave tra i file contenuti
        self._git_job = None
        self._git_busy = False
        self._git_again = False

    def _build_git(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        self.git_branch = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.git_branch).pack(side="left", padx=6)
        for label, cmd in (("Aggiorna", self.git_refresh), ("Stage", self.git_stage), ("Unstage", self.git_unstage)):
            ttk.Button(top, text=label, command=cmd).pack(side="left", padx=2, pady=2)
        pw = tk.PanedWindow(f, orient="horizontal", sashwidth=4)
        bot = ttk.Frame(f)
        bot.pack(side="bottom", fill="x")
        pw.pack(fill="both", expand=True)
        self.git_list = tk.Listbox(pw, font=self.fonts["problems"], activestyle="none", selectmode="extended",
                                   exportselection=False)
        self.git_list.bind("<<ListboxSelect>>", lambda e: self.git_show_diff())
        self.git_list.bind("<Double-1>", self._git_open)
        pw.add(self.git_list, width=380)
        df = ttk.Frame(pw)
        self.git_diff = tk.Text(df, wrap="none", state="disabled", font=self.fonts["output"],
                                background="#1e1e1e", foreground="#d4d4d4", borderwidth=0)
        sby = ttk.Scrollbar(df, command=self.git_diff.yview)
        self.git_diff.configure(yscrollcommand=sby.set)
        sby.pack(side="right", fill="y")
        self.git_diff.pack(fill="both", expand=True)
        for tag, col in (("add", "#73c991"), ("del", "#f48771"), ("hunk", "#4fc1ff"), ("meta", "#858585")):
            self.git_diff.tag_configure(tag, foreground=col)
        pw.add(df)
        self.git_msg = tk.StringVar()
        ent = ttk.Entry(bot, textvariable=self.git_msg)
        ent.pack(side="left", fill="x", expand=True, padx=4, pady=3)
        ent.bind("<Return>", lambda e: self.git_commit())
        ttk.Button(bot, text="Commit", command=self.git_commit).pack(side="left", padx=4)
        self.git_msg_entry = ent
        return f

    def git_run(self, args, cb=None, cwd=None):
        cwd = cwd or self.git_root or self.root_dir
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
        if args[:1] == ["status"]:
            env["GIT_OPTIONAL_LOCKS"] = "0"  # lo stato non deve mai bloccare altri git in corso

        def work():
            try:
                p = subprocess.run(["git", *args], cwd=cwd, env=env, capture_output=True, text=True,
                                   errors="replace", timeout=120, stdin=subprocess.DEVNULL)
                res = (p.returncode, p.stdout, p.stderr)
            except (OSError, subprocess.SubprocessError) as e:
                res = (127, "", str(e))
            if cb:
                ui(cb, *res)

        threading.Thread(target=work, daemon=True).start()

    def git_soon(self, ms=600):
        if self._git_job:
            self.after_cancel(self._git_job)
        self._git_job = self.after(ms, self.git_refresh)

    def git_refresh(self):
        self._git_job = None
        if not self.root_dir:
            return
        if self._git_busy:
            self._git_again = True
            return
        self._git_busy = True
        root = self.root_dir

        def got_root(rc, out, _err):
            if rc != 0:
                self._git_apply(None, "", [])
                return
            top = os.path.realpath(out.strip())
            self.git_run(["status", "--porcelain=v1", "-z", "--branch"],
                         lambda rc2, o2, _e2: self._git_status(top, rc2, o2), cwd=root)

        self.git_run(["rev-parse", "--show-toplevel"], got_root, cwd=root)

    def _git_status(self, top, rc, out):
        branch, files, recs, i = "", [], out.split("\0"), 0
        real_root = os.path.realpath(self.root_dir)
        while i < len(recs):
            r = recs[i]
            i += 1
            if not r:
                continue
            if r.startswith("## "):
                branch = r[3:]
                continue
            x, y, rel = r[0], r[1], r[3:]
            if x in "RC":
                i += 1  # il record successivo e' il nome originale
            full = os.path.normpath(os.path.join(top, rel))
            if full == real_root or full.startswith(real_root + os.sep):
                full = os.path.normpath(os.path.join(self.root_dir, os.path.relpath(full, real_root)))
            files.append((x, y, full, rel))
        self._git_apply(top, branch, files)

    def _git_apply(self, top, branch, files):
        self.git_root, self.git_files = top, files
        codes = {}
        for x, y, p, _rel in files:
            if "U" in (x, y) or (x == y and x in "AD"):
                c = "!"
            elif x == "?":
                c = "U"
            elif "D" in (x, y):
                c = "D"
            elif x == "A":
                c = "A"
            elif x in "RC":
                c = "R"
            else:
                c = "M"
            codes[p] = c
        dirs = {}
        for p, c in codes.items():
            d = os.path.dirname(p)
            while d.startswith(self.root_dir):
                if GIT_RANK[c] > GIT_RANK.get(dirs.get(d), 0):
                    dirs[d] = c
                if d == self.root_dir:
                    break
                d = os.path.dirname(d)
        self.git_codes, self.git_dirs = codes, dirs
        self.git_list.delete(0, "end")
        for x, y, _p, rel in files:
            self.git_list.insert("end", f"{x}{y}  {rel}")
        self.git_branch.set(("⎇ " + branch.split("...")[0]) if top else "Non e' un repository Git")
        self.git_decorate()
        self._git_busy = False
        if self._git_again:
            self._git_again = False
            self.git_refresh()

    def git_decorate(self):
        t = self.tree

        def walk(iid, inherit):
            for k in t.get_children(iid):
                vals = t.item(k, "values")
                if not vals:
                    continue
                p = str(vals[0])
                code = self.git_codes.get(p) or inherit
                dcode = self.git_dirs.get(p)
                mark, col = (code, code) if code else (("●", dcode) if dcode else ("", None))
                base = os.path.basename(p) or p
                t.item(k, text=base + (f"   {mark}" if mark else ""), tags=(f"g_{col}",) if col else ())
                walk(k, "U" if code == "U" else None)

        walk("", None)

    def _git_open(self, _e):
        sel = self.git_list.curselection()
        if sel:
            p = self.git_files[sel[0]][2]
            if os.path.isfile(p):
                self.open_file(p)

    def git_show_diff(self):
        sel = self.git_list.curselection()
        if len(sel) != 1:
            return
        x, y, _p, rel = self.git_files[sel[0]]
        if x == "?" and y == "?":
            args = ["diff", "--no-index", "--", "/dev/null", rel]
        else:
            args = ["diff", "HEAD", "--", rel]

        def done(rc, out, err):
            if rc not in (0, 1) and args[1] == "diff" and "HEAD" in args:  # repository senza commit
                return self.git_run(["diff", "--cached", "--", rel], done)
            d = self.git_diff
            d.configure(state="normal")
            d.delete("1.0", "end")
            for ln in (out or err or "(nessuna differenza)").splitlines():
                tag = "hunk" if ln.startswith("@@") else "meta" if ln.startswith(
                    ("diff ", "index ", "+++", "---", "new file", "deleted file")) else \
                    "add" if ln.startswith("+") else "del" if ln.startswith("-") else None
                d.insert("end", ln + "\n", tag or ())
            d.configure(state="disabled")

        self.git_run(args, done)

    def _git_selected(self):
        return [self.git_files[i][3] for i in self.git_list.curselection()]

    def git_stage(self):
        rels = self._git_selected()
        self.git_run(["add", "--", *rels] if rels else ["add", "-A"], lambda *a: self.git_refresh())

    def git_unstage(self):
        rels = self._git_selected() or ["."]

        def fallback(rc, _o, _e):
            if rc != 0:  # repository senza commit: restore --staged non funziona
                self.git_run(["rm", "--cached", "-r", "-q", "--", *rels], lambda *a: self.git_refresh())
            else:
                self.git_refresh()

        self.git_run(["restore", "--staged", "--", *rels], fallback)

    def git_commit(self):
        msg = self.git_msg.get().strip()
        if not self.git_root:
            self.status.set("Questa cartella non e' un repository Git")
            return
        if not msg:
            self.status.set("Scrivi il messaggio di commit")
            self.bottom.select(self.git_frame)
            self.git_msg_entry.focus_set()
            return
        self.save_all()

        def done(rc, out, err):
            text = (out + err).strip()
            if rc == 0:
                self.git_msg.set("")
                self.status.set("Commit eseguito: " + (text.splitlines()[0] if text else ""))
            else:
                messagebox.showerror("Git", text or "commit non riuscito", parent=self)
            self.git_refresh()

        if any(x not in " ?" for x, _y, _p, _r in self.git_files):
            self.git_run(["commit", "-m", msg], done)
        elif not self.git_files:
            self.status.set("Niente da committare")
        elif messagebox.askyesno("CppIDE", "Nessun file in stage. Aggiungere tutte le modifiche "
                                           "(anche i file nuovi) al commit?", parent=self):
            self.git_run(["add", "-A"], lambda *a: self.git_run(["commit", "-m", msg], done))

    def git_show_current(self):
        ed = self.current_editor()
        self.bottom.select(self.git_frame)
        if ed:
            for i, (_x, _y, p, _r) in enumerate(self.git_files):
                if p == ed.path:
                    self.git_list.selection_clear(0, "end")
                    self.git_list.selection_set(i)
                    self.git_show_diff()
                    return
        self.status.set("Il file corrente non ha modifiche")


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


TEST_RX = re.compile(r"^\s*\d+/\d+\s+Test\s+#\d+:\s+(.+?)\s+\.{2,}\s*\**\s*(.+?)\s+([\d.]+)\s+sec\s*$")
TEST_LIST_RX = re.compile(r"^\s*Test\s+#\d+:\s+(.+?)\s*$")


class TestMixin:
    """Pannello Test: ctest (quindi anche GoogleTest con gtest_discover_tests), esito per ogni test."""

    def test_init(self):
        self.test_out = {}   # nome -> righe di output
        self.test_log = []   # tutto l'output di ctest
        self._test_cur = None

    def _build_test(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        for label, cmd in (("▶ Esegui tutti", lambda: self.test_run()),
                           ("▶ Esegui selezionati", lambda: self.test_run(True)),
                           ("Aggiorna elenco", self.test_list)):
            ttk.Button(top, text=label, command=cmd).pack(side="left", padx=2, pady=2)
        self.test_sum = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.test_sum).pack(side="left", padx=10)
        pw = tk.PanedWindow(f, orient="horizontal", sashwidth=4)
        pw.pack(fill="both", expand=True)
        tf = ttk.Frame(pw)
        self.test_tree = ttk.Treeview(tf, columns=("res", "time"), selectmode="extended")
        for col, txt, w in (("#0", "Test", 300), ("res", "Esito", 120), ("time", "Tempo", 70)):
            self.test_tree.heading(col, text=txt)
            self.test_tree.column(col, width=w, stretch=(col == "#0"))
        tsb = ttk.Scrollbar(tf, command=self.test_tree.yview)
        self.test_tree.configure(yscrollcommand=tsb.set)
        tsb.pack(side="right", fill="y")
        self.test_tree.pack(fill="both", expand=True)
        for tag, col in (("ok", "#73c991"), ("fail", "#f14c4c"), ("run", "#e2c08d"), ("idle", "#858585")):
            self.test_tree.tag_configure(tag, foreground=col)
        self.test_tree.bind("<<TreeviewSelect>>", lambda e: self._test_show())
        pw.add(tf, width=560)
        df = ttk.Frame(pw)
        self.test_det = tk.Text(df, wrap="none", state="disabled", font=self.fonts["output"],
                                background="#1e1e1e", foreground="#d4d4d4", borderwidth=0)
        dsb = ttk.Scrollbar(df, command=self.test_det.yview)
        self.test_det.configure(yscrollcommand=dsb.set)
        dsb.pack(side="right", fill="y")
        self.test_det.pack(fill="both", expand=True)
        pw.add(df)
        return f

    def _test_set(self, name, res=None, secs=None, tag="idle"):
        t = self.test_tree
        if not t.exists(name):
            t.insert("", "end", iid=name, text=name)
        t.item(name, values=(res or "", f"{secs} s" if secs else ""), tags=(tag,))

    def test_list(self):
        """Legge l'elenco dei test con 'ctest -N' (non li esegue)."""
        if not self.root_dir:
            return
        bd = os.path.join(self.root_dir, self.build_dir())
        self.test_tree.delete(*self.test_tree.get_children())
        if not os.path.isfile(os.path.join(bd, "CTestTestfile.cmake")):
            self.test_sum.set("Nessun test: configura (F6) un progetto con enable_testing() e add_test()")
            return

        def work():
            try:
                out = subprocess.run(["ctest", "-N"], cwd=bd, capture_output=True, text=True, errors="replace",
                                     stdin=subprocess.DEVNULL, timeout=60).stdout
            except (OSError, subprocess.SubprocessError):
                out = ""
            ui(self._test_listed, [m.group(1) for m in map(TEST_LIST_RX.match, out.splitlines()) if m])

        threading.Thread(target=work, daemon=True).start()

    def _test_listed(self, names):
        self.test_tree.delete(*self.test_tree.get_children())
        for n in names:
            self._test_set(n, "—")
        self.test_sum.set(f"{len(names)} test" if names else
                          "Nessun test trovato (add_test o gtest_discover_tests nel CMakeLists.txt)")

    def test_run(self, selected=False):
        """Compila tutto, poi esegue ctest (tutti i test o solo quelli selezionati)."""
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        names = list(self.test_tree.selection()) if selected else []
        if selected and not names:
            self.status.set("Seleziona uno o piu' test")
            return
        rx = "|".join("^" + re.escape(n) + "$" for n in names) if names else None
        self.save_all()
        self.run_cmds([["cmake", "--build", self.build_dir(), "-j", str(os.cpu_count() or 2)]],
                      then=lambda: self._test_exec(rx, names))

    def _test_exec(self, rx, names):
        if self.job is not None:
            return
        bd = os.path.join(self.root_dir, self.build_dir())
        cmd = ["ctest", "--output-on-failure", "-j", str(os.cpu_count() or 2)] + (["-R", rx] if rx else [])
        self.bottom.select(self.test_frame)
        self.test_out, self.test_log, self._test_cur = {}, [], None
        for n in (names or self.test_tree.get_children()):
            self._test_set(n, "in coda…", tag="run")
        self.test_sum.set("Esecuzione dei test…")
        self._test_show()
        self.job, self.job_stopped = True, False

        def work():
            try:
                p = subprocess.Popen(cmd, cwd=bd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True)
            except OSError as e:
                ui(self._test_line, f"impossibile avviare ctest: {e}")
                ui(self._test_end)
                return
            self.job = p
            for line in p.stdout:
                ui(self._test_line, line.rstrip("\n"))
            p.wait()
            ui(self._test_end)

        threading.Thread(target=work, daemon=True).start()

    def _test_line(self, line):
        self.test_log.append(line)
        m = TEST_RX.match(line)
        if m:
            name, res, secs = m.group(1), m.group(2).strip(), m.group(3)
            ok = res.startswith("Passed")
            self._test_set(name, ("✔ " if ok else "✘ ") + res, secs, "ok" if ok else "fail")
            self._test_cur = name
        elif re.match(r"^\d+% tests passed", line):
            self._test_cur = None
        elif self._test_cur and not re.match(r"^\s*Start\s+\d+:", line):
            self.test_out.setdefault(self._test_cur, []).append(line)
        if not self.test_tree.selection():
            self._test_text(self.test_log[-1:], append=True)

    def _test_end(self):
        self.job = None
        rows = self.test_tree.get_children()
        tags = [self.test_tree.item(r, "tags") for r in rows]
        ok, bad = sum("ok" in t for t in tags), sum("fail" in t for t in tags)
        for r, t in zip(rows, tags):
            if "run" in t:  # in coda ma mai eseguiti (es. interrotti)
                self._test_set(r, "non eseguito", tag="idle")
        self.test_sum.set(f"{ok} superati" + (f", {bad} falliti" if bad else "") + f" su {len(rows)}"
                          if rows else "Nessun test eseguito")
        if bad:
            self.status.set(f"Test: {bad} falliti")
        else:
            self.status.set("Test: " + self.test_sum.get())

    def _test_text(self, lines, append=False):
        d = self.test_det
        d.configure(state="normal")
        if not append:
            d.delete("1.0", "end")
        d.insert("end", "\n".join(lines) + ("\n" if lines else ""))
        d.configure(state="disabled")
        d.see("end")

    def _test_show(self):
        sel = self.test_tree.selection()
        if not sel:
            self._test_text(self.test_log)
            return
        out = []
        for n in sel:
            out.append(f"== {n} ==")
            out += self.test_out.get(n) or ["(nessun output: il test e' passato oppure non e' ancora stato eseguito)"]
        self._test_text(out)


class AsmMixin:
    """Scheda Assembly: compila il file aperto con -S in background e mostra l'assembly collegato al sorgente.
    Opzionale: se l'opzione e' spenta (default) non parte nessun processo; se e' accesa, compila solo
    quando la scheda e' quella visibile, con priorita' bassa (nice) e scartando le compilazioni superate."""

    def asm_init(self):
        self.asm_var = tk.BooleanVar(value=bool(self.cfg.get("asm_enabled", False)))
        self._asm_proc = None
        self._asm_tok = 0
        self._asm_key = None
        self._asm_blocks = []
        self._asm_path = None
        self._asm_shown = None
        self._asm_map = {}
        self._asm_dir = None

    def _build_asm(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        ttk.Checkbutton(top, text="Attiva (usa CPU)", variable=self.asm_var,
                        command=self.asm_toggle).pack(side="left", padx=6, pady=2)
        self.asm_opts = {}
        for key, label, values, default in (
                ("asm_compiler", "Compilatore", ("auto", "g++", "clang++"), "auto"),
                ("asm_opt", "Ottimizzazione", ASM_OPTS, "-O0"),
                ("asm_syntax", "Sintassi", ("intel", "att"), "intel"),
                ("asm_scope", "Mostra", ("funzione", "file"), "funzione")):
            ttk.Label(top, text=label + ":").pack(side="left", padx=(8, 2))
            var = tk.StringVar(value=self.cfg.get(key, default))
            self.asm_opts[key] = var
            box = ttk.Combobox(top, textvariable=var, values=values, state="readonly", width=9)
            box.pack(side="left")
            box.bind("<<ComboboxSelected>>", lambda e, k=key: self.asm_option(k))
        self.asm_info = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.asm_info).pack(side="left", padx=10)
        self.asm_text = tk.Text(f, wrap="none", state="disabled", font=self.fonts["output"],
                                background="#1e1e1e", foreground="#d4d4d4", borderwidth=0, padx=6, cursor="arrow")
        sby = ttk.Scrollbar(f, command=self.asm_text.yview)
        sbx = ttk.Scrollbar(f, orient="horizontal", command=self.asm_text.xview)
        self.asm_text.configure(yscrollcommand=sby.set, xscrollcommand=sbx.set)
        sbx.pack(side="bottom", fill="x")
        sby.pack(side="right", fill="y")
        self.asm_text.pack(fill="both", expand=True)
        for tag, col in (("fn", "#dcdcaa"), ("mn", "#569cd6"), ("num", "#b5cea8"), ("lbl", "#c586c0"),
                         ("err", "#f48771"), ("dim", "#858585")):
            self.asm_text.tag_configure(tag, foreground=col)
        self.asm_text.tag_configure("hl", background="#3b3b1f")
        self.asm_text.tag_raise("sel")
        self.asm_text.bind("<ButtonRelease-1>", self._asm_click)
        self._asm_message("Assembly spento: spunta \"Attiva\" per vedere la traduzione in tempo reale "
                          "del file aperto (compila in background, quindi usa CPU).")
        return f

    # --- accensione e opzioni
    def asm_toggle(self):
        self.cfg["asm_enabled"] = self.asm_var.get()
        save_config(self.cfg)
        if self.asm_var.get():
            self._asm_message("Compilazione in corso...")
            self.asm_refresh(force=True)
        else:
            self._asm_cancel()
            self._asm_key = None
            self._asm_blocks, self._asm_shown = [], None
            self.asm_info.set("")
            self._asm_message("Assembly spento: spunta \"Attiva\" per vedere la traduzione in tempo reale "
                              "del file aperto (compila in background, quindi usa CPU).")

    def asm_option(self, key):
        self.cfg[key] = self.asm_opts[key].get()
        save_config(self.cfg)
        if key == "asm_scope":  # cambia solo cosa si vede, non serve ricompilare
            self._asm_shown = None
            ed = self.current_editor()
            if ed and self._asm_blocks:
                self._asm_render(ed)
        else:
            self.asm_refresh(force=True)

    def _asm_cancel(self):
        self._asm_tok += 1  # i risultati in arrivo da compilazioni vecchie vengono ignorati
        p, self._asm_proc = self._asm_proc, None
        if p:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass

    def asm_shutdown(self):
        self._asm_cancel()
        if self._asm_dir:
            shutil.rmtree(self._asm_dir, ignore_errors=True)

    def _asm_message(self, text, tag="dim"):
        t = self.asm_text
        t.configure(state="normal")
        t.delete("1.0", "end")
        t.insert("end", text + "\n", tag)
        t.configure(state="disabled")
        self._asm_map = {}

    # --- compilazione
    def asm_refresh(self, ed=None, force=False):
        """Ricompila se serve. Non fa nulla (nemmeno un processo) se spenta o se la scheda non e' visibile."""
        if not self.cfg.get("asm_enabled"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.bottom.select() != str(self.asm_frame):
            return
        if not cur:
            self._asm_cancel()
            self._asm_message("Nessun file aperto.")
            return
        if not cur.path.lower().endswith(ASM_SRC_EXT):
            self._asm_cancel()
            self._asm_blocks, self._asm_path = [], None
            self.asm_info.set("")
            self._asm_message("L'assembly si genera solo per i file sorgente (.cpp, .cc, .c...): "
                              "un header non si compila da solo.")
            return
        src = cur.text.get("1.0", "end-1c")
        opts = tuple(self.cfg.get(k) for k in ("asm_compiler", "asm_opt", "asm_syntax"))
        key = (cur.path, hash(src), opts)
        if key == self._asm_key and not force:
            self.asm_cursor(cur)
            return
        self._asm_key = key
        self._asm_cancel()
        tok = self._asm_tok
        try:
            cmd, cwd = self.asm_command(cur, src)
        except OSError as e:
            self._asm_message(f"Impossibile preparare la compilazione: {e}", "err")
            return
        self.asm_info.set("compilo...")
        path, t0 = cur.path, time.time()

        def work():
            try:
                p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, text=True, errors="replace", start_new_session=True)
            except OSError as e:
                ui(self._asm_done, tok, path, 127, [], str(e), 0)
                return
            if tok != self._asm_tok:  # superata mentre partiva
                p.kill()
                return
            self._asm_proc = p
            try:
                out, err = p.communicate(timeout=40)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.communicate()
                ui(self._asm_done, tok, path, 124, [], "timeout: compilazione troppo lenta", 0)
                return
            blocks = []
            if p.returncode == 0 and tok == self._asm_tok:
                blocks = parse_asm(out)
                demangle_blocks(blocks)
            ui(self._asm_done, tok, path, p.returncode, blocks, err, time.time() - t0)

        threading.Thread(target=work, daemon=True).start()

    def asm_command(self, ed, src):
        if not self._asm_dir:
            self._asm_dir = tempfile.mkdtemp(prefix="cppide-asm-")
        ext = os.path.splitext(ed.path)[1].lower() or ".cpp"
        tmp = os.path.join(self._asm_dir, ASM_MAIN + ext)
        Path(tmp).write_text(src, encoding="utf-8")  # compila il buffer, anche non salvato
        is_c = ext == ".c"
        ent = self.cdb_entries().get(ed.path)
        cwd = ent[0] if ent and os.path.isdir(ent[0]) else (self.root_dir or os.path.dirname(ed.path))
        pref = self.cfg.get("asm_compiler", "auto")
        if pref in ("g++", "clang++"):
            comp = shutil.which({"g++": "gcc", "clang++": "clang"}[pref] if is_c else pref) or pref
        elif ent:
            comp = ent[1][0]
        else:
            k = self.compiler_key()
            comp = shutil.which(k if k != "auto" else "g++") or shutil.which("c++") or "c++"
        flags = []
        if ent:  # flag veri del progetto, senza output, dipendenze, ottimizzazione e debug
            skip = False
            for a in ent[1][1:]:
                if skip:
                    skip = False
                elif a in ("-o", "-MF", "-MT", "-MQ"):
                    skip = True
                elif a in ("-c", "-MD", "-MMD", "-MP", "-pipe") or a.startswith(("-O", "-g", "-Werror")):
                    continue
                elif a.startswith("-") or os.path.normpath(os.path.join(cwd, a)) != ed.path:
                    flags.append(a)
        else:
            flags = [] if is_c else ["-std=c++20"]
            for d in (os.path.dirname(ed.path), os.path.join(self.root_dir or "", "include")):
                if os.path.isdir(d):
                    flags += ["-I", d]
        cmd = [comp] + flags + ["-w", "-S", "-o", "-", "-g", self.cfg.get("asm_opt", "-O0"),
                                "-fno-asynchronous-unwind-tables", "-fno-stack-protector",
                                "-iquote", os.path.dirname(ed.path)]
        if ASM_X86:
            cmd.append("-fcf-protection=none")
            if self.cfg.get("asm_syntax", "intel") == "intel":
                cmd.append("-masm=intel")
        cmd.append(tmp)
        if shutil.which("nice"):
            cmd = ["nice", "-n", "10"] + cmd  # priorita' bassa: l'editor resta fluido
        return cmd, cwd

    def _asm_done(self, tok, path, rc, blocks, err, secs):
        if tok != self._asm_tok:
            return
        self._asm_proc = None
        ed = self.current_editor()
        if rc != 0:
            self._asm_blocks, self._asm_shown = [], None
            self.asm_info.set("errore")
            tmp = os.path.join(self._asm_dir or "?", ASM_MAIN + os.path.splitext(path)[1].lower())
            msg = "\n".join(l.replace(tmp, path) for l in err.splitlines()[:40])
            self._asm_message("Compilazione non riuscita:\n" + (msg or f"codice {rc}"), "err")
            return
        self._asm_blocks, self._asm_path, self._asm_shown = blocks, path, None
        self.asm_info.set(f"{len(blocks)} funzioni - {secs:.1f} s")
        if ed and ed.path == path:
            self._asm_render(ed)

    # --- visualizzazione
    def _asm_render(self, ed):
        blocks = self._asm_blocks
        line = int(ed.text.index("insert").split(".")[0])
        if not blocks:
            self._asm_message("Nessun codice generato per questo file (funzioni non usate, template non "
                              "istanziati o eliminati dall'ottimizzatore).")
            return
        if self.cfg.get("asm_scope", "funzione") == "funzione":
            b = pick_block(blocks, line)
            show, key = ([b] if b else []), (b["name"] if b else None)
        else:
            show, key = blocks, "*"
        if key != self._asm_shown or key is None:
            self._asm_shown = key
            self._asm_draw(show, line)
        self._asm_highlight(line)

    def _asm_draw(self, show, line):
        t = self.asm_text
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._asm_map = {}
        if not show:
            t.insert("end", f"Nessun codice per la riga {line}: scegli \"file\" in Mostra per vedere tutto.\n", "dim")
            t.configure(state="disabled")
            return
        n = 0
        for b in show:
            n += 1
            t.insert("end", b["name"] + ":\n", "fn")
            self._asm_map[n] = b["min"]
            for text, src, kind in b["lines"]:
                n += 1
                if kind == "lbl":
                    t.insert("end", text + "\n", "lbl")
                    continue
                parts = text.split(None, 1)
                t.insert("end", "    ")
                t.insert("end", parts[0], "mn")
                if len(parts) > 1:
                    start = t.index("end-1c")
                    t.insert("end", " " + parts[1])
                    for m in re.finditer(r"\b(?:0x[0-9a-fA-F]+|\d+)\b", " " + parts[1]):
                        t.tag_add("num", f"{start}+{m.start()}c", f"{start}+{m.end()}c")
                t.insert("end", "\n")
                self._asm_map[n] = src
            t.insert("end", "\n")
            n += 1
        t.configure(state="disabled")

    def _asm_highlight(self, line):
        t = self.asm_text
        t.tag_remove("hl", "1.0", "end")
        hit = [n for n, s in self._asm_map.items() if s == line]
        for n in hit:
            t.tag_add("hl", f"{n}.0", f"{n}.end+1c")
        if hit:
            t.see(f"{hit[0]}.0")

    def asm_cursor(self, ed):
        """Il cursore dell'editor si e' mosso: aggiorna la funzione mostrata e le righe evidenziate."""
        if not self.cfg.get("asm_enabled") or ed is not self.current_editor():
            return
        if not self._asm_blocks or self._asm_path != ed.path or self.bottom.select() != str(self.asm_frame):
            return
        self._asm_render(ed)

    def _asm_click(self, _e):
        ed = self.current_editor()
        src = self._asm_map.get(int(self.asm_text.index("current").split(".")[0]))
        if ed and src:
            self.goto(ed.path, src, 0, record=False)


# ----------------------------------------------------------------------------
# Gestione file: nuovo file/classe/cartella, rinomina/elimina, menu contestuali,
# apertura veloce (Ctrl+P), simboli (Ctrl+T), header <-> sorgente (F4), modifiche esterne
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


class QuickPick(tk.Toplevel):
    """Ricerca rapida: campo di testo + elenco (Ctrl+P file, Ctrl+T simboli).
    search(testo, deliver) chiama deliver(elementi, suggerimento) anche in modo asincrono, con
    elementi = [(etichetta, dati)]; on_pick(dati) viene chiamato alla scelta."""
    kind = ""

    def __init__(self, app, title, search, on_pick, delay=60):
        super().__init__(app)
        self.search, self.on_pick, self.delay = search, on_pick, delay
        self.title(title)
        self.transient(app)
        w = max(520, min(900, app.winfo_width() - 200))
        x = app.winfo_rootx() + (app.winfo_width() - w) // 2
        y = app.winfo_rooty() + 70
        self.geometry(f"{w}x430+{x}+{y}")
        self.var = tk.StringVar()
        self.hint = tk.StringVar()
        self.ent = ttk.Entry(self, textvariable=self.var, font=app.fonts["editor"])
        self.ent.pack(fill="x", padx=8, pady=(8, 4))
        ttk.Label(self, textvariable=self.hint).pack(side="bottom", anchor="w", padx=8, pady=(0, 4))
        self.lb = tk.Listbox(self, font=app.fonts["problems"], activestyle="none", exportselection=False,
                             background="#252526", foreground="#d4d4d4", selectbackground="#094771",
                             selectforeground="#ffffff", borderwidth=0, highlightthickness=0)
        self.lb.pack(fill="both", expand=True, padx=8, pady=(0, 4))
        self.items, self._tok, self._job = [], 0, None
        self.var.trace_add("write", lambda *a: self._soon())
        self.ent.bind("<Down>", lambda e: self._move(1))
        self.ent.bind("<Up>", lambda e: self._move(-1))
        self.ent.bind("<Next>", lambda e: self._move(10))
        self.ent.bind("<Prior>", lambda e: self._move(-10))
        self.ent.bind("<Return>", lambda e: self._pick())
        self.bind("<Escape>", lambda e: self.destroy())
        self.lb.bind("<Double-Button-1>", lambda e: self._pick())
        self.ent.focus_set()
        try:
            self.wait_visibility()
            self.grab_set()
        except tk.TclError:
            pass
        self._run()

    def _soon(self):
        if self._job:
            self.after_cancel(self._job)
        self._job = self.after(self.delay, self._run) if self.delay else None
        if not self.delay:
            self._run()

    def _run(self):
        self._job = None
        self._tok += 1
        tok = self._tok
        try:
            q = self.var.get()
        except tk.TclError:
            return
        self.search(q, lambda items, hint="": self._deliver(items, hint, tok))

    def _deliver(self, items, hint, tok):
        try:
            if tok != self._tok or not self.winfo_exists():
                return
            self.items = items
            self.lb.delete(0, "end")
            for label, _data in items:
                self.lb.insert("end", label)
            if items:
                self.lb.selection_set(0)
            self.hint.set(hint or (f"{len(items)} risultati" if items else "nessun risultato"))
        except tk.TclError:
            pass

    def _move(self, d):
        if not self.items:
            return "break"
        cur = self.lb.curselection()
        i = max(0, min(len(self.items) - 1, (cur[0] if cur else 0) + d))
        self.lb.selection_clear(0, "end")
        self.lb.selection_set(i)
        self.lb.see(i)
        return "break"

    def _pick(self):
        sel = self.lb.curselection() or ((0,) if self.items else ())
        if not sel:
            return "break"
        data = self.items[sel[0]][1]
        self.destroy()
        self.on_pick(data)
        return "break"

    def destroy(self):
        if self._job:
            try:
                self.after_cancel(self._job)
            except tk.TclError:
                pass
            self._job = None
        try:
            self.grab_release()
        except tk.TclError:
            pass
        super().destroy()


class FilesMixin:
    """Nuovo file/classe/cartella, salva con nome, rinomina/elimina, menu contestuali, Ctrl+P, Ctrl+T, F4,
    rilevamento delle modifiche esterne."""

    def files_init_ui(self):
        self._files, self._files_rel = [], []
        self._files_root, self._files_time, self._files_busy = None, 0.0, False
        self._qp = None
        self._ext_busy = False
        for seq, fn in (("<Control-p>", self.quick_open), ("<Control-t>", self.quick_symbol),
                        ("<Control-n>", self.new_file), ("<Control-S>", self.save_as),
                        ("<F4>", self.switch_header_source)):
            self.bind_all(seq, self._global_key(fn))
        self.tree.bind("<Button-3>", self._tree_menu)
        self.bind("<FocusIn>", self._ext_focus, add="+")

    def _global_key(self, fn):
        def handler(e):
            if e.widget is self.inp:  # nella chat Ctrl+N/P muovono il cursore come in Emacs
                return None
            fn()
            return "break"
        return handler

    def files_bind_editor(self, ed):
        """Chiamata per ogni editor appena aperto: menu contestuale, tasti, controllo modifiche esterne."""
        ed._mtime = _mtime(ed.path)
        orig = ed.save

        def save_and_track():
            orig()
            ed._mtime = _mtime(ed.path)

        ed.save = save_and_track
        t = ed.text
        t.bind("<Button-3>", lambda e: self.editor_menu(ed, e))
        for seq, fn in (("<Control-p>", self.quick_open), ("<Control-t>", self.quick_symbol),
                        ("<Control-n>", self.new_file)):  # nel Text hanno un significato proprio (Emacs)
            t.bind(seq, lambda e, fn=fn: (fn(), "break")[1])

    # --- utilita'
    def _need_project(self):
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return False
        return True

    def _inside_root(self, path):
        try:
            root = os.path.realpath(self.root_dir)
            return os.path.commonpath([root, os.path.realpath(path)]) == root
        except ValueError:
            return False

    def _default_dir(self):
        try:
            fw = self.focus_get()
        except KeyError:
            fw = None
        if fw is self.tree:
            sel = self.tree.selection()
            v = self.tree.item(sel[0], "values") if sel else None
            if v:
                p = str(v[0])
                return p if os.path.isdir(p) else os.path.dirname(p)
        ed = self.current_editor()
        return os.path.dirname(ed.path) if ed else self.root_dir

    def _after_fs_change(self):
        self._files_time = 0.0
        self.tree_reload()
        self.git_soon()

    # --- albero dei file
    @staticmethod
    def _tree_is_open(tree, iid):
        return str(tree.item(iid, "open")).lower() in ("1", "true")

    def tree_reload(self):
        """Ricostruisce l'albero mantenendo aperte le cartelle che lo erano."""
        if not self.root_dir:
            return
        opened = set()

        def collect(iid):
            for k in self.tree.get_children(iid):
                v = self.tree.item(k, "values")
                if v and self._tree_is_open(self.tree, k):
                    opened.add(str(v[0]))
                    collect(k)

        collect("")
        self.tree.delete(*self.tree.get_children())
        root = self.tree.insert("", "end", text=os.path.basename(self.root_dir) or "/",
                                values=(self.root_dir,), open=True)
        self._fill_tree(root, self.root_dir)

        def reopen(iid):
            for k in self.tree.get_children(iid):
                v = self.tree.item(k, "values")
                p = str(v[0]) if v else ""
                if p in opened and os.path.isdir(p):
                    kids = self.tree.get_children(k)
                    if len(kids) == 1 and self.tree.item(kids[0], "text") == "…":
                        self.tree.delete(kids[0])
                        self._fill_tree(k, p)
                    self.tree.item(k, open=True)
                    reopen(k)

        reopen(root)
        self.git_decorate()

    def _tree_menu(self, e):
        iid = self.tree.identify_row(e.y)
        path = self.root_dir
        if iid:
            self.tree.selection_set(iid)
            self.tree.focus(iid)
            v = self.tree.item(iid, "values")
            if v:
                path = str(v[0])
        if not path:
            return "break"
        isdir = os.path.isdir(path)
        base = path if isdir else os.path.dirname(path)
        m = tk.Menu(self, tearoff=0)
        m.add_command(label="Nuovo file qui...", command=lambda: self.new_file(base))
        m.add_command(label="Nuova classe qui...", command=lambda: self.new_class(base))
        m.add_command(label="Nuova cartella qui...", command=lambda: self.new_folder(base))
        m.add_separator()
        if not isdir:
            m.add_command(label="Apri", command=lambda: self.open_file(path))
        m.add_command(label="Rinomina...", command=lambda: self.rename_path(path))
        m.add_command(label="Elimina...", command=lambda: self.delete_path(path))
        m.add_separator()
        m.add_command(label="Copia percorso", command=lambda: self._copy(path))
        m.add_command(label="Copia percorso relativo",
                      command=lambda: self._copy(os.path.relpath(path, self.root_dir)))
        m.add_command(label="Apri nel terminale", command=lambda: self.open_in_terminal(base))
        m.add_command(label="Mostra nel gestore file", command=lambda: self.reveal(base),
                      state="normal" if shutil.which("xdg-open") else "disabled")
        m.add_separator()
        m.add_command(label="Aggiorna albero", command=self._after_fs_change)
        try:
            m.tk_popup(e.x_root, e.y_root)
        finally:
            m.grab_release()
        return "break"

    def _copy(self, text):
        self.clipboard_clear()
        self.clipboard_append(text)
        self.status.set("Copiato: " + text)

    def open_in_terminal(self, base):
        self.term_focus()
        self.term_send("cd " + shlex.quote(base) + "\n")

    def reveal(self, base):
        try:
            subprocess.Popen(["xdg-open", base], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, start_new_session=True)
        except OSError as e:
            self.status.set(f"Impossibile aprire il gestore file: {e}")

    # --- nuovo file / classe / cartella
    def new_file(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        rel = os.path.relpath(base, self.root_dir)
        name = simpledialog.askstring(
            "Nuovo file", f"Nome del file (anche con sottocartelle, es. util/log.cpp)\nin: {rel}", parent=self)
        if not name or not name.strip():
            return
        path = os.path.normpath(os.path.join(base, name.strip()))
        if not self._inside_root(path):
            messagebox.showerror("CppIDE", "Il file deve stare dentro la cartella del progetto.", parent=self)
            return
        if os.path.isdir(path):
            messagebox.showerror("CppIDE", "Esiste gia' una cartella con questo nome.", parent=self)
            return
        created = not os.path.exists(path)
        if created:
            try:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                create_text_file(path, new_file_template(path))
            except OSError as e:
                messagebox.showerror("CppIDE", f"Impossibile creare il file: {e}", parent=self)
                return
        self._after_fs_change()
        ed = self.open_file(path)
        if ed and created:
            ed.text.mark_set("insert", "end-1c")
            ed.text.see("insert")
        if created and path.lower().endswith(SRC_EXT):
            self._offer_cmake(path)

    def new_folder(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        name = simpledialog.askstring("Nuova cartella", f"Nome della cartella\nin: {os.path.relpath(base, self.root_dir)}",
                                      parent=self)
        if not name or not name.strip():
            return
        path = os.path.normpath(os.path.join(base, name.strip()))
        if not self._inside_root(path):
            messagebox.showerror("CppIDE", "La cartella deve stare dentro il progetto.", parent=self)
            return
        try:
            os.makedirs(path, exist_ok=True)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile creare la cartella: {e}", parent=self)
            return
        self._after_fs_change()

    def new_class(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        name = simpledialog.askstring(
            "Nuova classe", "Nome della classe (anche con namespace, es. geo::Punto)\n"
            f"Crea .h e .cpp in: {os.path.relpath(base, self.root_dir)}", parent=self)
        if not name or not name.strip():
            return
        parts = [p.strip() for p in name.split("::") if p.strip()]
        if not parts or not all(re.fullmatch(r"[A-Za-z_]\w*", p) for p in parts):
            messagebox.showerror("CppIDE", "Nome non valido: usa lettere, cifre e underscore.", parent=self)
            return
        cls, ns = parts[-1], parts[:-1]
        hp, cp = os.path.join(base, cls + ".h"), os.path.join(base, cls + ".cpp")
        clash = [os.path.basename(p) for p in (hp, cp) if os.path.exists(p)]
        if clash:
            messagebox.showerror("CppIDE", "Esistono gia': " + ", ".join(clash), parent=self)
            return
        head, body = class_files_text(cls, ns)
        try:
            create_text_file(hp, head)
            create_text_file(cp, body)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile creare i file: {e}", parent=self)
            return
        self._after_fs_change()
        self.open_file(cp)
        self.open_file(hp)
        self._offer_cmake(cp)

    def _offer_cmake(self, src):
        """Propone di aggiungere il sorgente al CMakeLists.txt piu' vicino che elenca i file a mano."""
        d, root = os.path.dirname(src), self.root_dir
        while True:
            cm = os.path.join(d, "CMakeLists.txt")
            if os.path.isfile(cm):
                try:
                    txt, cm_fmt = read_file(cm)
                except (OSError, ValueError):
                    txt = None
                rel = os.path.relpath(src, d).replace(os.sep, "/")
                res = cmake_add_source(txt, rel) if txt else None
                if res:
                    new_txt, target = res
                    if new_txt == txt:
                        self.status.set(f"{rel} e' gia' nel target '{target}'")
                        return
                    if messagebox.askyesno(
                            "CMake", f"Aggiungere {rel} al target '{target}' in "
                                     f"{os.path.relpath(cm, root)}?", parent=self):
                        ed = self.editors.get(str(Path(cm).resolve()))
                        if ed and ed.dirty:
                            self.status.set("CMakeLists.txt ha modifiche non salvate: aggiungi il file a mano")
                            return
                        try:
                            write_text_file(cm, new_txt, cm_fmt)
                        except OSError as e:
                            self.status.set(f"Impossibile scrivere {cm}: {e}")
                            return
                        if ed:
                            self.reload_editor(ed)
                        self.status.set(f"{rel} aggiunto al target '{target}': premi F6 per riconfigurare")
                    return
            if os.path.realpath(d) == os.path.realpath(root) or os.path.dirname(d) == d:
                break
            d = os.path.dirname(d)
        self.status.set("File creato. Se CMake usa file(GLOB) premi F6 per rileggerli, "
                        "altrimenti aggiungilo al CMakeLists.txt")

    # --- salva con nome / rinomina / elimina
    def _rekey_editor(self, ed, new):
        """L'editor ora corrisponde a un altro percorso (salva con nome, rinomina di file o cartelle)."""
        new = str(Path(new).resolve())
        old_path, old_uri = ed.path, ed.uri
        if self.lsp:
            self.lsp.notify("textDocument/didClose", {"textDocument": {"uri": old_uri}})
        self.diags.pop(old_uri, None)
        self.editors.pop(old_path, None)
        self.cfg.get("breakpoints", {}).pop(old_path, None)
        recovery_drop(old_path)
        ed.path, ed.uri = new, Path(new).as_uri()
        self.editors[new] = ed
        ed.version += 1
        ed.lsp_open()
        ed._mtime = _mtime(new)
        self.refresh_tab(ed)

    def save_as(self):
        ed = self.current_editor()
        if not ed:
            return
        p = filedialog.asksaveasfilename(parent=self, initialdir=os.path.dirname(ed.path),
                                         initialfile=os.path.basename(ed.path))
        if not p:
            return
        p = str(Path(p).resolve())
        if p != ed.path and p in self.editors:
            messagebox.showerror("CppIDE", "Quel file e' gia' aperto in un'altra scheda.", parent=self)
            return
        if p != ed.path:
            self._rekey_editor(ed, p)
        try:
            ed.save()
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile salvare: {e}", parent=self)
            return
        self.refresh_problems()
        self.update_help(ed)
        self._after_fs_change()
        self.status.set("Salvato come " + p)

    def rename_path(self, path):
        if os.path.realpath(path) == os.path.realpath(self.root_dir):
            messagebox.showinfo("CppIDE", "La cartella del progetto non si rinomina da qui.", parent=self)
            return
        old = os.path.basename(path)
        name = simpledialog.askstring("Rinomina", f"Nuovo nome per '{old}':", initialvalue=old, parent=self)
        name = (name or "").strip()
        if not name or name == old:
            return
        if "/" in name or name in (".", ".."):
            messagebox.showerror("CppIDE", "Nome non valido.", parent=self)
            return
        new = os.path.join(os.path.dirname(path), name)
        if os.path.exists(new):
            messagebox.showerror("CppIDE", "Esiste gia' un file o una cartella con questo nome.", parent=self)
            return
        rp = os.path.realpath(path)
        try:
            os.rename(path, new)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Rinomina non riuscita: {e}", parent=self)
            return
        nrp = os.path.realpath(new)
        bp = self.cfg.get("breakpoints", {})
        for k in [k for k in bp if k == rp or k.startswith(rp + os.sep)]:
            bp[nrp + k[len(rp):]] = bp.pop(k)
        for ed in list(self.editors.values()):
            if ed.path == rp or ed.path.startswith(rp + os.sep):
                self._rekey_editor(ed, nrp + ed.path[len(rp):])
        self.refresh_problems()
        self._after_fs_change()

    def delete_path(self, path):
        if os.path.realpath(path) == os.path.realpath(self.root_dir):
            messagebox.showinfo("CppIDE", "La cartella del progetto non si elimina da qui.", parent=self)
            return
        isdir = os.path.isdir(path) and not os.path.islink(path)
        what = "la cartella e tutto il suo contenuto" if isdir else "il file"
        if not messagebox.askyesno(
                "Elimina", f"Eliminare definitivamente {what} '{os.path.basename(path)}'?\n"
                           "L'operazione non si puo' annullare.", icon="warning", parent=self):
            return
        rp = os.path.realpath(path)
        for ed in list(self.editors.values()):
            if ed.path == rp or ed.path.startswith(rp + os.sep):
                ed.dirty = False  # il file sta per sparire: niente domande
                self.close_tab(ed)
        try:
            shutil.rmtree(path) if isdir else os.remove(path)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Eliminazione non riuscita: {e}", parent=self)
        bp = self.cfg.get("breakpoints", {})
        for k in [k for k in bp if k == rp or k.startswith(rp + os.sep)]:
            bp.pop(k, None)
        self._after_fs_change()

    # --- Ctrl+P: apri file veloce
    def files_index(self, force=False):
        root = self.root_dir
        if not root or self._files_busy:
            return
        if not force and self._files_root == root and time.time() - self._files_time < 20:
            return
        self._files_busy = True

        def work():
            ui(self._files_ready, root, sorted(list_project_files(root)))

        threading.Thread(target=work, daemon=True).start()

    def _files_ready(self, root, files):
        self._files_busy = False
        if root != self.root_dir:  # nel frattempo e' cambiato il progetto
            self.files_index(force=True)
            return
        self._files_root, self._files_time, self._files = root, time.time(), files
        self._files_rel = []
        for f in files:
            rel = os.path.relpath(f, root).replace(os.sep, "/")
            self._files_rel.append((rel, rel.lower(), f))
        dlg = self._qp
        try:
            if dlg is not None and dlg.winfo_exists() and dlg.kind == "files":
                dlg._run()
        except tk.TclError:
            pass

    def _close_qp(self):
        try:
            if self._qp is not None and self._qp.winfo_exists():
                self._qp.destroy()
        except tk.TclError:
            pass
        self._qp = None

    def quick_open(self):
        if not self._need_project():
            return
        self._close_qp()
        self.files_index()

        def search(q, deliver):
            if self._files_root != self.root_dir:
                deliver([], "Indicizzazione in corso...")
                return
            m = re.match(r"^(.*?)(?::(\d+))?$", q.strip())
            text, line = m.group(1).lower(), int(m.group(2) or 0)
            if not text:
                opened = [self.editors[p] for p in self.editors]
                rows = [(os.path.relpath(e.path, self.root_dir).replace(os.sep, "/"), e.path) for e in opened]
                seen = {r[1] for r in rows}
                rows += [(rel, ab) for rel, _low, ab in self._files_rel if ab not in seen][:300]
            else:
                scored = []
                for rel, low, ab in self._files_rel:
                    s = fuzzy_score(text, low)
                    if s is not None:
                        scored.append((s, rel, ab))
                scored.sort(key=lambda x: (-x[0], len(x[1]), x[1]))
                rows = [(rel, ab) for _s, rel, ab in scored[:300]]
            items = []
            for rel, ab in rows:
                d = os.path.dirname(rel)
                items.append((os.path.basename(rel) + (f"      {d}" if d else ""), (ab, line)))
            deliver(items, f"{len(items)} file" + ("   (nome:riga per saltare a una riga)" if items else ""))

        def pick(data):
            path, line = data
            if line:
                self.goto(path, line, 0)
            else:
                self.open_file(path)

        self._qp = QuickPick(self, "Apri file", search, pick)
        self._qp.kind = "files"

    # --- Ctrl+T: simboli del progetto (indice di clangd)
    def quick_symbol(self):
        if not self.lsp:
            self.status.set("clangd non attivo: la ricerca dei simboli ne ha bisogno")
            return
        self._close_qp()

        def search(q, deliver):
            if len(q.strip()) < 2:
                deliver([], "Scrivi almeno 2 caratteri (usa l'indice di clangd, che si completa in background)")
                return
            if not self.lsp:
                deliver([], "clangd non attivo")
                return
            self.lsp.request("workspace/symbol", {"query": q.strip()},
                             lambda res: deliver(self._sym_items(res or [])))

        self._qp = QuickPick(self, "Cerca simbolo", search, lambda d: self.goto(*d), delay=200)
        self._qp.kind = "symbols"

    def _sym_items(self, res):
        out = []
        for s in res[:200]:
            loc = s.get("location") or {}
            uri, rng = loc.get("uri"), loc.get("range")
            if not uri or not rng:
                continue
            path = uri_to_path(uri)
            line, col = rng["start"]["line"] + 1, rng["start"]["character"]
            rel = os.path.relpath(path, self.root_dir) if self.root_dir else path
            cont = s.get("containerName")
            label = SYM_GLYPH.get(s.get("kind"), "· ") + s.get("name", "?")
            label += (f"    {cont}" if cont else "") + f"    —  {rel}:{line}"
            out.append((label, (path, line, col)))
        return out

    # --- F4: header <-> sorgente
    def switch_header_source(self):
        ed = self.current_editor()
        if not ed:
            return

        def fallback():
            files = self._files if (self._files and self._files_root == self.root_dir) else None
            if files is None:
                try:
                    d = os.path.dirname(ed.path)
                    files = list_project_files(self.root_dir) if self.root_dir else \
                        [os.path.join(d, n) for n in os.listdir(d)]
                except OSError:
                    files = []
            alt = find_counterpart(ed.path, files)
            if alt:
                self.goto(alt, 1, 0)
            else:
                self.status.set("Nessun header/sorgente corrispondente trovato")

        if self.lsp:  # estensione di clangd: usa il compile_commands.json, quindi e' la risposta piu' precisa
            self.lsp.request("textDocument/switchSourceHeader", {"uri": ed.uri},
                             lambda r: self.goto(uri_to_path(r), 1, 0) if r else fallback())
        else:
            fallback()

    # --- menu contestuale dell'editor
    def editor_menu(self, ed, e):
        t = ed.text
        idx = t.index(f"@{e.x},{e.y}")
        try:
            inside = t.compare(t.index("sel.first"), "<=", idx) and t.compare(idx, "<", t.index("sel.last"))
        except tk.TclError:
            inside = False
        if not inside:
            t.tag_remove("sel", "1.0", "end")
            t.mark_set("insert", idx)
        t.focus_set()
        has_sel = bool(t.tag_ranges("sel"))
        lsp = "normal" if self.lsp else "disabled"
        m = tk.Menu(self, tearoff=0)
        m.add_command(label="Vai alla definizione   F12", command=ed.goto_def, state=lsp)
        m.add_command(label="Vai alla dichiarazione", state=lsp,
                      command=lambda: ed.goto_def(method="textDocument/declaration"))
        m.add_command(label="Trova riferimenti   Shift+F12", command=ed.find_refs, state=lsp)
        m.add_command(label="Rinomina simbolo...   F2", command=ed.rename, state=lsp)
        m.add_command(label="Passa a header/sorgente   F4", command=self.switch_header_source)
        m.add_separator()
        m.add_command(label="Taglia", command=lambda: t.event_generate("<<Cut>>"),
                      state="normal" if has_sel else "disabled")
        m.add_command(label="Copia", command=lambda: t.event_generate("<<Copy>>"),
                      state="normal" if has_sel else "disabled")
        m.add_command(label="Incolla", command=lambda: t.event_generate("<<Paste>>"))
        m.add_command(label="Seleziona tutto", command=lambda: t.tag_add("sel", "1.0", "end-1c"))
        m.add_separator()
        m.add_command(label="Formatta   Ctrl+Shift+I", command=ed.format, state=lsp)
        m.add_command(label="Correzioni rapide   Ctrl+.", command=ed.quick_fix, state=lsp)
        m.add_command(label="Commenta/decommenta   Ctrl+/", command=ed.toggle_comment)
        m.add_separator()
        ai = tk.Menu(m, tearoff=0)
        for label, prompt in AI_PROMPTS:
            ai.add_command(label=label, command=lambda p=prompt: self.ai_ask(p))
        m.add_cascade(label="Chiedi all'AI", menu=ai)
        try:
            m.tk_popup(e.x_root, e.y_root)
        finally:
            m.grab_release()
        return "break"

    def ai_ask(self, prompt):
        ed = self.current_editor()
        if ed and not ed.text.tag_ranges("sel"):
            prompt += f" (mi riferisco al codice alla riga {ed.text.index('insert').split('.')[0]})"
        self.use_ctx.set(True)
        self.inp.delete("1.0", "end")
        self.inp.insert("1.0", prompt)
        self.ai_send()

    # --- modifiche fatte fuori dall'IDE
    def _ext_focus(self, e):
        if e.widget is self:
            self.after(200, self.check_external)

    def check_external(self):
        if self._ext_busy:
            return
        self._ext_busy = True
        try:
            for ed in list(self.editors.values()):
                cur, old = _mtime(ed.path), getattr(ed, "_mtime", None)
                if cur == old:
                    continue
                name = os.path.basename(ed.path)
                if cur is None:  # eliminato o spostato
                    ed._mtime = None
                    self.status.set(f"{name} non esiste piu' sul disco: il testo resta nell'editor "
                                    "(salva per ricrearlo)")
                    ed.dirty = True
                    self.refresh_tab(ed)
                    continue
                if ed.dirty:
                    ed._mtime = cur  # si chiede una volta sola
                    if messagebox.askyesno(
                            "CppIDE", f"{name} e' stato modificato fuori dall'IDE, ma hai modifiche non salvate.\n\n"
                                      "Ricaricarlo dal disco? (le tue modifiche andranno perse)", parent=self):
                        self.reload_editor(ed)
                else:
                    self.reload_editor(ed)
                    self.status.set(f"{name} ricaricato: era cambiato sul disco")
        finally:
            self._ext_busy = False

    def reload_editor(self, ed):
        """Rilegge il file dal disco mantenendo cursore, scorrimento e breakpoint."""
        try:
            ed.ec = editorconfig(ed.path)
            data, ed.fmt = read_file(ed.path, ed.ec)
        except (OSError, ValueError) as e:
            self.status.set(f"Impossibile rileggere {os.path.basename(ed.path)}: {e}")
            return
        recovery_drop(ed.path)
        t = ed.text
        if ed._job:
            ed.after_cancel(ed._job)
            ed._job = None
        pos, y = t.index("insert"), t.yview()[0]
        bps = ed.bp_lines()
        for mk in [mk for mk in t.mark_names() if mk.startswith("bp_")]:
            t.mark_unset(mk)
        t.delete("1.0", "end")
        t.insert("1.0", data)
        t.edit_reset()
        t.edit_modified(False)
        ed.dirty = False
        self.refresh_tab(ed)
        for ln in bps:
            ed.add_bp(ln)
        try:
            t.mark_set("insert", pos)
        except tk.TclError:
            pass
        ed.highlight()
        ed.update_lines()
        ed.sync()
        t.yview_moveto(y)
        ed.lines.yview_moveto(y)
        ed._mtime = _mtime(ed.path)
        self.update_help(ed)
        self.update_outline(ed)
        self.update_fmt()


class DiagramMixin:
    """Scheda Diagram: diagramma visivo de una function C++ (firma, parametri,
    stack/heap, flow). Usa un tk.Text canvas with tags (like AsmMixin) and a
    debounce via after() to not interfere with the LSP client."""

    def diagram_init(self):
        self.diagram_var = tk.BooleanVar(value=bool(self.cfg.get("diagram_enabled", True)))
        self.diagram_mode_var = tk.StringVar(value=self.cfg.get("diagram_mode", "auto"))
        self._diagram_job = None
        self._diagram_tok = 0
        self._diagram_key = None
        self._diagram_busy = False
        self._diagram_map = {}
        self._diagram_sig = None
        self._diagram_func_name = None
        self.diagram_canvas = None
        self.diagram_info = tk.StringVar(value="")
        self.diagram_opts = {}

    def _build_diagram(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        ttk.Checkbutton(top, text="Diagramma visivo delle functions", variable=self.diagram_var,
                        command=self.diagram_toggle).pack(side="left", padx=6, pady=2)
        for key, label, values, default in (
                ("diagram_mode", "Modalita'", ("auto", "manual"), "auto"),):
            ttk.Label(top, text=label + ":").pack(side="left", padx=(8, 2))
            var = tk.StringVar(value=self.cfg.get(key, default))
            self.diagram_opts[key] = var
            box = ttk.Combobox(top, textvariable=var, values=values, state="readonly", width=9)
            box.pack(side="left")
            box.bind("<<ComboboxSelected>>", lambda e, k=key: self.diagram_option(k))
        ttk.Label(top, textvariable=self.diagram_info).pack(side="left", padx=10)
        self.diagram_canvas = tk.Text(f, wrap="none", state="disabled", font=self.fonts["diagram"],
                                      background="#1e1e1e", foreground="#d4d4d4", borderwidth=0,
                                      padx=6, cursor="arrow")
        sby = ttk.Scrollbar(f, command=self.diagram_canvas.yview)
        sbx = ttk.Scrollbar(f, orient="horizontal", command=self.diagram_canvas.xview)
        self.diagram_canvas.configure(yscrollcommand=sby.set, xscrollcommand=sbx.set)
        sbx.pack(side="bottom", fill="x")
        sby.pack(side="right", fill="y")
        self.diagram_canvas.pack(fill="both", expand=True)
        for tag, col in (("sig", "#dcdcaa"), ("param", "#9cdcfe"), ("ptype", "#858585"),
                         ("ret", "#73c991"), ("stack", "#c586c0"), ("heap", "#4fc1ff"),
                         ("flow", "#6a9955"), ("err", "#f48771"), ("dim", "#858585")):
            self.diagram_canvas.tag_configure(tag, foreground=col)
        self.diagram_canvas.tag_configure("hl", background="#3b3b1f")
        self.diagram_canvas.tag_raise("sel")
        self.diagram_canvas.bind("<ButtonRelease-1>", self._diagram_click)
        self._diagram_message("Diagramma spento: spunta 'Diagramma visivo delle functions' "
                              "per riattivarlo. Posiziona the cursor su una function to see the diagram.")
        return f

    def diagram_toggle(self):
        self.cfg["diagram_enabled"] = self.diagram_var.get()
        save_config(self.cfg)
        if self.diagram_var.get():
            self._diagram_message("Diagramma active: posiziona the cursor su una function.")
            self.diagram_refresh(force=True)
        else:
            self._diagram_cancel()
            self._diagram_key = None
            self._diagram_message("Diagramma spento: spunta 'Diagramma visivo delle functions' "
                                  "per riattivarlo.")

    def diagram_option(self, key):
        self.cfg[key] = self.diagram_opts[key].get()
        save_config(self.cfg)
        self._diagram_message("Modalita' diagram: %s" % self.diagram_opts[key].get())

    def _diagram_cancel(self):
        self._diagram_tok += 1
        if self._diagram_job:
            try:
                self.after_cancel(self._diagram_job)
            except (ValueError, tk.TclError):
                pass
            self._diagram_job = None

    def diagram_shutdown(self):
        self._diagram_cancel()
        self._diagram_data = {}
        self._diagram_key = None

    def _diagram_message(self, text, tag="dim"):
        t = self.diagram_canvas
        t.configure(state="normal")
        t.delete("1.0", "end")
        t.insert("end", text + "\n", tag)
        t.configure(state="disabled")
        self._diagram_map = {}

    def diagram_refresh(self, ed=None, force=False):
        """Aggiorna the diagram if needed. No-op if the tab is not visible or disabled."""
        if not self.cfg.get("diagram_enabled", True):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.bottom.select() != str(self.diagram_frame):
            return
        if not cur:
            self._diagram_cancel()
            self._diagram_message("Nessun file open.")
            return
        line = int(cur.text.index("insert").split(".")[0])
        key = (cur.path, line)
        if key == self._diagram_key and not force:
            return
        self._diagram_key = key
        if self._diagram_job:
            try:
                self.after_cancel(self._diagram_job)
            except (ValueError, tk.TclError):
                pass
        self._diagram_job = self.after(300, lambda: self._diagram_do(cur, line))
        self.diagram_info.set("stabilisco...")

    def _diagram_do(self, cur, line):
        """After the debounce: resolve the symbol at the cursor via documentSymbol,
        then branch: function/method -> hover signature diagram; class/namespace/struct/enum -> structural diagram."""
        self._diagram_job = None
        self._diagram_tok += 1
        tok = self._diagram_tok
        if not self.lsp:
            self._diagram_message("clangd not active: the diagram needs it.", "err")
            return
        self.diagram_info.set("resolving symbol...")
        self.lsp.request("textDocument/documentSymbol", {"textDocument": {"uri": cur.uri}},
                         lambda r: self._diagram_symbol(r, cur, line, tok))

    def _enclosing_symbol(self, items, line):
        """Innermost symbol whose selectionRange contains 'line' (1-based). Returns (kind, name, sym) or None."""
        best = None

        def walk(items):
            for s in items:
                rng = s.get("selectionRange") or (s.get("location") or {}).get("range") or s.get("range")
                if not rng:
                    continue
                a = rng["start"]["line"] + 1
                b = rng["end"]["line"] + 1
                if a <= line <= b:
                    best = (s.get("kind"), s.get("name", "?"), s)
                    walk(s.get("children") or [])
        walk(items or [])
        return best

    def _diagram_symbol(self, res, cur, line, tok):
        """Dispatch the diagram by the kind of the symbol under the cursor."""
        if tok != self._diagram_tok:
            return
        enc = self._enclosing_symbol(res or [], line)
        if not enc:
            self._diagram_message("Nessuna symbol at the current line.")
            return
        kind, name, sym = enc
        if kind in (6, 7, 8, 9):  # function / method / constructor / field: keep the function diagram
            self.diagram_info.set("extracting function details...")
            rng = sym.get("selectionRange") or sym.get("range")
            pos = rng["start"] if rng else {"line": line - 1, "character": 0}
            self.lsp.request("textDocument/hover",
                             {"textDocument": {"uri": cur.uri},
                              "position": {"line": pos["line"], "character": pos["character"]}},
                             lambda r: self._diagram_render(r, name, tok))
        elif kind in (2, 3, 5, 22, 23):  # module / namespace / class / enum / struct: structural diagram
            self._diagram_draw_structure(sym, name, kind)
        else:
            self._diagram_message("Nessuna diagram for this symbol.")

    def _diagram_draw_structure(self, sym, name, kind):
        """Draw the structural diagram of a class/namespace/struct/enum: nested types,
        methods and members. Each line maps back to its source line (click to jump)."""
        label = {2: "module", 3: "namespace", 5: "class", 22: "enum", 23: "struct"}.get(kind, "type")
        t = self.diagram_canvas
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._diagram_map = {}
        rng = sym.get("selectionRange") or sym.get("range")
        head_line = (rng["start"]["line"] + 1) if rng else 1
        n = 0
        t.insert("end", "%s %s {\n" % (label, name), "sig")
        n += 1
        self._diagram_map[n] = head_line
        groups = {}
        for c in sym.get("children") or []:
            crng = c.get("selectionRange") or c.get("range")
            if not crng:
                continue
            groups.setdefault(c.get("kind"), []).append(
                (c.get("name", "?"), (c.get("detail") or "")[:50], crng["start"]["line"] + 1))
        order = [3, 5, 23, 22, 6, 7, 8, 9, 10, 11, 13, 14]
        shown = 0
        for ck in order:
            if ck not in groups:
                continue
            if ck in (3, 5, 22, 23):
                tag, pre = "flow", "  nested %s" % {3: "namespace", 5: "class", 22: "enum", 23: "struct"}[ck]
            elif ck in (6, 7, 8):
                tag, pre = "ret", "  method"
            else:
                tag, pre = "param", "  member"
            for nm, detail, line in groups[ck]:
                t.insert("end", "%s: %s" % (pre, nm), tag)
                if detail:
                    t.insert("end", "  %s" % detail, "ptype")
                t.insert("end", "\n")
                n += 1
                self._diagram_map[n] = line
                shown += 1
        if not shown:
            t.insert("end", "  (no members reported)\n", "dim")
            n += 1
        t.insert("end", "}\n", "sig")
        n += 1
        self._diagram_map[n] = head_line
        t.configure(state="disabled")
        self.diagram_info.set("diagram: %s %s" % (label, name))

    def _extract_function_name(self, ed, line):
        """Extract the function name from the current line."""
        text = ed.text.get("%d.0" % line, "%d.end" % line)
        m = re.search(r"\b(\w+)\s*\(", text)
        return m.group(1) if m else None

    def _diagram_render(self, res, func_name, tok):
        """Render the visual diagram of the function."""
        if tok != self._diagram_tok:
            return
        txt = md_to_text(res.get("contents")) if res else ""
        if not txt:
            self._diagram_message("Nessuna signature available.", "err")
            return
        sig = self._parse_signature(txt)
        if not sig:
            self._diagram_message("Signature not recognized.", "err")
            return
        self._diagram_sig = sig
        self._diagram_func_name = func_name
        self._diagram_draw(sig, func_name)
        self.diagram_info.set("diagram: %s" % func_name)

    def _parse_signature(self, txt):
        """Parse the function signature from text (return type, name, params)."""
        m = re.search(r"(\w+)\s*\(([^)]*)\)", txt)
        if not m:
            return None
        params_str = m.group(2)
        params = [p.strip() for p in params_str.split(",") if p.strip()]
        return {"name": m.group(1), "params": params, "return_type": "int"}

    def _diagram_draw(self, sig, func_name):
        """Draw the visual diagram with the canvas."""
        t = self.diagram_canvas
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._diagram_map = {}
        n = 0
        t.insert("end", "%s %s(%s)\n" % (sig["return_type"], sig["name"],
                                          ", ".join(sig["params"])), "sig")
        n += 1
        self._diagram_map[n] = 1
        y = 0
        for i, param in enumerate(sig["params"]):
            name, _, rest = param.partition(" ")
            t.insert("end", "  param %d: %s" % (i + 1, name), "param")
            if rest.strip():
                t.insert("end", "  %s" % rest.strip(), "ptype")
            t.insert("end", "\n")
            n += 1
            self._diagram_map[n] = i + 2
        t.insert("end", "  return: %s\n" % sig["return_type"], "ret")
        n += 1
        self._diagram_map[n] = len(sig["params"]) + 2
        t.insert("end", "  stack: parameters and local variables (current frame)\n", "stack")
        n += 1
        self._diagram_map[n] = len(sig["params"]) + 3
        t.insert("end", "  heap: dynamic memory (new/malloc) used by the function\n", "heap")
        n += 1
        self._diagram_map[n] = len(sig["params"]) + 4
        t.insert("end", "  called by: see 'Find references' (Shift+F12) for the call sites\n", "flow")
        n += 1
        self._diagram_map[n] = len(sig["params"]) + 5
        t.configure(state="disabled")

    def _diagram_click(self, _e):
        """Click on the diagram: go to the corresponding line in the source."""
        ed = self.current_editor()
        if not ed:
            return
        line = self._diagram_map.get(int(self.diagram_canvas.index("current").split(".")[0]))
        if line:
            self.goto(ed.path, line, 0, record=False)

    def diagram_cursor(self, ed):
        """The editor cursor moved: update the diagram."""
        if ed is not self.current_editor():
            return
        self.diagram_refresh(ed)


class App(FilesMixin, AsmMixin, TestMixin, GitMixin, TermMixin, DebugMixin, DiagramMixin, tk.Tk):
    def __init__(self, folder=None):
        super().__init__()
        self.title("CppIDE")
        self.geometry("1450x880")
        self.cfg = load_config()
        self.root_dir = None
        self.lsp = None
        self.editors = {}
        self.diags = {}
        self.prob_items = []
        self.nav = []       # posizioni da cui siamo partiti (per "indietro")
        self.nav_fwd = []   # posizioni lasciate tornando indietro (per "avanti")
        self.history = [{"role": "system", "content": SYSTEM_PROMPT}]
        self.ai_busy = False
        self.job = None           # processo di build/esecuzione in corso (o True mentre parte)
        self.job_stopped = False
        self.dbg_init()
        self.term_init()
        self.git_init()
        self.test_init()
        self.asm_init()
        self.diagram_init()
        self._cdb_cache = None
        self._outline_token = 0
        self._outline_sig = None
        self._outline_pos = {}
        self.search_items = []
        self.status = tk.StringVar(value="")
        self.zoom = {**DEFAULT_ZOOM, **self.cfg.get("zoom", {})}
        self._zoom_save = None
        mono, sans = "DejaVu Sans Mono", "DejaVu Sans"
        self.fonts = {k: tkfont.Font(family=(mono if k in ("editor", "problems", "output", "diagram") else sans),
                                     size=self.zoom[k]) for k in DEFAULT_ZOOM}
        self.help_fonts = [tkfont.Font(family=mono, size=self.zoom["help"], weight="bold"),
                           tkfont.Font(family=sans, size=self.zoom["help"], weight="bold")]
        self._build_ui()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.after(30, self._pump)
        self.after(AUTOSAVE_MS, self._autosave_tick)
        last = self.cfg.get("last_project", "")
        folder = folder or (last if last and os.path.isdir(last) else None)
        if folder:
            self.open_folder(folder)  # avvia anche clangd e riapre i file della sessione
        else:
            self.start_lsp()
        self.after(800, self.offer_recovery)

    def _pump(self):
        try:
            while True:
                fn, args = UI.get_nowait()
                try:
                    fn(*args)
                except KeyboardInterrupt:  # Ctrl+C: quit the app cleanly (mirror Qt)
                    self.quit()
                    return
                except Exception:
                    traceback.print_exc()
        except queue.Empty:
            pass
        self.after(30, self._pump)

    def report_callback_exception(self, exc, val, tb):
        """Ctrl+C (KeyboardInterrupt) inside a Tk callback: quit cleanly, no traceback noise.

        tkinter's CallWrapper catches every exception raised by a bound callback and
        routes it here (see _report_exception). The default prints "Exception in Tkinter
        callback" + a traceback, which is pure noise on Ctrl+C. We intercept it: KeyboardInterrupt
        exits the app cleanly (like the Qt backend); any other error keeps the default report."""
        if exc is KeyboardInterrupt:
            self.quit()
            return
        print("Exception in Tkinter callback", file=sys.stderr)
        traceback.print_exception(exc, val, tb)

    # --- UI
    def _ed(self, fn):
        ed = self.current_editor()
        if ed:
            fn(ed)

    def _build_ui(self):
        self.unused_var = tk.BooleanVar(value=bool(self.cfg.get("unused_vars", True)))
        self.fmt_var = tk.BooleanVar(value=bool(self.cfg.get("format_on_save", False)))
        self.target_var = tk.StringVar(value="")
        self.args_var = tk.StringVar(value="")
        m = tk.Menu(self)
        f = tk.Menu(m, tearoff=0)
        f.add_command(label="Apri cartella...", command=self.open_folder)
        f.add_command(label="Apri file...  Ctrl+O", command=self.open_file_dialog)
        f.add_command(label="Nuovo file...  Ctrl+N", command=self.new_file)
        f.add_command(label="Nuova classe...", command=self.new_class)
        f.add_command(label="Nuova cartella...", command=self.new_folder)
        f.add_separator()
        f.add_command(label="Apri file veloce...  Ctrl+P", command=self.quick_open)
        f.add_command(label="Cerca simbolo nel progetto...  Ctrl+T", command=self.quick_symbol)
        f.add_separator()
        f.add_command(label="Salva  Ctrl+S", command=self.save)
        f.add_command(label="Salva con nome...  Ctrl+Shift+S", command=self.save_as)
        f.add_command(label="Chiudi scheda  Ctrl+W", command=self.close_tab)
        f.add_separator()
        f.add_command(label="Esci", command=self.on_close)
        m.add_cascade(label="File", menu=f)
        em = tk.Menu(m, tearoff=0)
        em.add_command(label="Trova  Ctrl+F", command=lambda: self._ed(lambda e: e.show_find(False)))
        em.add_command(label="Sostituisci  Ctrl+H", command=lambda: self._ed(lambda e: e.show_find(True)))
        em.add_command(label="Cerca nel progetto  Ctrl+Shift+F", command=self.focus_search)
        em.add_command(label="Passa a header/sorgente  F4", command=self.switch_header_source)
        em.add_separator()
        em.add_command(label="Trova riferimenti  Shift+F12", command=lambda: self._ed(lambda e: e.find_refs()))
        em.add_command(label="Rinomina simbolo  F2", command=lambda: self._ed(lambda e: e.rename()))
        em.add_command(label="Correzioni rapide  Ctrl+.", command=lambda: self._ed(lambda e: e.quick_fix()))
        em.add_separator()
        em.add_command(label="Formatta (selezione o file)  Ctrl+Shift+I", command=lambda: self._ed(lambda e: e.format()))
        em.add_command(label="Commenta/decommenta  Ctrl+/", command=lambda: self._ed(lambda e: e.toggle_comment()))
        m.add_cascade(label="Modifica", menu=em)
        b = tk.Menu(m, tearoff=0)
        b.add_command(label="Esegui  F5", command=self.run_target)
        b.add_command(label="Ferma  Shift+F5", command=self.stop_job)
        b.add_separator()
        b.add_command(label="Configura CMake  F6", command=self.cmake_configure)
        b.add_command(label="Compila  F7", command=self.cmake_build)
        b.add_separator()
        self.compiler_var = tk.StringVar(value=self.cfg["compiler"])
        cm = tk.Menu(b, tearoff=0)
        for key, (label, _bd, _cc) in COMPILERS.items():
            ok = key == "auto" or shutil.which(key)
            cm.add_radiobutton(label=label + ("" if ok else " (non installato)"),
                               variable=self.compiler_var, value=key, command=self.set_compiler,
                               state="normal" if ok else "disabled")
        b.add_cascade(label="Compilatore", menu=cm)
        self.san_var = tk.StringVar(value=self.san_key())
        sm = tk.Menu(b, tearoff=0)
        for key, (label, _sfx, _val) in SANITIZERS.items():
            sm.add_radiobutton(label=label, variable=self.san_var, value=key, command=self.set_sanitizer)
        b.add_cascade(label="Sanitizer", menu=sm)
        self.type_var = tk.StringVar(value=self.cfg.get("build_type", "Debug"))
        tm = tk.Menu(b, tearoff=0)
        for bt in BUILD_TYPES:
            tm.add_radiobutton(label=bt, variable=self.type_var, value=bt, command=self.set_build_type)
        b.add_cascade(label="Tipo di build", menu=tm)
        m.add_cascade(label="Build", menu=b)
        dm = tk.Menu(m, tearoff=0)
        dm.add_command(label="Avvia / Continua  F8", command=lambda: self.dbg_cmd("continue"))
        dm.add_command(label="Passo sopra  F10", command=lambda: self.dbg_cmd("next"))
        dm.add_command(label="Passo dentro  F11", command=lambda: self.dbg_cmd("stepIn"))
        dm.add_command(label="Passo fuori  Shift+F11", command=lambda: self.dbg_cmd("stepOut"))
        dm.add_command(label="Pausa", command=lambda: self.dbg_cmd("pause"))
        dm.add_command(label="Ferma  Shift+F5", command=self.stop_job)
        dm.add_separator()
        dm.add_command(label="Imposta/rimuovi breakpoint  F9", command=lambda: self._ed(lambda e: e.toggle_bp()))
        dm.add_command(label="Rimuovi tutti i breakpoint", command=self.dbg_clear_bps)
        self.adapter_var = tk.StringVar(value=self.cfg.get("debug_adapter", "auto"))
        am = tk.Menu(dm, tearoff=0)
        for key, label in (("auto", "Automatico (lldb-dap, poi gdb)"), ("lldb-dap", "lldb-dap"), ("gdb", "gdb (>= 14)")):
            am.add_radiobutton(label=label, variable=self.adapter_var, value=key, command=self.set_adapter)
        dm.add_cascade(label="Adattatore", menu=am)
        m.add_cascade(label="Debug", menu=dm)
        b.insert_command(0, label="Esegui test (ctest)", command=lambda: self.test_run())
        gm = tk.Menu(m, tearoff=0)
        gm.add_command(label="Aggiorna stato", command=self.git_refresh)
        gm.add_command(label="Diff del file corrente", command=self.git_show_current)
        gm.add_command(label="Stage di tutto", command=lambda: (self.git_list.selection_clear(0, "end"), self.git_stage()))
        gm.add_command(label="Commit...", command=lambda: (self.bottom.select(self.git_frame),
                                                          self.git_msg_entry.focus_set()))
        m.add_cascade(label="Git", menu=gm)
        tmn = tk.Menu(m, tearoff=0)
        tmn.add_command(label="Terminale  Ctrl+`", command=self.term_focus)
        tmn.add_command(label="Riavvia il terminale", command=self.term_restart)
        m.add_cascade(label="Strumenti", menu=tmn)
        s = tk.Menu(m, tearoff=0)
        s.add_checkbutton(label="Evidenzia variabili non usate", variable=self.unused_var,
                          command=self.toggle_unused)
        s.add_checkbutton(label="Formatta al salvataggio (clang-format)", variable=self.fmt_var,
                          command=self.toggle_fmt)
        s.add_checkbutton(label="Assembly in tempo reale (usa CPU)", variable=self.asm_var,
                          command=self.asm_toggle)
        s.add_separator()
        s.add_command(label="Server AI / clangd...", command=self.settings)
        m.add_cascade(label="Impostazioni", menu=s)
        self.config(menu=m)
        self.bind("<Control-s>", lambda e: self.save())
        self.bind("<Control-o>", lambda e: self.open_file_dialog())
        self.bind("<Control-w>", lambda e: self.close_tab())
        self.bind("<F5>", lambda e: self.run_target())
        self.bind("<Shift-F5>", lambda e: self.stop_job())
        self.bind("<F6>", lambda e: self.cmake_configure())
        self.bind("<F7>", lambda e: self.cmake_build())
        self.bind("<Control-grave>", lambda e: self.term_focus())
        self.bind("<FocusIn>", lambda e: self.git_soon(800) if e.widget is self else None)
        self.bind("<F8>", lambda e: self.dbg_cmd("continue"))
        self.bind("<F10>", lambda e: (self.dbg_cmd("next"), "break")[1])  # "break": F10 aprirebbe il menu di Tk
        self.bind("<F11>", lambda e: self.dbg_cmd("stepIn"))
        self.bind("<Shift-F11>", lambda e: self.dbg_cmd("stepOut"))
        self.bind("<Control-F>", lambda e: self.focus_search())
        self.bind("<Alt-Left>", lambda e: self.nav_back())
        self.bind("<Alt-Right>", lambda e: self.nav_forward())
        self.bind_all("<ButtonPress>", self._mouse_nav, add="+")  # tasti laterali (X11: 8 = indietro, 9 = avanti)

        # barra Esegui: target CMake e argomenti
        tb = ttk.Frame(self)
        tb.pack(fill="x", side="top", padx=4, pady=3)
        ttk.Label(tb, text="Target:").pack(side="left")
        self.target_box = ttk.Combobox(tb, textvariable=self.target_var, state="readonly", width=26)
        self.target_box.pack(side="left", padx=(4, 10))
        ttk.Label(tb, text="Argomenti:").pack(side="left")
        ent = ttk.Entry(tb, textvariable=self.args_var, width=48)
        ent.pack(side="left", padx=(4, 10))
        ent.bind("<Return>", lambda e: self.run_target())
        ttk.Button(tb, text="▶ Esegui (F5)", command=self.run_target).pack(side="left")
        ttk.Button(tb, text="■ Ferma", command=self.stop_job).pack(side="left", padx=4)
        ttk.Button(tb, text="Compila (F7)", command=self.cmake_build).pack(side="left")
        ttk.Separator(tb, orient="vertical").pack(side="left", fill="y", padx=8)
        for label, cmd in (("Debug (F8)", "continue"), ("Sopra (F10)", "next"), ("Dentro (F11)", "stepIn"),
                           ("Fuori", "stepOut")):
            ttk.Button(tb, text=label, command=lambda c=cmd: self.dbg_cmd(c)).pack(side="left", padx=1)

        outer = tk.PanedWindow(self, orient="horizontal", sashwidth=5)
        outer.pack(fill="both", expand=True)

        # sinistra: albero file + struttura del file
        self.left_nb = ttk.Notebook(outer)
        left = ttk.Frame(self.left_nb)
        self.tree = ttk.Treeview(left, show="tree", selectmode="browse")
        sb = ttk.Scrollbar(left, command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.tree.bind("<<TreeviewOpen>>", self._tree_open)
        self.tree.bind("<Double-1>", self._tree_dbl)
        self.left_nb.add(left, text="File")
        self.outline_frame = ttk.Frame(self.left_nb)
        self.outline = ttk.Treeview(self.outline_frame, show="tree", selectmode="browse")
        osb = ttk.Scrollbar(self.outline_frame, command=self.outline.yview)
        self.outline.configure(yscrollcommand=osb.set)
        self.outline.pack(side="left", fill="both", expand=True)
        osb.pack(side="right", fill="y")
        self.outline.bind("<ButtonRelease-1>", self._outline_click)
        self.left_nb.add(self.outline_frame, text="Struttura")
        self.left_nb.bind("<<NotebookTabChanged>>", lambda e: self.update_outline())
        outer.add(self.left_nb, width=250)

        # centro: editor + pannello inferiore
        center = tk.PanedWindow(outer, orient="vertical", sashwidth=5)
        self.nb = CloseableNotebook(center, self.close_tab)
        self.nb.bind("<<NotebookTabChanged>>",
                     lambda e: (self.update_help(), self.update_outline(), self.asm_refresh(), self.diagram_refresh(), self.update_fmt()))
        center.add(self.nb, height=600)
        self.bottom = ttk.Notebook(center)
        pf = ttk.Frame(self.bottom)
        self.prob = tk.Listbox(pf, font=self.fonts["problems"], activestyle="none")
        self.prob.pack(fill="both", expand=True)
        self.prob.bind("<Double-1>", self._prob_click)
        of = ttk.Frame(self.bottom)
        self.out = tk.Text(of, font=self.fonts["output"], background="#1e1e1e", foreground="#d4d4d4")
        self.out.tag_configure("err", foreground="#f48771")
        self.out.pack(fill="both", expand=True)
        self.out.bind("<Double-1>", self._out_click)
        self.bottom.add(pf, text="Problemi")
        self.bottom.add(of, text="Output")
        hf = ttk.Frame(self.bottom)
        self.helpbox = tk.Text(hf, wrap="word", state="disabled", font=self.fonts["help"],
                               background="#1e1e1e", foreground="#d4d4d4", borderwidth=0,
                               padx=10, pady=6, cursor="arrow")
        hsb = ttk.Scrollbar(hf, command=self.helpbox.yview)
        self.helpbox.configure(yscrollcommand=hsb.set)
        hsb.pack(side="right", fill="y")
        self.helpbox.pack(side="left", fill="both", expand=True)
        self._help_tags()
        self.helpbox.bind("<Double-1>", self._help_click)
        self.bottom.add(hf, text="Help")
        # scheda Cerca: ricerca nel progetto (ripgrep) e risultati di "Trova riferimenti"
        self.search_frame = ttk.Frame(self.bottom)
        top = ttk.Frame(self.search_frame)
        top.pack(fill="x")
        self.search_var = tk.StringVar()
        self.search_re = tk.BooleanVar(value=False)
        self.search_ent = ttk.Entry(top, textvariable=self.search_var)
        self.search_ent.pack(side="left", fill="x", expand=True, padx=4, pady=3)
        self.search_ent.bind("<Return>", lambda e: self.project_search())
        ttk.Checkbutton(top, text="Regex", variable=self.search_re).pack(side="left")
        ttk.Button(top, text="Cerca", command=self.project_search).pack(side="left", padx=4)
        self.found = tk.Listbox(self.search_frame, font=self.fonts["problems"], activestyle="none")
        self.found.pack(fill="both", expand=True)
        self.found.bind("<Double-1>", self._found_click)
        self.bottom.add(self.search_frame, text="Cerca")
        self.debug_frame = self._build_debug(self.bottom)
        self.bottom.add(self.debug_frame, text="Debug")
        self.term_frame = self._build_term(self.bottom)
        self.bottom.add(self.term_frame, text="Terminale")
        self.git_frame = self._build_git(self.bottom)
        self.bottom.add(self.git_frame, text="Git")
        self.test_frame = self._build_test(self.bottom)
        self.bottom.add(self.test_frame, text="Test")
        self.asm_frame = self._build_asm(self.bottom)
        self.bottom.add(self.asm_frame, text="Assembly")
        self.diagram_frame = self._build_diagram(self.bottom)
        self.bottom.add(self.diagram_frame, text="Diagram")
        self.bottom.bind("<<NotebookTabChanged>>", self._bottom_tab)
        for c, col in GIT_COLORS.items():
            self.tree.tag_configure(f"g_{c}", foreground=col)
        self.out_frame = of
        center.add(self.bottom)
        outer.add(center, width=800)

        outer.add(self._build_ai(outer), width=380)

        sb = ttk.Frame(self)
        sb.pack(fill="x", side="bottom")
        self.fileinfo_var = tk.StringVar()
        ttk.Label(sb, textvariable=self.fileinfo_var, anchor="e").pack(side="right", padx=8)
        ttk.Label(sb, textvariable=self.status, anchor="w").pack(side="left", fill="x", expand=True)

        # zoom: Ctrl + rotella su ogni sezione; Ctrl +/-/0 sulla sezione col focus
        zw = {"tree": (self.tree, self.outline, self.dbg_vars, self.test_tree),
              "problems": (self.prob, self.found, self.dbg_stack, self.git_list),
              "output": (self.out, self.dbg_con, self.term, self.git_diff, self.test_det, self.asm_text),
              "chat": (self.chat, self.inp), "help": (self.helpbox,),
              "diagram": (self.diagram_canvas,)}
        self.zoom_widgets = {str(w): sec for sec, ws in zw.items() for w in ws}
        for ws in zw.values():
            for w in ws:
                self.bind_zoom(w)
        self._tree_style()
        for seq, d in (("<Control-plus>", 1), ("<Control-equal>", 1), ("<Control-KP_Add>", 1),
                       ("<Control-minus>", -1), ("<Control-KP_Subtract>", -1), ("<Control-Key-0>", 0)):
            self.bind_all(seq, lambda e, d=d: self._zoom_key(d))
        self.files_init_ui()

    def _build_ai(self, parent):
        f = ttk.Frame(parent)
        ttk.Label(f, text="Assistente AI").pack(anchor="w", padx=6, pady=(6, 0))
        self.chat = tk.Text(f, wrap="word", width=44, state="disabled", font=self.fonts["chat"],
                            background="#1e1e1e", foreground="#d4d4d4", borderwidth=0, padx=6)
        self.chat.tag_configure("you", foreground="#4fc1ff")
        self.chat.pack(fill="both", expand=True, padx=4, pady=4)
        self.use_ctx = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Includi file/selezione corrente + errori",
                        variable=self.use_ctx).pack(anchor="w", padx=6)
        self.inp = tk.Text(f, height=4, wrap="word", font=self.fonts["chat"])
        self.inp.pack(fill="x", padx=4, pady=4)
        self.inp.bind("<Control-Return>", lambda e: (self.ai_send(), "break")[1])
        row = ttk.Frame(f)
        row.pack(fill="x", padx=4, pady=(0, 6))
        ttk.Button(row, text="Invia (Ctrl+Invio)", command=self.ai_send).pack(side="left")
        ttk.Button(row, text="Inserisci codice", command=self.ai_insert).pack(side="left", padx=4)
        ttk.Button(row, text="Nuova chat", command=self.ai_reset).pack(side="left")
        return f

    def _bottom_tab(self, _e):
        if self.bottom.select() == str(self.term_frame):  # il terminale parte alla prima apertura
            self.term_start()
            self.term.focus_set()
        elif self.bottom.select() == str(self.asm_frame):  # l'assembly si compila solo a scheda visibile
            self.asm_refresh()
        elif self.bottom.select() == str(self.diagram_frame):  # il diagramma si aggiorna alla scheda visibile
            self.diagram_refresh()

    # --- cartelle e file
    def open_folder(self, path=None):
        path = path or filedialog.askdirectory(parent=self)
        if not path:
            return
        path = os.path.abspath(path)
        if self.root_dir and self.root_dir != path:  # cambio progetto: salva la sessione e chiudi le schede
            self.save_session()
            for ed in list(self.editors.values()):
                self.close_tab(ed)
        self.root_dir = path
        self.cfg["last_project"] = self.root_dir
        save_config(self.cfg)
        self.title(f"CppIDE - {self.root_dir}")
        self.tree.delete(*self.tree.get_children())
        root = self.tree.insert("", "end", text=os.path.basename(self.root_dir) or "/",
                                values=(self.root_dir,), open=True)
        self._fill_tree(root, self.root_dir)
        rc = self.cfg.get("run_cfg", {}).get(self.root_dir, {})
        self.target_var.set(rc.get("target", ""))
        self.args_var.set(rc.get("args", ""))
        self.refresh_targets()
        self.start_lsp()
        self.restore_session()
        self.git_refresh()
        self.test_list()

    def _fill_tree(self, parent, path):
        try:
            entries = sorted(os.scandir(path), key=lambda e: (not e.is_dir(), e.name.lower()))
        except OSError:
            return
        for e in entries:
            if e.name.startswith(".") or e.name == "__pycache__" or e.name == "build" or e.name.startswith("build-"):
                continue
            iid = self.tree.insert(parent, "end", text=e.name, values=(e.path,))
            if e.is_dir():
                self.tree.insert(iid, "end", text="…")

    def _tree_open(self, _e):
        iid = self.tree.focus()
        kids = self.tree.get_children(iid)
        if len(kids) == 1 and self.tree.item(kids[0], "text") == "…":
            self.tree.delete(kids[0])
            self._fill_tree(iid, str(self.tree.item(iid, "values")[0]))
            self.git_decorate()

    def _tree_dbl(self, _e):
        iid = self.tree.focus()
        if not iid:
            return
        p = str(self.tree.item(iid, "values")[0])
        if os.path.isfile(p):
            self.open_file(p)

    def open_file_dialog(self):
        p = filedialog.askopenfilename(parent=self, initialdir=self.root_dir or os.getcwd())
        if p:
            self.open_file(p)

    def open_file(self, path):
        path = str(Path(path).resolve())
        if path in self.editors:
            self.nb.select(self.editors[path])
            return self.editors[path]
        props = editorconfig(path)
        try:
            data, fmt = read_file(path, props)
        except (OSError, ValueError) as e:
            messagebox.showerror("CppIDE", f"{os.path.basename(path)}: {e}", parent=self)
            return None
        ed = Editor(self.nb, self, path)
        ed.fmt, ed.ec = fmt, props
        self.nb.add(ed, text=os.path.basename(path))
        self.nb.select(ed)
        ed.text.insert("1.0", data)
        ed.text.edit_reset()
        ed.text.edit_modified(False)
        ed.highlight()
        ed.update_lines()
        self.update_help(ed)
        self.editors[path] = ed
        for ln in self.cfg.get("breakpoints", {}).get(path, []):
            ed.add_bp(ln)
        ed.draw_gutter()
        ed.lsp_open()
        self.update_outline(ed)
        self.files_bind_editor(ed)
        ed.text.focus_set()
        self.update_fmt()
        if fmt.mixed:
            self.status.set(f"{os.path.basename(path)}: fine riga miste, al salvataggio diventano tutte "
                            f"{fmt.label.split()[-1]}")
        elif fmt.enc not in ("utf-8", "utf-16-le", "utf-16-be"):
            self.status.set(f"{os.path.basename(path)} non e' UTF-8: lo leggo come {fmt.enc} e lo salvo uguale")
        return ed

    def current_editor(self):
        sel = self.nb.select()
        return self.nametowidget(sel) if sel else None

    def refresh_tab(self, ed):
        self.nb.tab(ed, text=os.path.basename(ed.path) + (" ●" if ed.dirty else ""))

    def update_fmt(self):
        ed = self.current_editor()
        self.fileinfo_var.set(ed.fmt.label if ed else "")

    # --- salvataggio automatico dei buffer modificati e recupero dopo un crash
    def _autosave_tick(self):
        try:
            for ed in list(self.editors.values()):
                if ed.dirty and getattr(ed, "_rec_n", None) != ed._edits_n:
                    recovery_write(ed.path, ed.text.get("1.0", "end-1c"))
                    ed._rec_n = ed._edits_n
        except Exception:
            traceback.print_exc()
        self.after(AUTOSAVE_MS, self._autosave_tick)

    def offer_recovery(self):
        """All'avvio: ripropone i buffer non salvati di una sessione finita male (o chiusa senza salvare)."""
        todo = []
        for d in recovery_list():
            p = d["path"]
            try:
                disk, _ = read_file(p)
            except (OSError, ValueError):
                recovery_drop(p)  # il file non c'e' piu'
                continue
            if disk == d["text"]:
                recovery_drop(p)  # gia' identico a quello su disco
                continue
            todo.append((d, _mtime(p) != d.get("base_mtime")))
        if not todo:
            return
        lines = [("⚠ " if changed else "• ") + d["path"] for d, changed in todo[:12]]
        more = f"\n… e altri {len(todo) - 12}" if len(todo) > 12 else ""
        warn = "\n\n⚠ = il file e' cambiato anche sul disco dopo l'ultimo salvataggio automatico." \
            if any(c for _, c in todo) else ""
        if not messagebox.askyesno(
                "CppIDE", "Ci sono modifiche non salvate dell'ultima sessione:\n\n" + "\n".join(lines) + more +
                warn + "\n\nRipristinarle?", parent=self):
            for d, _ in todo:
                recovery_drop(d["path"])
            return
        for d, _ in todo:
            ed = self.open_file(d["path"])
            if not ed:
                continue
            t = ed.text
            t.delete("1.0", "end")
            t.insert("1.0", d["text"])
            t.edit_reset()
            t.edit_modified(False)
            ed.dirty = True
            ed._edits_n += 1
            self.refresh_tab(ed)
            ed.refresh()
        self.status.set(f"Ripristinati {len(todo)} file con modifiche non salvate")

    def save(self):
        ed = self.current_editor()
        if not ed:
            return
        if self.cfg.get("format_on_save") and self.lsp:
            ed.format(then=lambda: (ed.save(), self.git_soon()))  # formatta con clangd e poi salva
        else:
            ed.save()
            self.git_soon()

    def save_all(self):
        for ed in self.editors.values():
            if ed.dirty:
                ed.save()

    def close_tab(self, ed=None):
        ed = ed or self.current_editor()
        if not ed:
            return
        if ed.dirty:
            ans = messagebox.askyesnocancel(
                "CppIDE", f"Salvare le modifiche a {os.path.basename(ed.path)}?", parent=self)
            if ans is None:
                return
            if ans:
                ed.save()
            else:
                recovery_drop(ed.path)
        self.store_bps(ed)
        if self.lsp:
            self.lsp.notify("textDocument/didClose", {"textDocument": {"uri": ed.uri}})
        self.nb.forget(ed)
        self.editors.pop(ed.path, None)
        self.diags.pop(ed.uri, None)
        ed.destroy()
        self.refresh_problems()
        self.update_help()
        self.update_outline()

    # --- sessione (file aperti)
    def save_session(self):
        if not self.root_dir:
            return
        files = [[ed.path, ed.text.index("insert")]
                 for ed in (self.nametowidget(t) for t in self.nb.tabs())]
        for ed in self.editors.values():
            self.store_bps(ed)
        cur = self.current_editor()
        self.cfg.setdefault("sessions", {})[self.root_dir] = {"files": files, "active": cur.path if cur else ""}

    def restore_session(self):
        s = self.cfg.get("sessions", {}).get(self.root_dir)
        if not s:
            return
        for path, pos in s.get("files", []):
            if os.path.isfile(path):
                ed = self.open_file(path)
                if ed:
                    ed.text.mark_set("insert", pos)
                    ed.after(200, lambda e=ed: (e.text.see("insert"), e.update_lines()))
        act = s.get("active")
        if act and os.path.isfile(act):
            ed = self.editors.get(str(Path(act).resolve()))
            if ed:
                self.nb.select(ed)

    def _here(self):
        cur = self.current_editor()
        return (cur.path, cur.text.index("insert")) if cur else None

    def _mouse_nav(self, e):
        if e.num == 8:
            self.nav_back()
        elif e.num == 9:
            self.nav_forward()

    def _jump(self, pos):
        l, c = pos[1].split(".")
        self.goto(pos[0], int(l), int(c), record=False)

    def nav_back(self):
        if not self.nav:
            self.status.set("Nessuna posizione precedente")
            return
        here = self._here()
        if here:
            self.nav_fwd.append(here)
        self._jump(self.nav.pop())

    def nav_forward(self):
        if not self.nav_fwd:
            self.status.set("Nessuna posizione successiva")
            return
        here = self._here()
        if here:
            self.nav.append(here)
        self._jump(self.nav_fwd.pop())

    def goto(self, path, line, col, record=True):
        if record:
            here = self._here()
            if here:
                self.nav.append(here)
                del self.nav[:-50]
            self.nav_fwd.clear()  # un nuovo salto cancella la cronologia "avanti"
        ed = self.open_file(path)
        if ed:
            ed.text.mark_set("insert", f"{line}.{col}")
            ed.text.see("insert")
            ed.text.focus_set()

    # --- LSP
    def start_lsp(self):
        if self.lsp:
            self.lsp.stop()
            self.lsp = None
        root = self.root_dir or os.getcwd()
        # --query-driver: clangd chiede a g++/clang++ i propri include di sistema (libstdc++, ecc.)
        # --fallback-style: stile di clang-format se il progetto non ha un file .clang-format
        extra = ["--query-driver=/usr/**/*g++*,/usr/**/*clang++*",
                 "--fallback-style={BasedOnStyle: LLVM, IndentWidth: 4, UseTab: Never, ColumnLimit: 100}"]
        cdb = os.path.join(root, self.build_dir())
        has_cdb = os.path.isfile(os.path.join(cdb, "compile_commands.json"))
        if has_cdb:
            extra.append(f"--compile-commands-dir={cdb}")
        init_opts = None
        if self.cfg.get("unused_vars", True):  # senza compile_commands.json: flag di ripiego con i warning giusti
            init_opts = {"fallbackFlags": ["-std=c++20"] + UNUSED_FLAGS}
        try:
            self.lsp = LspClient(self.cfg["clangd"], root, self.on_diag, extra, init_opts,
                                 on_apply=lambda edit: self.apply_workspace_edit(edit))
        except (FileNotFoundError, PermissionError):
            self.status.set("clangd non trovato: installalo con 'sudo apt install clangd'")
            return
        self.status.set(f"clangd attivo - {root} | build: {self.build_dir()} | {self.compiler_info()}"
                        + ("" if has_cdb or not self.root_dir else "  (premi F6 per configurare)"))
        for ed in self.editors.values():
            ed.lsp_open()

    def cdb_entries(self):
        """{file assoluto: (cartella di lavoro, argomenti)} da compile_commands.json (con cache)."""
        if not self.root_dir:
            return {}
        p = os.path.join(self.root_dir, self.build_dir(), "compile_commands.json")
        try:
            key = (p, os.path.getmtime(p))
        except OSError:
            return {}
        if self._cdb_cache and self._cdb_cache[0] == key:
            return self._cdb_cache[1]
        out = {}
        try:
            for e in json.loads(Path(p).read_text()):
                args = e.get("arguments") or shlex.split(e.get("command", ""))
                f = e.get("file", "")
                if not os.path.isabs(f):
                    f = os.path.join(e.get("directory", ""), f)
                if args:
                    out[str(Path(f).resolve())] = (e.get("directory", ""), args)
        except (OSError, ValueError, AttributeError):
            out = {}
        self._cdb_cache = (key, out)
        return out

    def unused_prepare(self, path):
        """Se l'opzione e' attiva, dice a clangd di compilare il file con i warning sulle variabili non usate
        (senza toccare il CMakeLists.txt ne' compile_commands.json). Per gli header usa i flag di un file vicino."""
        if not (self.lsp and self.cfg.get("unused_vars", True)):
            return
        ents = self.cdb_entries()
        if not ents:
            return
        if path in ents:
            wd, args = ents[path]
            cmd = [args[0]] + UNUSED_FLAGS + args[1:]
        elif path.lower().endswith(HEADER_EXT):
            d = os.path.dirname(path)
            src, (wd, args) = next(((s, v) for s, v in ents.items() if os.path.dirname(s) == d),
                                   next(iter(ents.items())))
            cmd, skip = [args[0]] + UNUSED_FLAGS, False
            for a in args[1:]:
                if skip:
                    skip = False
                elif a == "-o":
                    skip = True
                elif a != "-c" and os.path.normpath(os.path.join(wd, a)) != src:
                    cmd.append(a)
            cmd += ["-x", "c++-header", path]
        else:
            return
        self.lsp.notify("workspace/didChangeConfiguration", {"settings": {"compilationDatabaseChanges": {
            path: {"workingDirectory": wd, "compilationCommand": cmd}}}})

    def toggle_unused(self):
        self.cfg["unused_vars"] = self.unused_var.get()
        save_config(self.cfg)
        for ed in self.editors.values():  # aggiorna subito l'aspetto
            ed.set_diags(self.diags.get(ed.uri, []))
        self.start_lsp()  # riavvia clangd con (o senza) i warning aggiuntivi
        self.status.set("Variabili non usate: " + ("evidenziate" if self.cfg["unused_vars"] else "non evidenziate"))

    def toggle_fmt(self):
        self.cfg["format_on_save"] = self.fmt_var.get()
        save_config(self.cfg)
        self.status.set("Formattazione al salvataggio: " + ("attiva" if self.cfg["format_on_save"] else "disattiva"))

    def on_diag(self, params):
        uri = params["uri"]
        self.diags[uri] = params.get("diagnostics", [])
        for ed in self.editors.values():
            if ed.uri == uri:
                ed.set_diags(self.diags[uri])
        self.refresh_problems()

    def refresh_problems(self):
        self.prob.delete(0, "end")
        self.prob_items = []
        for uri, diags in self.diags.items():
            path = uri_to_path(uri)
            for d in diags:
                sev = d.get("severity", 1)
                if sev > 2:
                    continue
                l, c = d["range"]["start"]["line"] + 1, d["range"]["start"]["character"]
                msg = d.get("message", "").splitlines()[0]
                self.prob.insert("end", f"{os.path.basename(path)}:{l}:{c + 1} [{'E' if sev == 1 else 'W'}] {msg}")
                self.prob_items.append((path, l, c))

    def _prob_click(self, _e):
        sel = self.prob.curselection()
        if sel:
            self.goto(*self.prob_items[sel[0]])

    # --- modifiche dal server (rinomina, correzioni rapide)
    def apply_workspace_edit(self, edit, save_open=False):
        """Applica un WorkspaceEdit. Gli editor aperti vengono modificati in memoria (e salvati se save_open),
        gli altri file vengono riscritti su disco. Ritorna (file, modifiche)."""
        changes = {}
        for uri, eds in (edit.get("changes") or {}).items():
            changes.setdefault(uri_to_path(uri), []).extend(eds)
        for dc in edit.get("documentChanges") or []:
            if "edits" in dc:
                changes.setdefault(uri_to_path(dc["textDocument"]["uri"]), []).extend(dc["edits"])
        nfiles = nedits = 0
        for path, eds in changes.items():
            path = str(Path(path).resolve())
            ed = self.editors.get(path)
            try:
                if ed:
                    ed.apply_edits(eds)
                    if save_open:
                        ed.save()
                else:
                    txt, fmt = read_file(path)
                    write_text_file(path, apply_text_edits(txt, eds), fmt)
            except (OSError, ValueError) as e:
                self.status.set(f"Errore su {path}: {e}")
                continue
            nfiles += 1
            nedits += len(eds)
        return nfiles, nedits

    def rename_done(self, res):
        if not res:
            self.status.set("Rinomina non riuscita (clangd non ha trovato il simbolo)")
            return
        nf, ne = self.apply_workspace_edit(res, save_open=True)
        self.status.set(f"Rinominato: {ne} modifiche in {nf} file (salvati)")

    def run_code_action(self, act):
        if act.get("edit"):
            self.apply_workspace_edit(act["edit"])
        cmd = act.get("command")
        if cmd and self.lsp:
            c = cmd if isinstance(cmd, dict) else act  # CodeAction.command oppure il Command stesso
            self.lsp.request("workspace/executeCommand",
                             {"command": c.get("command"), "arguments": c.get("arguments", [])})

    # --- risultati di ricerca / riferimenti
    def show_locations(self, title, locs):
        """locs = [(percorso, riga (da 1), colonna (da 0), testo o None)]"""
        self.found.delete(0, "end")
        self.search_items = []
        cache = {}

        def text_of(path, line):
            ed = self.editors.get(str(Path(path).resolve()))
            if ed:
                return ed.text.get(f"{line}.0", f"{line}.end").strip()
            if path not in cache:
                try:
                    cache[path] = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
                except OSError:
                    cache[path] = []
            ls = cache[path]
            return ls[line - 1].strip() if 0 < line <= len(ls) else ""

        for path, line, col, txt in locs:
            rel = os.path.relpath(path, self.root_dir) if self.root_dir else path
            if txt is None:
                txt = text_of(path, line)
            self.found.insert("end", f"{rel}:{line}:{col + 1}   {txt}"[:300])
            self.search_items.append((path, line, col))
        self.bottom.select(self.search_frame)
        self.status.set(f"{title}: {len(locs)} risultati" + (" (troncati)" if len(locs) >= 3000 else ""))

    def show_refs(self, res):
        if not res:
            self.status.set("Nessun riferimento trovato")
            return
        locs = sorted(((uri_to_path(r["uri"]), r["range"]["start"]["line"] + 1,
                        r["range"]["start"]["character"], None) for r in res),
                      key=lambda x: (x[0], x[1], x[2]))
        self.show_locations("Riferimenti", locs)

    def _found_click(self, _e):
        sel = self.found.curselection()
        if sel and sel[0] < len(self.search_items):
            self.goto(*self.search_items[sel[0]])

    def focus_search(self):
        ed = self.current_editor()
        if ed:
            try:
                sel = ed.text.get("sel.first", "sel.last")
            except tk.TclError:
                sel = ""
            if sel and "\n" not in sel:
                self.search_var.set(sel)
        self.bottom.select(self.search_frame)
        self.search_ent.focus_set()
        self.search_ent.selection_range(0, "end")
        return "break"

    def project_search(self):
        pat = self.search_var.get()
        if not pat:
            return
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        use_re = self.search_re.get()
        if shutil.which("rg"):
            cmd = ["rg", "--line-number", "--column", "--no-heading", "--color", "never", "--smart-case",
                   "--max-columns", "300", "-g", "!build/", "-g", "!build-*/", "-g", "!.git/"]
            if not use_re:
                cmd.append("-F")
            cmd += ["--", pat, "."]
            rx = re.compile(r"^(.+?):(\d+):(?:(\d+):)?(.*)$")
            has_col = True
        else:  # ripiego se ripgrep non e' installato
            cmd = ["grep", "-rnI", "--exclude-dir=.git", "--exclude-dir=build", "--exclude-dir=build-*",
                   "-E" if use_re else "-F"]
            if pat == pat.lower():
                cmd.append("-i")
            cmd += ["--", pat, "."]
            rx = re.compile(r"^(.+?):(\d+):(.*)$")
            has_col = False
        self.status.set("Ricerca in corso..." + ("" if has_col else " (ripgrep non trovato: uso grep)"))
        root = self.root_dir

        def work():
            locs = []
            try:
                p = subprocess.Popen(cmd, cwd=root, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, text=True, errors="replace")
                for line in p.stdout:
                    m = rx.match(line.rstrip("\n"))
                    if not m:
                        continue
                    path = os.path.normpath(os.path.join(root, m.group(1)))
                    if has_col:
                        col, txt = int(m.group(3) or 1) - 1, m.group(4)
                    else:
                        col, txt = 0, m.group(3)
                    locs.append((path, int(m.group(2)), col, txt.strip()))
                    if len(locs) >= 3000:
                        p.kill()
                        break
                p.wait()
            except OSError as e:
                ui(self.status.set, f"Ricerca non riuscita: {e}")
                return
            ui(self.show_locations, "Cerca", locs)

        threading.Thread(target=work, daemon=True).start()

    # --- Struttura del file (textDocument/documentSymbol)
    def update_outline(self, ed=None):
        if not hasattr(self, "outline_frame"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.left_nb.select() != str(self.outline_frame):  # lavora solo se la scheda e' visibile
            return
        if not cur or not self.lsp:
            self.outline.delete(*self.outline.get_children())
            self._outline_pos, self._outline_sig = {}, None
            return
        self._outline_token += 1
        token, path = self._outline_token, cur.path
        self.lsp.request("textDocument/documentSymbol", {"textDocument": {"uri": cur.uri}},
                         lambda r: self._outline_fill(r, token, path))

    def _outline_fill(self, res, token, path):
        cur = self.current_editor()
        if token != self._outline_token or not cur or cur.path != path:
            return
        rows = []

        def walk(items, depth):
            for s in items:
                rng = s.get("selectionRange") or (s.get("location") or {}).get("range") or s.get("range")
                if not rng:
                    continue
                detail = (s.get("detail") or "")[:50]
                label = SYM_GLYPH.get(s.get("kind"), "· ") + s.get("name", "?") + (f"   {detail}" if detail else "")
                rows.append((depth, label, rng["start"]["line"] + 1, rng["start"]["character"]))
                walk(s.get("children") or [], depth + 1)

        walk(res or [], 0)
        sig = (path, tuple(rows))
        if sig == self._outline_sig:
            return
        self._outline_sig = sig
        y = self.outline.yview()[0]
        self.outline.delete(*self.outline.get_children())
        self._outline_pos = {}
        parents = {-1: ""}
        for depth, label, line, col in rows:
            iid = self.outline.insert(parents.get(depth - 1, ""), "end", text=label, open=True)
            parents[depth] = iid
            self._outline_pos[iid] = (line, col)
        self.outline.yview_moveto(y)

    def _outline_click(self, e):
        try:
            if "indicator" in self.outline.identify("element", e.x, e.y):
                return
        except tk.TclError:
            pass
        pos = self._outline_pos.get(self.outline.identify_row(e.y))
        cur = self.current_editor()
        if pos and cur:
            self.goto(cur.path, pos[0], pos[1])

    # --- Help (documentazione Javadoc/Doxygen del file aperto)
    def _help_tags(self):
        h = self.helpbox
        mono_b, sans_b = self.help_fonts
        h.tag_configure("h_title", font=sans_b, foreground="#ffffff", spacing3=4)
        h.tag_configure("h_dim", foreground="#858585")
        h.tag_configure("h_kind", foreground="#6a9955", spacing1=6)
        h.tag_configure("h_sig", font=mono_b, foreground="#dcdcaa", spacing3=3)
        h.tag_configure("h_label", font=sans_b, foreground="#4fc1ff", spacing1=4)
        h.tag_configure("h_name", font=mono_b, foreground="#9cdcfe")
        h.tag_configure("h_code", font=mono_b, foreground="#ce9178")

    def update_help(self, ed=None):
        if not hasattr(self, "helpbox"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        ed = cur
        h = self.helpbox
        same = getattr(self, "_help_path", None) == (ed.path if ed else None)
        self._help_path = ed.path if ed else None
        y = h.yview()[0] if same else 0
        h.configure(state="normal")
        for t in h.tag_names():
            if t.startswith("go"):
                h.tag_delete(t)
        h.delete("1.0", "end")
        if not ed:
            h.insert("end", "Nessun file aperto.", "h_dim")
        else:
            entries = parse_docs(ed.text.get("1.0", "end-1c"))
            h.insert("end", os.path.basename(ed.path) + "\n", "h_title")
            if not entries:
                h.insert("end", "Nessun commento di documentazione trovato.\n\n"
                                "Scrivi commenti Javadoc/Doxygen sopra funzioni, classi e membri:\n\n", "h_dim")
                h.insert("end", "/**\n * Somma due interi.\n * @param a primo addendo\n"
                                " * @param b secondo addendo\n * @return la somma\n */\n"
                                "int somma(int a, int b);\n", "h_code")
            else:
                h.insert("end", f"{len(entries)} voci documentate - doppio click per andare al codice\n", "h_dim")
                for e in entries:
                    self._help_entry(e)
        h.configure(state="disabled")
        h.yview_moveto(y)

    def _help_entry(self, e):
        h = self.helpbox
        start = h.index("end-1c")
        h.insert("end", f"{KIND_LABELS[e['kind']]}  ·  riga {e['goline']}\n", "h_kind")
        if e["decl"]:
            h.insert("end", e["decl"] + "\n", "h_sig")
        tags = e["tags"]
        brief = " ".join(t[1] for t in tags if t[0] == "brief")
        details = " ".join(t[1] for t in tags if t[0] == "details")
        text = "\n\n".join(x for x in (brief, e["desc"], details) if x)
        if text:
            h.insert("end", text + "\n")
        params = [t[1] for t in tags if t[0] == "param"]
        if params:
            h.insert("end", "Parametri\n", "h_label")
            for body in params:
                name, _, rest = body.partition(" ")
                h.insert("end", "  " + name, "h_name")
                h.insert("end", "  " + rest.strip() + "\n")
        for name, body in tags:
            if name in DOC_HIDDEN:
                continue
            h.insert("end", DOC_LABELS.get(name, name.capitalize()) + "\n", "h_label")
            h.insert("end", "  " + body + "\n")
        h.tag_add(f"go{e['goline']}", start, "end-1c")
        h.insert("end", "─" * 36 + "\n", "h_dim")

    def _help_click(self, _e):
        ed = self.current_editor()
        for t in self.helpbox.tag_names("current"):
            if ed and t.startswith("go") and t[2:].isdigit():
                self.goto(ed.path, int(t[2:]), 0)
                return

    # --- zoom
    def bind_zoom(self, w):
        for ev in ("<Control-MouseWheel>", "<Control-Button-4>", "<Control-Button-5>"):
            w.bind(ev, self._zoom_wheel)  # "break": niente scroll mentre si zooma

    def _zoom_target(self, w):
        while w is not None:
            if isinstance(w, Editor):
                return "editor"
            sec = self.zoom_widgets.get(str(w))
            if sec:
                return sec
            w = getattr(w, "master", None)
        return None

    def _zoom_wheel(self, e):
        sec = self._zoom_target(e.widget)
        if sec:
            num = e.num if isinstance(e.num, int) else 0
            up = num == 4 or (num == 0 and e.delta > 0)
            self.zoom_step(sec, 1 if up else -1)
        return "break"

    def _zoom_key(self, d):
        try:
            sec = self._zoom_target(self.focus_get())
        except KeyError:
            sec = None
        if sec:
            self.zoom_step(sec, d)
            return "break"

    def zoom_step(self, sec, d):
        n = DEFAULT_ZOOM[sec] if d == 0 else self.zoom[sec] + d
        n = max(6, min(40, n))
        self.zoom[sec] = n
        self.fonts[sec].configure(size=n)  # l'oggetto Font aggiorna subito tutti i widget che lo usano
        if sec == "tree":
            self._tree_style()
        elif sec == "editor":
            self.after_idle(lambda: [ed.update_lines() for ed in self.editors.values()])
        elif sec == "help":
            for f in self.help_fonts:
                f.configure(size=n)
        elif sec == "diagram":
            self.diagram_canvas.update()  # il canvas si ridisegna con la nuova font
        self.status.set(f"Zoom {ZOOM_NAMES[sec]}: {n} pt   (Ctrl+rotella, Ctrl+0 = reset)")
        self.cfg["zoom"] = dict(self.zoom)
        if self._zoom_save:
            self.after_cancel(self._zoom_save)
        self._zoom_save = self.after(600, lambda: save_config(self.cfg))

    def _tree_style(self):
        f = self.fonts["tree"]
        ttk.Style(self).configure("Treeview", font=f, rowheight=f.metrics("linespace") + 4)

    def compiler_key(self):
        k = self.cfg.get("compiler", "auto")
        return k if k in COMPILERS else "auto"

    def san_key(self):
        k = self.cfg.get("sanitizer", "none")
        return k if k in SANITIZERS else "none"

    def build_dir(self):  # una cartella per compilatore e per sanitizer (i flag non si mescolano)
        return COMPILERS[self.compiler_key()][1] + SANITIZERS[self.san_key()][1]

    def run_env(self, debug=False):
        """Ambiente dei programmi lanciati (con i sanitizer attivi: leak check spento sotto debugger)."""
        env = dict(os.environ)
        if self.san_key() != "none":
            env.setdefault("UBSAN_OPTIONS", "print_stacktrace=1")
            if debug:
                env.setdefault("ASAN_OPTIONS", "detect_leaks=0")
        return env

    def _reconfigure_after_option(self, what):
        self.refresh_targets()
        self.start_lsp()
        if self.root_dir:
            self.status.set(f"{what}: riconfigurazione di CMake...")
            self.cmake_configure()

    def set_sanitizer(self):
        self.cfg["sanitizer"] = self.san_var.get()
        save_config(self.cfg)
        self._reconfigure_after_option("Sanitizer " + SANITIZERS[self.san_key()][0])

    def set_build_type(self):
        self.cfg["build_type"] = self.type_var.get()
        save_config(self.cfg)
        self._reconfigure_after_option("Tipo di build " + self.type_var.get())

    def debug_needs_symbols(self):
        """True se ha avviato una riconfigurazione (progetto senza simboli di debug e l'utente ha accettato)."""
        try:
            txt = Path(self.root_dir, self.build_dir(), "CMakeCache.txt").read_text(errors="replace")
        except OSError:
            return False
        m = re.search(r"^CMAKE_BUILD_TYPE:\w+=(\w*)", txt, re.M)
        bt = m.group(1) if m else ""
        if bt in ("Debug", "RelWithDebInfo"):
            return False
        if not messagebox.askyesno(
                "CppIDE", f"Il progetto e' configurato come '{bt or 'senza tipo'}', senza simboli di debug: "
                          "i breakpoint non funzionerebbero.\n\nRiconfigurare in modalita' Debug?", parent=self):
            return False
        self.cfg["build_type"] = "Debug"
        self.type_var.set("Debug")
        save_config(self.cfg)
        cmd = self.configure_cmd()
        if cmd:
            self.run_cmds([cmd], restart_lsp=True,
                          then=lambda: (self.refresh_targets(), self.run_target(False, True)))
        return True

    def compiler_info(self):
        k = self.compiler_key()
        if k == "auto":
            return "compilatore predefinito di CMake"
        try:
            out = subprocess.run([k, "--version"], capture_output=True, text=True, timeout=5).stdout
            return out.splitlines()[0]
        except Exception:
            return k

    def set_compiler(self):
        self.cfg["compiler"] = self.compiler_var.get()
        save_config(self.cfg)
        self.refresh_targets()
        self.start_lsp()  # ricarica clangd con la cartella di build del nuovo compilatore

    # --- build ed esecuzione
    def ensure_api_query(self):
        """Chiede a CMake il 'codemodel' (file API): serve per conoscere i target eseguibili."""
        try:
            q = Path(self.root_dir, self.build_dir(), ".cmake", "api", "v1", "query")
            q.mkdir(parents=True, exist_ok=True)
            (q / "codemodel-v2").touch()
        except OSError:
            pass

    def exe_targets(self):
        """{nome target: percorso eseguibile} letti dalla risposta del file API di CMake."""
        if not self.root_dir:
            return {}
        bd = os.path.join(self.root_dir, self.build_dir())
        rd = os.path.join(bd, ".cmake", "api", "v1", "reply")
        try:
            idxs = sorted(f for f in os.listdir(rd) if f.startswith("index-") and f.endswith(".json"))
            if not idxs:
                return {}
            index = json.loads(Path(rd, idxs[-1]).read_text())
            cm = next(o for o in index["objects"] if o["kind"] == "codemodel")
            model = json.loads(Path(rd, cm["jsonFile"]).read_text())
            out = {}
            for tg in model["configurations"][0]["targets"]:
                info = json.loads(Path(rd, tg["jsonFile"]).read_text())
                if info.get("type") == "EXECUTABLE" and info.get("artifacts"):
                    out[info["name"]] = os.path.normpath(os.path.join(bd, info["artifacts"][0]["path"]))
            return out
        except (OSError, ValueError, KeyError, StopIteration, IndexError):
            return {}

    def refresh_targets(self):
        names = sorted(self.exe_targets())
        self.target_box["values"] = names
        if self.target_var.get() not in names:
            self.target_var.set(names[0] if names else "")

    def configure_cmd(self):
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return None
        cmd = ["cmake", "-S", ".", "-B", self.build_dir(), "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON"]
        k = self.compiler_key()
        if k != "auto":
            cxx = shutil.which(k)
            if not cxx:
                self.status.set(f"{k} non trovato nel PATH")
                return None
            cmd.append(f"-DCMAKE_CXX_COMPILER={cxx}")
            cc = shutil.which(COMPILERS[k][2] or "")
            if cc:
                cmd.append(f"-DCMAKE_C_COMPILER={cc}")
        bt = self.cfg.get("build_type", "Debug")
        cmd.append(f"-DCMAKE_BUILD_TYPE={bt}")
        san = SANITIZERS[self.san_key()][2]
        if san:
            fl = f"-fsanitize={san} -fno-omit-frame-pointer" + (" -g" if bt == "Release" else "")
            cmd += [f"-DCMAKE_C_FLAGS={fl}", f"-DCMAKE_CXX_FLAGS={fl}",
                    f"-DCMAKE_EXE_LINKER_FLAGS=-fsanitize={san}", f"-DCMAKE_SHARED_LINKER_FLAGS=-fsanitize={san}"]
        self.ensure_api_query()
        return cmd

    def cmake_configure(self):
        cmd = self.configure_cmd()
        if cmd:
            self.run_cmds([cmd], restart_lsp=True, then=self.refresh_targets)

    def cmake_build(self):
        self.save_all()
        self.run_cmds([["cmake", "--build", self.build_dir(), "-j", str(os.cpu_count() or 2)]])

    def run_target(self, retry=True, debug=False):
        """Compila il target scelto e lo lancia (o lo avvia sotto debugger), mostrando l'output."""
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        if debug and self.dbg:
            return self.dbg_cmd("continue")
        targets = self.exe_targets()
        name = self.target_var.get()
        if name not in targets:
            if retry:  # nessun target noto: configura una volta e riprova
                cmd = self.configure_cmd()
                if cmd:
                    self.run_cmds([cmd], restart_lsp=True,
                                  then=lambda: (self.refresh_targets(), self.run_target(False, debug)))
            else:
                self.status.set("Nessun target eseguibile trovato (serve un add_executable nel CMakeLists.txt)")
            return
        if debug and self.debug_needs_symbols():
            return
        try:
            args = shlex.split(self.args_var.get())
        except ValueError as e:
            self.status.set(f"Argomenti non validi: {e}")
            return
        self.save_all()
        self.cfg.setdefault("run_cfg", {})[self.root_dir] = {"target": name, "args": self.args_var.get()}
        save_config(self.cfg)
        exe = targets[name]
        build = ["cmake", "--build", self.build_dir(), "--target", name, "-j", str(os.cpu_count() or 2)]
        if debug:
            self.run_cmds([build], then=lambda: self.dbg_launch(exe, args, os.path.dirname(exe)))
            return
        # output a righe anche se il programma e' su pipe; stdbuf usa LD_PRELOAD, che ASan/TSan non tollerano
        pre = ["stdbuf", "-oL"] if shutil.which("stdbuf") and self.san_key() == "none" else []
        self.run_cmds([build], run=(pre + [exe] + args, os.path.dirname(exe)))

    def stop_job(self):
        if self.dbg:
            self.dbg_stop()
            return
        p = self.job
        if p is None or p is True:
            return
        self.job_stopped = True
        try:
            os.killpg(os.getpgid(p.pid), signal.SIGTERM)
        except (OSError, ProcessLookupError):
            try:
                p.terminate()
            except OSError:
                pass

    def run_cmds(self, cmds, restart_lsp=False, then=None, run=None):
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        if self.job is not None:
            self.status.set("Un'operazione e' gia' in corso (Shift+F5 per fermarla)")
            return
        self.bottom.select(self.out_frame)
        self.out.delete("1.0", "end")
        steps = [(c, self.root_dir, False) for c in cmds] + ([(run[0], run[1], True)] if run else [])
        self.job, self.job_stopped = True, False

        def work():
            ok = True
            for cmd, cwd, is_run in steps:
                ui(self.out_write, "$ " + " ".join(shlex.quote(c) for c in cmd) + "\n")
                try:
                    p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT, start_new_session=True,
                                         env=self.run_env() if is_run else None)
                except OSError as e:
                    ui(self.out_write, f"impossibile avviare {cmd[0]}: {e}\n")
                    ok = False
                    break
                self.job = p
                dec = codecs.getincrementaldecoder("utf-8")(errors="replace")
                fd = p.stdout.fileno()
                while True:  # lettura a blocchi: si vedono anche i prompt senza a-capo
                    chunk = os.read(fd, 4096)
                    if not chunk:
                        break
                    ui(self.out_write, dec.decode(chunk))
                rc = p.wait()
                if self.job_stopped:
                    ui(self.out_write, "[interrotto]\n")
                    ok = False
                    break
                if is_run:
                    ui(self.out_write, f"[processo terminato con codice {rc}]\n")
                elif rc != 0:
                    ui(self.out_write, f"[uscita con codice {rc}]\n")
                    ok = False
                    break
            if ok and not run:
                ui(self.out_write, "[ok]\n")
            ui(self._job_done, ok, restart_lsp, then)

        threading.Thread(target=work, daemon=True).start()

    def _job_done(self, ok, restart_lsp, then):
        self.job = None
        if ok:
            if restart_lsp:
                self.start_lsp()
            if then:
                then()

    def out_write(self, text):
        for ln in text.splitlines(keepends=True):
            start = self.out.index("end-1c")
            self.out.insert("end", ln)
            if ERR_RX.search(ln):
                self.out.tag_add("err", start, "end-1c")
        self.out.see("end")

    def _out_click(self, _e):
        line = self.out.get("current linestart", "current lineend")
        # prima i percorsi assoluti (anche dentro le tracce dei sanitizer), poi quelli relativi
        m = re.search(r"(/[^\s:()]+\.\w+):(\d+)(?::(\d+))?", line) or re.match(r"(.+?):(\d+):(?:(\d+):)?", line)
        if not m or not self.root_dir:
            return
        p = m.group(1)
        cands = [p] if os.path.isabs(p) else [os.path.join(self.root_dir, self.build_dir(), p),
                                              os.path.join(self.root_dir, p)]
        for c in cands:
            c = os.path.normpath(c)
            if os.path.isfile(c):
                self.goto(c, int(m.group(2)), int(m.group(3) or 1) - 1)
                return

    # --- AI
    def chat_write(self, text, tag=None):
        self.chat.configure(state="normal")
        self.chat.insert("end", text, tag or ())
        self.chat.see("end")
        self.chat.configure(state="disabled")

    def ai_reset(self):
        self.history = [{"role": "system", "content": SYSTEM_PROMPT}]
        self.chat.configure(state="normal")
        self.chat.delete("1.0", "end")
        self.chat.configure(state="disabled")

    def ai_send(self):
        q = self.inp.get("1.0", "end").strip()
        if not q or self.ai_busy:
            return
        self.inp.delete("1.0", "end")
        content = q
        ed = self.current_editor()
        if self.use_ctx.get() and ed:
            try:
                sel = ed.text.get("sel.first", "sel.last")
            except tk.TclError:
                sel = ""
            code = sel or ed.text.get("1.0", "end-1c")
            content += (f"\n\n{'Selezione' if sel else 'File'}: {os.path.basename(ed.path)}"
                        f"\n```cpp\n{code[:12000]}\n```")
            errs = [f"riga {d['range']['start']['line'] + 1}: {d.get('message', '')}"
                    for d in self.diags.get(ed.uri, []) if d.get("severity", 1) <= 2][:10]
            if errs:
                content += "\n\nDiagnostica del compilatore:\n" + "\n".join(errs)
        self.history.append({"role": "user", "content": content})
        self.chat_write(f"\nTu: {q}\n", "you")
        self.chat_write("\nAI: ")
        self.ai_busy = True
        self._ai_stream(list(self.history))

    def _ai_stream(self, messages):
        cfg = self.cfg
        url = cfg["base_url"].rstrip("/") + "/chat/completions"
        headers = {"Content-Type": "application/json"}
        if cfg["api_key"]:
            headers["Authorization"] = "Bearer " + cfg["api_key"]
        body = json.dumps({"model": cfg["model"], "messages": messages,
                           "stream": True, "temperature": 0.2}).encode()

        def work():
            full = []
            try:
                with urllib.request.urlopen(urllib.request.Request(url, body, headers), timeout=300) as r:
                    for raw in r:
                        line = raw.decode("utf-8", "replace").strip()
                        if not line.startswith("data:"):
                            continue
                        data = line[5:].strip()
                        if data == "[DONE]":
                            break
                        try:
                            delta = json.loads(data)["choices"][0]["delta"].get("content") or ""
                        except (KeyError, IndexError, ValueError):
                            continue
                        if delta:
                            full.append(delta)
                            ui(self.chat_write, delta)
            except Exception as e:
                ui(self.chat_write, f"\n[errore: {e}]")
            ui(self._ai_done, "".join(full))

        threading.Thread(target=work, daemon=True).start()

    def _ai_done(self, text):
        self.ai_busy = False
        if text:
            self.history.append({"role": "assistant", "content": text})
        self.chat_write("\n")

    def ai_insert(self):
        ed = self.current_editor()
        last = next((m["content"] for m in reversed(self.history) if m["role"] == "assistant"), "")
        blocks = re.findall(r"```[\w+#-]*\n(.*?)```", last, re.S)
        if ed and blocks:
            ed.text.insert("insert", blocks[-1])

    def settings(self):
        for key, label in (("base_url", "URL base API (con /v1), es. http://localhost:1234/v1"),
                           ("model", "Nome modello"),
                           ("api_key", "API key (vuota se non serve)"),
                           ("clangd", "Comando clangd")):
            v = simpledialog.askstring("Impostazioni", label, initialvalue=self.cfg[key], parent=self)
            if v is None:
                return
            self.cfg[key] = v.strip()
        save_config(self.cfg)
        self.start_lsp()

    def on_close(self):
        dirty = [e for e in self.editors.values() if e.dirty]
        if dirty:
            if not messagebox.askyesno("CppIDE", "Ci sono modifiche non salvate. Uscire?\n\n"
                                       "Ne resta una copia: all'avvio successivo potrai ripristinarle.",
                                       parent=self):
                return
            for e in dirty:
                recovery_write(e.path, e.text.get("1.0", "end-1c"))
        self.save_session()
        self.dbg_shutdown()
        self.term_shutdown()
        self.asm_shutdown()
        self.diagram_shutdown()
        if self.job not in (None, True):
            self.stop_job()
        if self.lsp:
            self.lsp.stop()
        save_config(self.cfg)
        self.destroy()


if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 and os.path.isdir(sys.argv[1]) else None
    App(arg).mainloop()  # senza argomento riapre l'ultimo progetto