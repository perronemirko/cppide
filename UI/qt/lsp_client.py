"""Client LSP e DAP per la UI Qt di CppIDE.

Portati da UI/tk/app.py: stessa cornice JSON-RPC su stdio (Content-Length + JSON).
I callback arrivano nel thread Qt tramite core.ui() (Qt non e' thread-safe).
"""
import glob
import json
import os
import re
import shlex
import shutil
import subprocess
import threading

from . import core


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
        params = {"processId": os.getpid(), "rootUri": core.Path(root).as_uri(), "capabilities": caps}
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
                    core.ui(self.on_apply, (msg.get("params") or {}).get("edit") or {})
                    self._send({"jsonrpc": "2.0", "id": msg["id"], "result": {"applied": True}})
                else:  # altre richieste: rispondiamo "null"
                    self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            elif msg["method"] == "textDocument/publishDiagnostics":
                core.ui(self.on_diag, msg["params"])
        elif "id" in msg:
            cb = self.pending.pop(msg["id"], None)
            if cb:
                core.ui(cb, msg.get("result"))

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
    """Stessa cornice di LSP (Content-Length + JSON). Callback e eventi arrivano nel thread Qt via core.ui()."""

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
                    core.ui(self.on_exit, self)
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
            core.ui(self.on_log, raw.decode("utf-8", "replace"))

    def _dispatch(self, msg):
        kind = msg.get("type")
        if kind == "event":
            core.ui(self.on_event, self, msg.get("event"), msg.get("body") or {})
        elif kind == "response":
            cb = self.pending.pop(msg.get("request_seq"), None)
            if cb:
                core.ui(cb, bool(msg.get("success")), msg.get("body") or {}, msg.get("message") or "")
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
