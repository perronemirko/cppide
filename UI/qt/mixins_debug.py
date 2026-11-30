"""Mixin debugger (DAP) per la UI Qt di CppIDE. Portato da UI/tk/app.py (DebugMixin)."""
import os

from PySide6.QtCore import Qt
from PySide6.QtWidgets import QAbstractItemView, QHBoxLayout, QHeaderView, QLabel, QLineEdit, \
    QListWidget, QMessageBox, QSplitter, QTextEdit, QTreeWidget, QTreeWidgetItem, QVBoxLayout, QWidget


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

    def _build_debug(self):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(2, 2, 2, 2)
        pw = QSplitter(Qt.Horizontal)
        sf = QWidget()
        sv = QVBoxLayout(sf)
        sv.setContentsMargins(0, 0, 0, 0)
        sv.addWidget(QLabel("Stack"))
        self.dbg_stack = QListWidget()
        self.dbg_stack.setFont(self.fonts["problems"])
        self.dbg_stack.itemSelectionChanged.connect(self._dbg_pick_frame)
        sv.addWidget(self.dbg_stack, 1)
        pw.addWidget(sf)
        vf = QWidget()
        vv = QVBoxLayout(vf)
        vv.setContentsMargins(0, 0, 0, 0)
        vv.addWidget(QLabel("Variabili"))
        self.dbg_vars = QTreeWidget()
        self.dbg_vars.setHeaderLabels(("Nome", "Valore", "Tipo"))
        self.dbg_vars.setColumnWidth(0, 160)
        self.dbg_vars.setColumnWidth(1, 260)
        self.dbg_vars.setColumnWidth(2, 120)
        self.dbg_vars.header().setSectionResizeMode(1, QHeaderView.Stretch)
        self.dbg_vars.setRootIsDecorated(True)
        self.dbg_vars.itemExpanded.connect(self._dbg_var_open)
        vv.addWidget(self.dbg_vars, 1)
        pw.addWidget(vf)
        cf = QWidget()
        cv = QVBoxLayout(cf)
        cv.setContentsMargins(0, 0, 0, 0)
        cv.addWidget(QLabel("Valuta espressione (Invio)"))
        self.dbg_con = QTextEdit()
        self.dbg_con.setFont(self.fonts["output"])
        self.dbg_con.setMaximumHeight(140)
        self.dbg_expr = QLineEdit()
        self.dbg_expr.returnPressed.connect(self._dbg_repl)
        cv.addWidget(self.dbg_con, 1)
        cv.addWidget(self.dbg_expr)
        pw.addWidget(cf)
        v.addWidget(pw, 1)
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
            ed.bp_lines_set.clear()
            ed.gutter.update()
        self.cfg["breakpoints"] = {}
        if self.dbg_ready:
            for p in list(self._bp_sent):
                self.dbg_send_bps(p)
        self.status.set("Breakpoint rimossi")

    # --- avvio e fine sessione
    def dbg_launch(self, exe, args, cwd):
        from .lsp_client import DapClient, find_dap_adapter
        if self.dbg:
            self.status.set("Debug gia' in corso (Shift+F5 per fermarlo)")
            return
        argv, kind = find_dap_adapter(self.cfg.get("debug_adapter", "auto"))
        if not argv:
            QMessageBox.critical(self, "CppIDE", kind)
            return
        try:
            client = DapClient(argv, cwd, self._dbg_event, self._dbg_exit, self._dbg_log,
                               env=self.run_env(debug=True))
        except OSError as e:
            QMessageBox.critical(self, "CppIDE", f"Impossibile avviare {argv[0]}: {e}")
            return
        self.dbg, self.dbg_kind, self.dbg_state = client, kind, "starting"
        self.dbg_ready, self.dbg_exit_code, self._dbg_stopped_once = False, None, False
        self._bp_sent = {}
        self.dbg_stack.clear()
        self.dbg_vars.clear()
        self.bottom.setCurrentWidget(self.debug_frame)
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
        self.dbg_stack.clear()
        self.dbg_vars.clear()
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
            self.bottom.setCurrentWidget(self.debug_frame)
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
            self.dbg_stack.clear()
            pick = None
            from . import core as _c
            _c.keep_none(len(self.dbg_frames))  # bilanciare the leaked DECREF of None by addItem (PySide6 bug)
            for i, fr in enumerate(self.dbg_frames):
                src = (fr.get("source") or {}).get("path", "")
                where = f"   {os.path.basename(src)}:{fr.get('line', '')}" if src else ""
                self.dbg_stack.addItem(f"#{i}  {fr.get('name', '?')}{where}")
                if pick is None and src and os.path.isfile(src):
                    pick = i  # il primo frame con sorgente (salta libc, ecc.)
            if pick is None and self.dbg_frames:
                pick = 0
            if pick is not None:
                self.dbg_stack.setCurrentRow(pick)
                self._dbg_select(pick, tok)

        self.dbg.request("stackTrace", {"threadId": tid, "startFrame": 0, "levels": 50}, cb)

    def _dbg_pick_frame(self):
        if self.dbg_state == "stopped" and self.dbg_stack.currentRow() >= 0:
            self._dbg_select(self.dbg_stack.currentRow(), self._dbg_tok)

    def _dbg_select(self, i, tok):
        fr = self.dbg_frames[i]
        self.dbg_frame = fr.get("id")
        src = (fr.get("source") or {}).get("path", "")
        line = fr.get("line") or 1
        self.dbg_clear_pc()
        if src and os.path.isfile(src):
            self.goto(src, line, 0, record=False)
            ed = self.editors.get(str(self._resolve(src)))
            if ed:
                ed.set_pc(line)
        self.dbg.request("scopes", {"frameId": self.dbg_frame}, lambda ok, b, _m: self._dbg_scopes(ok, b, tok))

    def dbg_clear_pc(self):
        for ed in self.editors.values():
            ed.clear_pc()

    def _dbg_scopes(self, ok, body, tok):
        if tok != self._dbg_tok or not ok or not self.dbg:
            return
        self.dbg_vars.clear()
        self._var_refs = {}
        for n, sc in enumerate(body.get("scopes", [])):
            iid = QTreeWidgetItem(self.dbg_vars, [sc.get("name", "?"), "", ""])
            ref = sc.get("variablesReference", 0)
            if not ref:
                continue
            self._var_refs[id(iid)] = (ref, iid)
            QTreeWidgetItem(iid, ["…"])
            if n == 0:  # il primo scope (variabili locali) si apre da solo
                iid.setExpanded(True)
                self._dbg_expand(iid)

    def _dbg_expand(self, item):
        ref = None
        for k, v in list(self._var_refs.items()):
            if v[1] is item:
                ref = v[0]
                break
        if not ref or not self.dbg:
            return
        tok = self._dbg_tok

        def cb(ok, body, msg):
            if tok != self._dbg_tok:
                return
            for i in range(item.childCount()):
                child = item.takeChild(i)
                del child
            if not ok:
                QTreeWidgetItem(item, ["(errore)", msg, ""])
                return
            for v in body.get("variables", []):
                val = str(v.get("value", "")).replace("\n", " ")[:300]
                k = QTreeWidgetItem(item, [v.get("name", "?"), val, v.get("type", "")])
                r = v.get("variablesReference", 0)
                if r:
                    self._var_refs[id(k)] = (r, k)
                    QTreeWidgetItem(k, ["…"])

        self.dbg.request("variables", {"variablesReference": ref}, cb)

    def _dbg_var_open(self, item):
        kids = [item.child(i) for i in range(item.childCount())]
        if len(kids) == 1 and (kids[0].text(0) or "") == "…":
            self._dbg_expand(item)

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
        from PySide6.QtGui import QTextCursor
        c = self.dbg_con.textCursor()
        c.movePosition(QTextCursor.End)
        c.insertText(text)
        self.dbg_con.setTextCursor(c)

    def _dbg_repl(self):
        expr = self.dbg_expr.text().strip()
        if not expr:
            return
        self.dbg_expr.clear()
        self._con_write(f"> {expr}\n")
        if not self.dbg_can_eval():
            self._con_write("(il programma deve essere fermo su un breakpoint)\n")
            return
        self.dbg_eval(expr, "repl", lambda val, msg: self._con_write(
            (val if val is not None else f"errore: {msg}") + "\n"))

    def set_adapter(self):
        self.cfg["debug_adapter"] = str(self.adapter_var.currentData())
        from . import core
        core.save_config(self.cfg)
        self.status.set(f"Adattatore di debug: {self.adapter_var.itemText(self.adapter_var.currentIndex())}")
