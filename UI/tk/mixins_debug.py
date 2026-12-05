"""
Mixin debugger (DAP) for the Tk backend of CppIDE. Split from UI/tk/app.py (DebugMixin): breakpoints, step over/into/out, stack, variables, expression evaluation, value tooltips.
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
from .core import save_config
from .lsp_client import DapClient, find_dap_adapter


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
