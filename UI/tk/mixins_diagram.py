"""
Mixin for the visual diagram of C++ functions for the Tk backend of CppIDE. Split from UI/tk/app.py (DiagramMixin).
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
from .core import md_to_text, save_config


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
