"""
Editor widget for the Tk backend of CppIDE. Split from UI/tk/app.py (class Editor): line numbers, gutter breakpoints, syntax highlighting, find/replace, auto-close of brackets/quotes, auto-indent, matching bracket, LSP completion, signature help, quickfixes, formatting, go-to-definition, hover tooltip, comment/uncomment.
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
from .core import CLOSERS, COLORS, FileFmt, OPENERS, PAIRS, RULES, RULE_RX, ec_indent_unit, ec_prepare_save, editorconfig, encode_text, fold_regions, is_unused_diag, make_idx, md_to_text, recovery_drop, uri_to_path, write_atomic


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
