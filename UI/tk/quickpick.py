"""
Quick search (Ctrl+P file, Ctrl+T symbols) for the Tk backend of CppIDE. Split from UI/tk/app.py.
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
