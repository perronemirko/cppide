"""
Mixin integrated terminal for the Tk backend of CppIDE. Split from UI/tk/app.py (TermMixin). Shell on a pty with a small ANSI emulation (not a full emulator).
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
from .core import ui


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
