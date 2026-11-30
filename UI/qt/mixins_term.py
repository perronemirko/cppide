"""Mixin terminale integrato per la UI Qt di CppIDE. Portato da UI/tk/app.py (TermMixin).

Shell su pty con una piccola emulazione ANSI (non e' un emulatore completo:
niente programmi a schermo intero come vim o top).
"""
import codecs
import fcntl
import os
import signal
import struct
import subprocess
import termios
import threading

from PySide6.QtCore import Qt
from PySide6.QtGui import QPalette, QColor, QTextCharFormat, QTextCursor
from PySide6.QtWidgets import QApplication, QTextEdit, QVBoxLayout, QWidget

from . import core


class TermMixin:
    def term_init(self):
        self.term_proc = None
        self.term_master = None
        self._term_rest = ""
        self._term_fg = None
        self._term_state = {"row": 0, "col": 0}

    def _build_term(self):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(0, 0, 0, 0)
        self.term = QTextEdit()
        t = self.term
        t.setFont(self.fonts["output"])
        pal = t.palette()
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        t.setPalette(pal)
        v.addWidget(t, 1)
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
            self.term.append(f"[impossibile avviare {shell}: {e}]")
            return
        os.close(slave)
        self.term_proc, self.term_master = proc, master
        self._term_rest, self._term_fg = "", None

        def reader():
            dec = codecs.getincrementaldecoder("utf-8")(errors="replace")
            while True:
                try:
                    data = os.read(master, 4096)
                except OSError:
                    break
                if not data:
                    break
                core.ui(self.term_feed, dec.decode(data))
            core.ui(self._term_dead, proc, master)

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
        self.term.clear()
        self._term_rest, self._term_fg = "", None
        self._term_state = {"row": 0, "col": 0}
        self.term_start()

    def term_shutdown(self):
        p, self.term_proc = self.term_proc, None
        if p:
            try:
                os.killpg(os.getpgid(p.pid), signal.SIGHUP)
            except OSError:
                pass

    def term_focus(self):
        self.bottom.setCurrentWidget(self.term_frame)
        self.term_start()
        self.term.setFocus()

    def term_send(self, s):
        if self.term_master is None:
            return
        try:
            os.write(self.term_master, s.encode("utf-8", "replace"))
        except OSError:
            pass

    # --- tastiera (event filter sul widget terminale)
    def _term_key(self, e):
        if e.type() != Qt.Keyboard:
            return False
        key, mods = e.key(), e.modifiers()
        ctrl, shift, alt = bool(mods & Qt.ControlModifier), bool(mods & Qt.ShiftModifier), \
            bool(mods & Qt.AltModifier)
        ch = e.text()
        if self.term_proc is None:
            if key in (Qt.Key_Return, Qt.Key_Enter):
                self.term_restart()
            return True
        # Ctrl+Shift+C copia / Ctrl+Shift+V incolla (come nei terminali)
        if ctrl and shift and key == Qt.Key_C:
            QApplication.clipboard().setText(self.term.textCursor().selectedText())
            return True
        if ctrl and shift and key == Qt.Key_V:
            self.term_send(QApplication.clipboard().text())
            return True
        # i tasti funzione restano ai comandi dell'IDE
        if Qt.Key_F1 <= key <= Qt.Key_F35:
            return False
        s = None
        if key == Qt.Key_Up:
            s = "\x1b[A"
        elif key == Qt.Key_Down:
            s = "\x1b[B"
        elif key == Qt.Key_Right:
            s = "\x1b[C"
        elif key == Qt.Key_Left:
            s = "\x1b[D"
        elif key == Qt.Key_Home:
            s = "\x1b[H"
        elif key == Qt.Key_End:
            s = "\x1b[F"
        elif key == Qt.Key_Delete:
            s = "\x1b[3~"
        elif key == Qt.Key_PageUp:
            s = "\x1b[5~"
        elif key == Qt.Key_PageDown:
            s = "\x1b[6~"
        elif key in (Qt.Key_Return, Qt.Key_Enter):
            s = "\r"
        elif key == Qt.Key_Backspace:
            s = "\x7f"
        elif key == Qt.Key_Tab:
            s = "\t"
        elif key == Qt.Key_Escape:
            s = "\x1b"
        if s is None and ch and len(ch) == 1 and (ch.isprintable() or ord(ch) < 32):
            s = ch
        if s:
            self.term_send(("\x1b" + s) if alt and len(s) == 1 else s)
        return True

    # --- emulazione dell'uscita (modello a righe con cursori logici)
    def term_feed(self, data):
        s, self._term_rest = self._term_rest + data, ""
        t = self.term
        st = self._term_state
        i, n = 0, len(s)
        while i < n:
            m = core.TERM_TOK.match(s, i)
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
                st["col"] = 0
            elif tok[0] == "\n":
                st["row"] += 1
                st["col"] = 0
            elif tok[0] == "\b":
                st["col"] = max(0, st["col"] - 1)
            elif tok[0] == "\t":
                st["col"] = (st["col"] // 8 + 1) * 8
            elif tok[0] >= " " and tok[0] != "\x7f":
                self._term_write(tok, st)
        # limita la lunghezza del buffer
        doc = t.document()
        if doc.blockCount() > 4000:
            c2 = QTextCursor(doc)
            b = doc.begin()
            for _ in range(1000):
                b = b.next()
            c2.setPosition(b.position())
            c2.movePosition(QTextCursor.End, QTextCursor.KeepAnchor)
            c2.removeSelectedText()
        t.ensureCursorVisible()

    def _term_write(self, txt, st):
        t = self.term
        c = QTextCursor(t.document())
        c.movePosition(QTextCursor.End)
        fmt = QTextCharFormat()
        if self._term_fg is not None:
            fmt.setForeground(QColor(core.TERM_PALETTE.get(self._term_fg, "#d4d4d4")))
        c.insertText(txt, fmt)

    def _term_csi(self, params, final):
        st = self._term_state
        p = [int(x) if x.isdigit() else 0 for x in params.lstrip("?").split(";")] if params else []
        n = p[0] if p and p[0] else 1
        col = st["col"]
        if final == "m":
            k = 0
            while k < max(1, len(p)):
                v = p[k] if p else 0
                if v == 0 or v == 39:
                    self._term_fg = None
                elif v in core.TERM_PALETTE:
                    self._term_fg = v
                elif v in (38, 48):  # colori a 256 / true color: si saltano i parametri
                    k += 2 if k + 1 < len(p) and p[k + 1] == 5 else 4
                k += 1
        elif final == "K":
            mode = p[0] if p else 0
            if mode == 2:
                st["col"] = 0
        elif final == "C":
            st["col"] = col + n
        elif final == "D":
            st["col"] = max(0, col - n)
        elif final == "G":
            st["col"] = max(0, n - 1)
        elif final in "Hf" and (not p or p[:2] in ([1], [1, 1], [0], [0, 0], [1, 0])):
            st["row"], st["col"] = 0, 0
