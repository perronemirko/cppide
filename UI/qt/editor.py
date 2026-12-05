"""Widget dell'editor per la UI Qt di CppIDE.

Portato da UI/tk/app.py (classe Editor + gutter): numeri di riga, breakpoint
(click sul numero), syntax highlighting, trova/sostituisci, chiusura automatica
di parentesi e virgolette, indentazione automatica al ritorno a capo,
parentesi corrispondente evidenziata, completamento LSP con popup, suggerimenti
sui parametri (signature help), correzioni rapide, formattazione, vai alla
definizione (F12 / Ctrl+click / Ctrl+Shift+click), tooltip hover, commenta/
decommenta, evidenziazione delle diagnostiche.
"""
import re

from PySide6.QtCore import QPoint, QRect, Qt, QTimer
from PySide6.QtGui import QPalette, QColor, QCursor, QFont, QFontMetrics, QTextCharFormat, QTextCursor, QSyntaxHighlighter
from PySide6.QtWidgets import (QCheckBox, QFrame, QHBoxLayout, QLabel, QLineEdit, QListWidget,
                               QPlainTextEdit, QPushButton, QVBoxLayout, QWidget)

from . import core


# ----------------------------------------------------------------------------
# Syntax highlighting
# ----------------------------------------------------------------------------
class CxxHighlighter(QSyntaxHighlighter):
    """Applica le regole di core.RULES con i colori di core.COLORS."""

    def __init__(self, document):
        super().__init__(document)
        self._fmts = {}
        for name, color in core.COLORS.items():
            f = QTextCharFormat()
            f.setForeground(QColor(color))
            self._fmts[name] = f

    def highlightBlock(self, text):
        # setFormat leak-a una DECREF of None per call (PySide6 bug): bilanciare
        # sauve holding references to None, same workaround as QListWidget.addItem.
        n = 0
        for name, rx in core.RULES:
            fmt = self._fmts[name]
            for m in rx.finditer(text):
                if m.end() == m.start():
                    continue
                self.setFormat(m.start(), m.end() - m.start(), fmt)
                n += 1
        if n:
            core.keep_none(n)


# ----------------------------------------------------------------------------
# Gutter: numeri di riga, breakpoint (click), riga corrente del debugger
# ----------------------------------------------------------------------------
class Gutter(QWidget):
    def __init__(self, editor):
        super().__init__(editor)
        self.editor = editor
        self.setFixedWidth(self._width())
        self.setCursor(Qt.ArrowCursor)

    def _char_w(self):
        f = QFontMetrics(self.editor.text.font())
        return max(1, f.horizontalAdvance("0"))

    def _width(self):
        n = max(2, len(str(max(1, self.editor.text.blockCount()))))
        return n * self._char_w() + 14

    def resize_gutter(self):
        self.setFixedWidth(self._width())
        self.update()

    def paintEvent(self, _e):
        from PySide6.QtGui import QPainter
        p = QPainter(self)
        p.fillRect(self.rect(), QColor("#252526"))
        doc = self.editor.text.document()
        layout = doc.documentLayout()
        blocks = list(doc.begin().blocks()) if False else []
        b = doc.begin()
        i = 0
        while b.isValid():
            rect = layout.blockBoundingRect(b).translated(self.editor.text.contentOffset()).toRect()
            top, h = int(rect.top()), max(1, int(rect.height()))
            if top + h > 0 and top < self.height():
                num = str(i + 1)
                x = self.width() - 6 - p.fontMetrics().horizontalAdvance(num)
                y = top + (h - p.fontMetrics().height()) // 2
                is_bp = (i + 1) in self.editor.bp_lines_set
                pc = self.editor.pc_line == i + 1
                if is_bp:
                    p.fillRect(0, top, self.width(), h, QColor("#b02a2a"))
                    p.setPen(QColor("#ffffff"))
                elif pc:
                    p.fillRect(0, top, self.width(), h, QColor("#d7ba3a"))
                    p.setPen(QColor("#000000"))
                else:
                    p.setPen(QColor("#858585"))
                p.drawText(x, y + p.fontMetrics().ascent(), num)
                # fold marker: '-' collapsed / '+' expandable, at left gutter strip
                ln = i + 1
                if ln in self.editor._fold_open:
                    p.setPen(QColor("#c8c8c8"))
                    glyph = "-" if ln in self.editor.folded else "+"
                    p.drawText(3, y + p.fontMetrics().ascent(), glyph)
            i += 1
            b = b.next()
        p.end()

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            doc = self.editor.text.document()
            layout = doc.documentLayout()
            y = int(e.position().y())
            b = doc.begin()
            i = 0
            while b.isValid():
                rect = layout.blockBoundingRect(b).translated(self.editor.text.contentOffset()).toRect()
                if rect.top() <= y < rect.bottom():
                    ln = i + 1
                    # click on the left fold strip (where +/- is drawn) toggles folding
                    if int(e.position().x()) < 14 and ln in self.editor._fold_open:
                        self.editor.toggle_fold(ln)
                    else:
                        self.editor.toggle_bp(ln)
                    break
                i += 1
                b = b.next()


# ----------------------------------------------------------------------------
# Editor
# ----------------------------------------------------------------------------
class Editor(QWidget):
    def __init__(self, app, path):
        super().__init__()
        self.app, self.path, self.version = app, path, 1
        self.uri = core.Path(path).as_uri()
        self.dirty = False
        self.fmt = core.FileFmt()      # codifica e fine riga del file su disco
        self.ec = {}                   # proprieta' di .editorconfig
        self._job = None               # QTimer debounce refresh
        self.pop = None                # popup completamento
        self.pop_items, self.pop_shown, self.pop_start = [], [], 0
        self.tip = None
        self._hover_job = None
        self._hover_key = None
        self._hover_token = 0
        self._link = None              # (start, end) del link evidenziato con Ctrl premuto
        self.sig = None                # popup suggerimenti parametri
        self._sig_job = None
        self._sig_token = 0
        self._edits_n = 0              # contatore modifiche (per scartare risposte LSP obsolete)
        self._matches = []             # [(start, end)] posizioni assolute dei risultati di "Trova"
        self._mask_cache = None
        self.bp_lines_set = set()      # righe con breakpoint (1-based)
        self.pc_line = None            # riga corrente del debugger
        self._diag_ranges = []         # [(start, end, tag)] diagnostiche da evidenziare
        self._loading = False          # True durante modifiche programmatiche: non accende il pallino

        self.folded = set()            # open_line (1-based) dei blocos collapsed
        self._fold_regions = []        # [(open_line, close_line)] collapsible blocos
        self._hidden_lines = set()     # riges visualmente hidden (inner of a folded block)
        self._fold_open = set()        # open_line (1-based) dei blocos collapsible

        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(0)

        row = QWidget()
        hrow = QHBoxLayout(row)
        hrow.setContentsMargins(0, 0, 0, 0)
        hrow.setSpacing(0)
        self.text = QPlainTextEdit()
        t = self.text
        t.setFont(app.fonts["editor"])
        t.setLineWrapMode(QPlainTextEdit.NoWrap if hasattr(QPlainTextEdit, "NoWrap") else 0)
        from PySide6.QtGui import QTextOption
        t.document().setDocumentMargin(4)
        pal = t.palette()
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        pal.setColor(QPalette.ColorRole.Highlight, QColor("#264f78"))
        t.setPalette(pal)
        t.setFrameStyle(QFrame.NoFrame)
        t.setTabStopDistance(4 * app.fonts["editor"].pointSize())
        self.hl = CxxHighlighter(t.document())
        self.gutter = Gutter(self)
        hrow.addWidget(self.gutter)
        hrow.addWidget(t, 1)
        lay.addWidget(row, 1)

        self._build_find_bar()
        lay.addWidget(self.fbar)

        t.textChanged.connect(self._modified)
        t.cursorPositionChanged.connect(self._cursor_moved)
        t.installEventFilter(self)

    # --- testo / posizioni -------------------------------------------------
    def get_text(self):
        return self.text.toPlainText()

    def set_text(self, data):
        self._loading = True
        try:
            self.text.setPlainText(data)
        finally:
            self._loading = False
        self.highlight()
        self.gutter.resize_gutter()

    def _pos(self, line0, col=0):
        """Posizione assoluta da (riga 0-based, colonna)."""
        b = self.text.document().findBlockByLineNumber(line0)
        if not b.isValid():
            return len(self.get_text())
        return min(b.position() + col, len(self.get_text()))

    def _lc(self, pos):
        """(riga 1-based, colonna) da posizione assoluta."""
        c = QTextCursor(self.text.document())
        c.setPosition(min(pos, self.text.document().characterCount() - 1))
        return c.blockNumber() + 1, c.positionInBlock()

    def cursor_lc(self):
        c = self.text.textCursor()
        return c.blockNumber() + 1, c.positionInBlock()

    # --- scroll / numeri di riga
    def update_lines(self):
        self.gutter.resize_gutter()
        self.gutter.update()

    # --- breakpoint e riga corrente del debugger
    def bp_lines(self):
        return sorted(self.bp_lines_set)

    def add_bp(self, line):
        if 1 <= line <= self.text.blockCount():
            self.bp_lines_set.add(line)
            self.gutter.update()

    def toggle_bp(self, line=None):
        t = self.text
        line = line or self.cursor_lc()[0]
        if line > t.blockCount():
            return
        if line in self.bp_lines_set:
            self.bp_lines_set.discard(line)
        else:
            self.add_bp(line)
        self.app.bps_changed(self)

    def _gutter_click(self, e):  # delegato da Gutter.mousePressEvent (già gestito lì)
        pass

    def set_pc(self, line):
        self.clear_pc()
        self.pc_line = line
        c = QTextCursor(self.text.document())
        b = self.text.document().findBlockByLineNumber(line - 1)
        if b.isValid():
            c.setPosition(b.position())
            c.setPosition(b.position() + b.length(), QTextCursor.KeepAnchor)
            self._brk_sel = (b.position(), b.position() + b.length())
        else:
            self._brk_sel = None
        self.text.ensureCursorVisible()
        self.gutter.update()
        self.apply_overlays()

    def clear_pc(self):
        if self.pc_line or getattr(self, "_brk_sel", None):
            self.pc_line = None
            self._brk_sel = None
            self.gutter.update()
            self.apply_overlays()

    # --- modifiche e sync con il server
    def _modified(self):
        if self._loading:
            return
        self._edits_n += 1
        self.hide_tip()
        if not self.dirty:
            self.dirty = True
            self.app.refresh_tab(self)
        if self._job:
            self._job.stop()
        self._job = QTimer(self)
        self._job.setSingleShot(True)
        self._job.timeout.connect(self.refresh)
        self._job.start(300)

    def highlight(self):
        """Re-highlight the whole document with the C++ syntax highlighter."""
        self.hl.rehighlight()
        self.recompute_fold()

    def _line_range(self, line):
        """(start, end) absolute offsets of a 1-based line (end excludes newline)."""
        b = self.text.document().findBlockByLineNumber(line - 1)
        if not b.isValid():
            return None
        return b.position(), b.position() + b.length()

    # --- folding: collapse/expand a {...} block (function, namespace, ...)
    def recompute_fold(self):
        """Recompute collapsible regions and the set of visually hidden lines."""
        src = self.get_text()
        self._fold_regions = core.fold_regions(src)
        self._fold_open = {lo for lo, _hi in self._fold_regions}
        valid = self._fold_open
        self.folded &= valid
        hidden = set()
        for lo, hi in self._fold_regions:
            if lo in self.folded:
                hidden.update(range(lo + 1, hi + 1))
        self._hidden_lines = hidden

    def toggle_fold(self, line=None):
        """Fold/unfold the block whose '{' is on 'line' (default: cursor line)."""
        line = line or self.cursor_lc()[0]
        if line not in {lo for lo, _hi in self._fold_regions}:
            return
        if line in self.folded:
            self.folded.discard(line)
        else:
            self.folded.add(line)
        self.recompute_fold()
        self.apply_overlays()
        self.gutter.update()

    def refresh(self):
        self._job = None
        self.highlight()
        self.update_lines()
        self.sync()
        self.app.update_help(self)
        self.app.update_outline(self)
        self.app.bps_refresh(self)
        self.app.asm_refresh(self)
        self.app.diagram_refresh(self)
        if self.fbar.isVisible():
            self.find_mark()

    def _flush(self):
        if self._job:
            self._job.stop()
            self.refresh()
        self.app.diagram_refresh(self)

    def lsp_open(self):
        if self.app.lsp:
            self.app.unused_prepare(self.path)  # flag extra per le variabili non usate (se attivo)
            self.app.lsp.notify("textDocument/didOpen", {"textDocument": {
                "uri": self.uri, "languageId": "cpp", "version": self.version,
                "text": self.get_text()}})

    def sync(self):
        if self.app.lsp:
            self.version += 1
            self.app.lsp.notify("textDocument/didChange", {
                "textDocument": {"uri": self.uri, "version": self.version},
                "contentChanges": [{"text": self.get_text()}]})

    def _ec_fix_buffer(self):
        """trim_trailing_whitespace / insert_final_newline di .editorconfig, applicati nel buffer
        (cosi' l'editor mostra quello che va su disco). Ritorna True se ha cambiato qualcosa."""
        ec = self.ec
        text = self.get_text()
        new = core.ec_prepare_save(text, ec)
        if new == text:
            return False
        c = QTextCursor(self.text.document())
        self._loading = True
        try:
            if ec.get("trim_trailing_whitespace") == "true":
                for m in reversed(list(re.finditer(r"[ \t]+$", text, re.M))):
                    c.setPosition(m.start())
                    c.setPosition(m.end(), QTextCursor.KeepAnchor)
                    c.removeSelectedText()
                text = self.get_text()
            if ec.get("insert_final_newline") == "true" and text and not text.endswith("\n"):
                c.movePosition(QTextCursor.End)
                c.insertText("\n")
            elif ec.get("insert_final_newline") == "false":
                n = len(text) - len(text.rstrip("\n"))
                if n and text.strip("\n"):
                    end = self.text.document().characterCount() - 1
                    c.setPosition(end - n)
                    c.setPosition(end, QTextCursor.KeepAnchor)
                    c.removeSelectedText()
        finally:
            self._loading = False
        return True

    def save(self):
        self.ec = core.editorconfig(self.path)
        changed = self._ec_fix_buffer()
        old_enc = self.fmt.enc
        data = core.encode_text(self.get_text(), self.fmt)
        core.write_atomic(self.path, data)
        core.recovery_drop(self.path)
        if self.fmt.enc != old_enc:
            self.app.status.set("%s contiene caratteri che non esistono in %s: salvato in UTF-8"
                                % (core.os.path.basename(self.path), old_enc))
            self.app.update_fmt()
        if changed:
            self._edits_n += 1
            if self._job:
                self._job.stop()
            self.refresh()  # didChange a clangd + evidenziazione
        self.dirty = False
        self.app.refresh_tab(self)
        self.app.diagram_refresh(self)
        if self.app.lsp:
            self.app.lsp.notify("textDocument/didSave", {"textDocument": {"uri": self.uri}})

    def apply_edits(self, edits):
        """Applica TextEdit LSP (in ordine inverso, cosi' le posizioni restano valide)."""
        doc = self.text.document()
        c = QTextCursor(doc)
        c.beginUndoGroup("lsp edit")
        for e in sorted(edits, key=lambda e: (e["range"]["start"]["line"], e["range"]["start"]["character"]),
                        reverse=True):
            s, en = e["range"]["start"], e["range"]["end"]
            a = self._pos(s["line"], s["character"])
            b = self._pos(en["line"], en["character"])
            if a != b:
                c.setPosition(a)
                c.setPosition(b, QTextCursor.KeepAnchor)
                c.removeSelectedText()
            if e.get("newText"):
                c.setPosition(a)
                c.insertText(e["newText"])
        c.endUndoGroup()
        self.app.diagram_refresh(self)

    # --- Trova / Sostituisci
    def _build_find_bar(self):
        self.fbar = QFrame()
        v = QVBoxLayout(self.fbar)
        v.setContentsMargins(2, 2, 2, 2)
        v.setSpacing(2)
        r1 = QHBoxLayout()
        r1.addWidget(QLabel("Trova:"))
        self.fent = QLineEdit()
        self.fent.setPlaceholderText("testo da cercare")
        r1.addWidget(self.fent, 1)
        bup = QPushButton("▲")
        bdown = QPushButton("▼")
        bup.clicked.connect(lambda: self.find_step(-1))
        bdown.clicked.connect(lambda: self.find_step(1))
        r1.addWidget(bup)
        r1.addWidget(bdown)
        self.fcase = QCheckBox("Maiuscole")
        self.fre = QCheckBox("Regex")
        self.fcase.toggled.connect(self.find_mark)
        self.fre.toggled.connect(self.find_mark)
        r1.addWidget(self.fcase)
        r1.addWidget(self.fre)
        self.fcount = QLabel("")
        r1.addWidget(self.fcount)
        bclose = QPushButton("✕")
        bclose.clicked.connect(self.hide_find)
        r1.addWidget(bclose)
        v.addLayout(r1)
        self.rrow = QWidget()
        r2 = QHBoxLayout(self.rrow)
        r2.setContentsMargins(0, 0, 0, 0)
        r2.addWidget(QLabel("Sostituisci:"))
        self.rent = QLineEdit()
        r2.addWidget(self.rent, 1)
        brep = QPushButton("Sostituisci")
        ball = QPushButton("Sostituisci tutto")
        brep.clicked.connect(self.replace_one)
        ball.clicked.connect(self.replace_all)
        r2.addWidget(brep)
        r2.addWidget(ball)
        v.addWidget(self.rrow)
        self.fbar.hide()
        self.fent.textChanged.connect(self.find_mark)
        for ent in (self.fent, self.rent):
            ent.returnPressed.connect(lambda: self.find_step(1))

    def show_find(self, replace=False):
        self.fbar.show()
        self.rrow.setVisible(replace)
        sel = self.text.textCursor().selectedText()
        if sel and "\n" not in sel:
            self.fent.setText(sel)
        self.fent.setFocus()
        self.fent.selectAll()
        self.find_mark()

    def hide_find(self):
        self.fbar.hide()
        self._matches = []
        self.apply_overlays()
        self.text.setFocus()

    def _pattern(self):
        s = self.fent.text()
        if not s:
            return None
        try:
            return re.compile(s if self.fre.isChecked() else re.escape(s),
                              re.M | (0 if self.fcase.isChecked() else re.I))
        except re.error:
            return False

    def find_mark(self):
        t = self.text
        t.blockSignals(True)  # evita loop con textChanged? no: qui non si modifica il testo
        t.blockSignals(False)
        self._matches = []
        rx = self._pattern()
        if rx is False:
            self.fcount.setText("regex non valida")
            return
        if not rx:
            self.fcount.setText("")
            self.apply_overlays()
            return
        src = t.toPlainText()
        for m in rx.finditer(src):
            if m.end() == m.start():
                continue
            self._matches.append((m.start(), m.end()))
            if len(self._matches) >= 5000:
                break
        n = len(self._matches)
        self.fcount.setText("%d risultati" % n if n else "nessun risultato")
        self.apply_overlays()

    def find_step(self, d=1):
        self.find_mark()
        ms, t = self._matches, self.text
        if not ms:
            return
        cur = t.textCursor()
        if d > 0:
            ref = cur.selectionEnd() if cur.hasSelection() else cur.position()
            pick = next((m for m in ms if m[0] >= ref), ms[0])
        else:
            ref = cur.selectionStart() if cur.hasSelection() else cur.position()
            pick = next((m for m in reversed(ms) if m[0] < ref), ms[-1])
        c = QTextCursor(t.document())
        c.setPosition(pick[0])
        c.setPosition(pick[1], QTextCursor.KeepAnchor)
        t.setTextCursor(c)

    def _expand(self, m):
        rep = self.rent.text()
        if self.fre.isChecked():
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
        cur = t.textCursor()
        if cur.hasSelection():
            sel = cur.selectedText()
            m = rx.fullmatch(sel)
            if m:
                new = self._expand(m)
                c = QTextCursor(t.document())
                c.setPosition(cur.selectionStart())
                c.setPosition(cur.selectionEnd(), QTextCursor.KeepAnchor)
                c.removeSelectedText()
                c.insertText(new)
                t.setTextCursor(c)
        self.find_step(1)

    def replace_all(self):
        rx = self._pattern()
        if not rx:
            return
        t = self.text
        src = t.toPlainText()
        ms = [m for m in rx.finditer(src) if m.end() > m.start()]
        if not ms:
            return
        c = QTextCursor(t.document())
        c.beginUndoGroup("replace all")
        for m in reversed(ms):
            c.setPosition(m.start())
            c.setPosition(m.end(), QTextCursor.KeepAnchor)
            c.removeSelectedText()
            c.insertText(self._expand(m))
        c.endUndoGroup()
        self.app.status.set("%d sostituzioni" % len(ms))

    # --- tasti
    def _cursor_moved(self):
        self.match_bracket()

    def eventFilter(self, obj, e):
        if obj is not self.text:
            return super().eventFilter(obj, e)
        from PySide6.QtCore import QEvent
        t = self.text
        if e.type() == QEvent.KeyPress:
            key, mods = e.key(), e.modifiers()
            ctrl = bool(mods & Qt.ControlModifier)
            shift = bool(mods & Qt.ShiftModifier)
            alt = bool(mods & Qt.AltModifier)
            # scorciatoie dell'editor
            if ctrl and not alt and key == Qt.Key_Space:
                self.complete()
                return True
            if key == Qt.Key_F12:
                self.goto_def()
                return True
            if shift and key == Qt.Key_F12:
                self.find_refs()
                return True
            if key == Qt.Key_F2:
                self.rename()
                return True
            if key == Qt.Key_F9:
                self.toggle_bp()
                return True
            if ctrl and not shift and key in (Qt.Key_I,):  # Ctrl+I formatta
                self.format()
                return True
            if ctrl and key in (Qt.Key_Period, Qt.Key_Comma) and e.text() == ".":
                self.quick_fix()
                return True
            if alt and not ctrl and key == Qt.Key_Return:
                self.quick_fix()
                return True
            if ctrl and not shift and key == Qt.Key_Slash:
                self.toggle_comment()
                return True
            if ctrl and not shift and key == Qt.Key_F:
                self.show_find(False)
                return True
            if ctrl and not shift and key == Qt.Key_H:
                self.show_find(True)
                return True
            if ctrl and not alt and key in (Qt.Key_O,):  # Ctrl+O apri file (default di Qt/Emacs)
                self.app.open_file_dialog()
                return True
            if key == Qt.Key_Down:
                if self.pop:
                    self._pop_move(1)
                    return True
            elif key == Qt.Key_Up:
                if self.pop:
                    self._pop_move(-1)
                    return True
            if key in (Qt.Key_Return, Qt.Key_Enter):
                if self.pop:
                    self.accept()
                    return True
                self._auto_indent()
                return True
            if key == Qt.Key_Tab and not ctrl:
                if self.pop:
                    self.accept()
                else:
                    t.textCursor().insertText(core.ec_indent_unit(self.ec))
                return True
            if key == Qt.Key_Escape:
                had = bool(self.pop or self.sig)
                self.close_pop()
                self.hide_sig()
                if had:
                    return True
            # chiusura automatica di parentesi e virgolette (e 'scavalca' il carattere di chiusura)
            ch = e.text()
            if not alt and not ctrl and ch and len(ch) == 1 and ch.isprintable():
                cur = t.textCursor()
                sel = cur.hasSelection()
                nxt = ""
                c2 = QTextCursor(cur)
                c2.movePosition(QTextCursor.Right, QTextCursor.KeepAnchor)
                nxt = c2.selectedText()
                if (ch in core.CLOSERS or ch in "\"'") and nxt == ch and not sel:
                    t.textCursor().deleteChar()
                    return True
                if ch in core.PAIRS:
                    close = core.PAIRS[ch]
                    if sel:  # racchiude la selezione
                        a, b = cur.selectionStart(), cur.selectionEnd()
                        c3 = QTextCursor(t.document())
                        c3.setPosition(b)
                        c3.insertText(close)
                        c3.setPosition(a)
                        c3.insertText(ch)
                        nc = QTextCursor(t.document())
                        nc.setPosition(a + 1)
                        t.setTextCursor(nc)
                        return True
                    line_text = cur.block().text()[:cur.positionInBlock()]
                    if ch in "\"'":
                        if line_text.endswith("\\") or (ch == "'" and line_text[-1:].isalnum()):
                            pass
                        elif len(re.findall(r"(?<!\\)" + ch, line_text)) % 2 == 1:  # dentro una stringa
                            pass
                        else:
                            after = nxt.strip()
                            if not after or after in ")]};,>":
                                t.textCursor().insertText(ch + close)
                                nc = QTextCursor(t.document())
                                nc.setPosition(cur.position() + 1)
                                t.setTextCursor(nc)
                                return True
                    else:
                        after = nxt.strip()
                        if not after or after in ")]};,>":
                            t.textCursor().insertText(ch + close)
                            nc = QTextCursor(t.document())
                            nc.setPosition(cur.position() + 1)
                            t.setTextCursor(nc)
                            return True
            if key == Qt.Key_Backspace:
                cur = t.textCursor()
                if not cur.hasSelection() and cur.position() > 0:
                    prev, nxtc = "", ""
                    c4 = QTextCursor(cur)
                    c4.movePosition(QTextCursor.Left, QTextCursor.KeepAnchor)
                    prev = c4.selectedText()
                    c5 = QTextCursor(cur)
                    c5.movePosition(QTextCursor.Right, QTextCursor.KeepAnchor)
                    nxtc = c5.selectedText()
                    if prev in core.PAIRS and core.PAIRS[prev] == nxtc:
                        t.textCursor().deletePreviousChar()
                        t.textCursor().deleteChar()
                        return True
            return False
        if e.type() == QEvent.KeyRelease:
            key, mods = e.key(), e.modifiers()
            self.match_bracket()
            if self.sig and key in (Qt.Key_Up, Qt.Key_Down, Qt.Key_Left, Qt.Key_Right,
                                    Qt.Key_Backspace, Qt.Key_Delete):
                self._sig_soon()
            if key in (Qt.Key_Up, Qt.Key_Down, Qt.Key_Return, Qt.Key_Enter, Qt.Key_Tab,
                       Qt.Key_Escape, Qt.Key_Shift, Qt.Key_Control, Qt.Key_Alt):
                return False
            ch = e.text()
            self.hide_tip()
            before2 = ""
            cur = t.textCursor()
            c6 = QTextCursor(cur)
            c6.movePosition(QTextCursor.Left, QTextCursor.KeepAnchor)
            one = c6.selectedText()
            if len(one) >= 1:
                c7 = QTextCursor(t.document())
                c7.setPosition(max(0, cur.position() - 2))
                c7.setPosition(cur.position(), QTextCursor.KeepAnchor)
                before2 = c7.selectedText()
            if ch in ("(", ",", ")"):
                self._sig_soon()
            if ch == "." or before2 in ("->", "::"):
                self.complete()
            elif self.pop:
                if key != Qt.Key_Backspace and not (ch.isalnum() or ch == "_"):
                    self.close_pop()
                else:
                    self.render_pop()
            return False
        if e.type() == QEvent.MouseButtonPress:
            btn, mods = e.button(), e.modifiers()
            ctrl = bool(mods & Qt.ControlModifier)
            shift = bool(mods & Qt.ShiftModifier)
            if btn == Qt.LeftButton and ctrl:
                self.close_pop()
                self.hide_tip()
                pos = t.positionAt(e.position().toPoint())
                w = self._word_at(pos)
                if w:
                    c = QTextCursor(t.document())
                    c.setPosition(w[0])
                    t.setTextCursor(c)
                    self.goto_def(index_pos=w[0], method="textDocument/declaration" if shift else "textDocument/definition")
                return True
            if btn == Qt.LeftButton and not ctrl:
                self.close_pop()
            return False
        if e.type() == QEvent.MouseMove:
            if e.buttons() & Qt.LeftButton or bool(e.modifiers() & Qt.ControlModifier):
                pass
            pos = t.positionAt(e.position().toPoint())
            w = self._word_at(pos)
            ctrl = bool(e.modifiers() & Qt.ControlModifier)
            if ctrl and w:
                self._set_link(w)
            else:
                self._clear_link()
            key = w[0] if w else None
            if key == self._hover_key:
                return False
            self.hide_tip()
            self._hover_key = key
            gp = e.globalPosition().toPoint()
            if w and self.app.lsp and not self.pop:
                self._hover_job = QTimer(self)
                self._hover_job.setSingleShot(True)
                self._hover_job.timeout.connect(lambda: self._do_hover(w, gp))
                self._hover_job.start(450)
            return False
        if e.type() == QEvent.Leave:
            self._clear_link()
            self.hide_tip()
            return False
        return super().eventFilter(obj, e)

    def _auto_indent(self):
        t = self.text
        cur = t.textCursor()
        line = cur.block().text()[:cur.positionInBlock()]
        indent = re.match(r"[ \t]*", line).group()
        if line.rstrip().endswith("{"):
            nxt = ""
            c2 = QTextCursor(cur)
            c2.movePosition(QTextCursor.Right, QTextCursor.KeepAnchor)
            nxt = c2.selectedText()
            if nxt == "}":  # {|}  ->  apre un blocco con la } sotto
                unit = core.ec_indent_unit(self.ec)
                t.textCursor().insertText("\n" + indent + unit + "\n" + indent)
                nc = QTextCursor(t.document())
                nc.setPosition(cur.position() + len(indent) + 1 + len(unit))
                t.setTextCursor(nc)
            else:
                t.textCursor().insertText("\n" + indent + core.ec_indent_unit(self.ec))
        else:
            t.textCursor().insertText("\n" + indent)
        t.ensureCursorVisible()

    # --- commenta / decommenta
    def toggle_comment(self):
        t = self.text
        cur = t.textCursor()
        if cur.hasSelection():
            a, b = cur.selectionStart(), cur.selectionEnd()
            l1, _c1 = self._lc(a)
            l2, c2 = self._lc(b)
            if c2 == 0 and l2 > l1:
                l2 -= 1
            sel = True
        else:
            l1 = l2 = cur.blockNumber() + 1
            sel = False
        rows = list(range(l1, l2 + 1))
        texts = {r: t.document().findBlockByLineNumber(r - 1).text() for r in rows}
        body = [r for r in rows if texts[r].strip()]
        if not body:
            return
        doc = t.document()
        c = QTextCursor(doc)
        c.beginUndoGroup("comment")
        if all(texts[r].lstrip().startswith("//") for r in body):
            for r in body:
                m = re.match(r"([ \t]*)// ?", texts[r])
                base = doc.findBlockByLineNumber(r - 1).position()
                c.setPosition(base + len(m.group(1)))
                c.setPosition(base + m.end(), QTextCursor.KeepAnchor)
                c.removeSelectedText()
        else:
            col = min(len(texts[r]) - len(texts[r].lstrip()) for r in body)
            for r in reversed(body):
                base = doc.findBlockByLineNumber(r - 1).position()
                c.setPosition(base + col)
                c.insertText("// ")
        c.endUndoGroup()
        if sel:
            nc = QTextCursor(doc)
            b0 = doc.findBlockByLineNumber(l1 - 1)
            b1 = doc.findBlockByLineNumber(l2 - 1)
            nc.setPosition(b0.position())
            nc.setPosition(b1.position() + b1.length(), QTextCursor.KeepAnchor)
            t.setTextCursor(nc)
        self.app.diagram_refresh(self)

    # --- parentesi corrispondente
    def _mask(self, src):
        """Maschera dei caratteri dentro stringhe e commenti (da ignorare nella ricerca della parentesi)."""
        if self._mask_cache and self._mask_cache[0] == src:
            return self._mask_cache[1]
        mask = bytearray(len(src))
        for name in ("str", "com"):
            for m in core.RULE_RX[name].finditer(src):
                mask[m.start():m.end()] = b"\1" * (m.end() - m.start())
        self._mask_cache = (src, mask)
        return mask

    def match_bracket(self):
        self.app.asm_cursor(self)  # dopo ogni tasto/click: l'assembly segue il cursore (esce subito se spento)
        self.app.diagram_cursor(self)  # il diagramma segue il cursore
        t = self.text
        cur_pos = t.textCursor().position()
        cands = [cur_pos - 1] if cur_pos > 0 else []
        cands.append(cur_pos)
        src = t.toPlainText()
        for off in cands:
            if off >= len(src):
                continue
            ch = src[off]
            if ch not in core.OPENERS and ch not in core.CLOSERS:
                continue
            mask = self._mask(src)
            if mask[off]:
                continue
            if ch in core.OPENERS:
                target, step, stop = core.OPENERS[ch], 1, min(len(src), off + 60000)
            else:
                target, step, stop = core.CLOSERS[ch], -1, max(-1, off - 60000)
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
            self._brk_pair = (off, off + 1) if found is None else ((off, off + 1), (found, found + 1))
            self._brk_bad = found is None
            self.apply_overlays()
            return

    # --- completamento
    def complete(self):
        if not self.app.lsp:
            return
        self._flush()
        line, col = self.cursor_lc()
        self.app.lsp.request("textDocument/completion", {
            "textDocument": {"uri": self.uri},
            "position": {"line": line - 1, "character": col}}, self.show_pop)

    def _word_start(self):
        cur = self.text.textCursor()
        before = cur.block().text()[:cur.positionInBlock()]
        n = len(re.search(r"\w*$", before).group())
        return cur.position() - n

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
        cur = self.text.textCursor().position()
        c = QTextCursor(self.text.document())
        c.setPosition(self.pop_start)
        c.setPosition(cur, QTextCursor.KeepAnchor)
        prefix = c.selectedText().lower()
        shown = [i for i in self.pop_items
                 if prefix in (i.get("filterText") or i.get("label", "")).strip().lower()]
        if not shown:
            return self.close_pop()
        self.pop_shown = shown[:200]
        if not self.pop:
            self.pop = QFrame(self, Qt.Popup)
            pv = QVBoxLayout(self.pop)
            pv.setContentsMargins(0, 0, 0, 0)
            self.lb = QListWidget()
            self.lb.setFont(self.app.fonts["editor"])
            self.lb.setMaximumHeight(10 * (self.app.fonts["editor"].pointSize() + 4))
            self.lb.itemDoubleClicked.connect(lambda _i: self.accept())
            pv.addWidget(self.lb)
        self.lb.clear()
        core.keep_none(len(self.pop_shown))  # bilanciare the leaked DECREF of None by addItem (PySide6 bug)
        for i in self.pop_shown:
            detail = str(i.get("detail", ""))[:28]
            self.lb.addItem(str(i.get("label", "")).strip() + (("   " + detail) if detail else ""))
        self.lb.setCurrentRow(0)
        rect = self.text.cursorRect()
        gp = self.text.viewport().mapToGlobal(QPoint(rect.left(), rect.bottom()))
        self.pop.move(gp)
        self.pop.show()

    def _pop_move(self, d):
        if not self.pop:
            return
        i = max(0, min(len(self.pop_shown) - 1, self.lb.currentRow() + d))
        self.lb.setCurrentRow(i)

    def accept(self):
        row = self.lb.currentRow() if self.pop else -1
        if row < 0:
            return self.close_pop()
        it = self.pop_shown[row]
        txt = (it.get("textEdit") or {}).get("newText") or it.get("insertText") \
            or str(it.get("label", "")).strip()
        self.close_pop()
        c = QTextCursor(self.text.document())
        cur = self.text.textCursor().position()
        c.setPosition(self.pop_start)
        c.setPosition(cur, QTextCursor.KeepAnchor)
        c.removeSelectedText()
        c.insertText(txt)

    def close_pop(self):
        if self.pop:
            self.pop.hide()
            self.pop.deleteLater()
            self.pop = None

    # --- suggerimenti sui parametri
    def _sig_soon(self):
        if self._sig_job:
            self._sig_job.stop()
        self._sig_job = QTimer(self)
        self._sig_job.setSingleShot(True)
        self._sig_job.timeout.connect(self.show_sig)
        self._sig_job.start(120)

    def show_sig(self):
        self._sig_job = None
        if not self.app.lsp:
            return
        self._flush()
        self._sig_token += 1
        token = self._sig_token
        line, col = self.cursor_lc()
        self.app.lsp.request("textDocument/signatureHelp", {
            "textDocument": {"uri": self.uri},
            "position": {"line": line - 1, "character": col}},
            lambda r: self._render_sig(r, token))

    def _render_sig(self, res, token):
        if token != self._sig_token:
            return
        import html as _html
        sigs = (res or {}).get("signatures") or []
        if not sigs:
            return self.hide_sig()
        n = len(sigs)
        i = min(max(res.get("activeSignature") or 0, 0), n - 1)
        sig = sigs[i]
        label = str(sig.get("label", ""))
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
        doc = core.md_to_text(sig["documentation"]) if sig.get("documentation") else ""
        prefix = "(%d/%d) " % (i + 1, n) if n > 1 else ""
        head = prefix + label
        head_html = _html.escape(head)
        if hl:
            off = len(prefix)
            a, b = hl[0] - off, hl[1] - off
            if 0 <= a < b <= len(head):
                head_html = (_html.escape(head[:a]) + '<span style="color:#ffcb6b;font-weight:bold">'
                             + _html.escape(head[a:b]) + "</span>" + _html.escape(head[b:]))
        body = head_html
        if doc:
            body += '<br><span style="color:#9d9d9d;white-space:pre-wrap">' + _html.escape(doc) + "</span>"
        if self.sig:
            self.sig.deleteLater()
            self.sig = None
        self.sig = QFrame(self, Qt.ToolTip)
        sv = QVBoxLayout(self.sig)
        sv.setContentsMargins(8, 4, 8, 4)
        lab = QLabel(body)
        lab.setTextFormat(Qt.RichText)
        lab.setWordWrap(True)
        lab.setMaximumWidth(700)
        lab.setStyleSheet("background:#252526;color:#d4d4d4;border:1px solid #3f3f46;")
        sv.addWidget(lab)
        rect = self.text.cursorRect()
        gp = self.text.viewport().mapToGlobal(QPoint(rect.left(), rect.top()))
        self.sig.adjustSize()
        y = gp.y() - self.sig.height() - 4
        if y < 0:
            y = gp.y() + rect.height() + 4
        self.sig.move(gp.x(), y)
        self.sig.show()

    def hide_sig(self):
        self._sig_token += 1
        if self._sig_job:
            self._sig_job.stop()
            self._sig_job = None
        if self.sig:
            self.sig.deleteLater()
            self.sig = None

    # --- correzioni rapide (code action)
    def quick_fix(self):
        from PySide6.QtWidgets import QMenu
        if not self.app.lsp:
            return
        self._flush()
        t = self.text
        cur = t.textCursor()
        if cur.hasSelection():
            a, b = cur.selectionStart(), cur.selectionEnd()
        else:
            a = b = cur.position()
        (l1, c1), (l2, c2) = self._lc(a), self._lc(b)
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
        rect = t.cursorRect()
        gp = t.viewport().mapToGlobal(QPoint(rect.left(), rect.bottom()))
        self.app.lsp.request("textDocument/codeAction", {
            "textDocument": {"uri": self.uri}, "range": rng, "context": {"diagnostics": hit}},
            lambda r: self._show_actions(r, gp))
        self.app.diagram_refresh(self)

    def _show_actions(self, actions, gp):
        from PySide6.QtWidgets import QMenu
        actions = [a for a in (actions or []) if a.get("title")]
        if not actions:
            self.app.status.set("Nessuna correzione rapida disponibile qui")
            return
        actions.sort(key=lambda a: (0 if str(a.get("kind", "")).startswith("quickfix") else 1))
        menu = QMenu(self)
        for a in actions:
            act = menu.addAction(str(a["title"]))
            act.triggered.connect(lambda _c=False, aa=a: self.app.run_code_action(aa))
        menu.exec(gp)

    # --- formattazione (clang-format via clangd)
    def format(self, then=None):
        done = []

        def finish():
            if not done:
                done.append(1)
                if then:
                    then()

        if not self.app.lsp:
            finish()
            return
        self._flush()
        t = self.text
        n0, pos = self._edits_n, t.textCursor().position()
        params = {"textDocument": {"uri": self.uri}, "options": {"tabSize": 4, "insertSpaces": True}}
        method = "textDocument/formatting"
        cur = t.textCursor()
        if cur.hasSelection():
            (l1, c1), (l2, c2) = self._lc(cur.selectionStart()), self._lc(cur.selectionEnd())
            params["range"] = {"start": {"line": l1 - 1, "character": c1},
                               "end": {"line": l2 - 1, "character": c2}}
            method = "textDocument/rangeFormatting"

        def cb(edits):
            if done:
                return
            if edits and self._edits_n == n0:
                self.apply_edits(edits)
                c = QTextCursor(t.document())
                c.setPosition(min(pos, t.document().characterCount() - 1))
                t.setTextCursor(c)
                t.ensureCursorVisible()
                self.app.status.set("Formattato")
            elif edits:
                self.app.status.set("Formattazione saltata: il file e' cambiato nel frattempo")
            finish()

        self.app.lsp.request(method, params, cb)
        if then:
            QTimer.singleShot(3000, finish)  # se clangd non risponde, salva comunque
        self.app.diagram_refresh(self)

    # --- trova riferimenti / rinomina
    def find_refs(self):
        if not self.app.lsp:
            return
        self._flush()
        line, col = self.cursor_lc()
        self.app.lsp.request("textDocument/references", {
            "textDocument": {"uri": self.uri}, "position": {"line": line - 1, "character": col},
            "context": {"includeDeclaration": True}}, self.app.show_refs)
        self.app.diagram_refresh(self)

    def rename(self):
        from PySide6.QtWidgets import QInputDialog
        if not self.app.lsp:
            return
        self._flush()
        pos = self.text.textCursor().position()
        w = self._word_at(pos) or self._word_at(max(0, pos - 1))
        old = w[2] if w else ""
        new, ok = QInputDialog.getText(self, "Rinomina simbolo", "Nuovo nome per '%s':" % old, text=old)
        if not ok or not new or new == old:
            return
        line, col = self._lc(w[0] if w else pos)
        self.app.lsp.request("textDocument/rename", {
            "textDocument": {"uri": self.uri}, "position": {"line": line - 1, "character": col},
            "newName": new.strip()}, self.app.rename_done)
        self.app.diagram_refresh(self)

    # --- definizione, Ctrl+click, link e tooltip
    def goto_def(self, index_pos=None, method="textDocument/definition"):
        if not self.app.lsp:
            return
        self._flush()
        pos = index_pos if index_pos is not None else self.text.textCursor().position()
        line, col = self._lc(pos)
        params = {"textDocument": {"uri": self.uri},
                  "position": {"line": line - 1, "character": col}}

        def cb(res):
            if not res and method.endswith("definition"):  # nessuna definizione: prova la dichiarazione
                self.app.lsp.request("textDocument/declaration", params, self._on_def)
            else:
                self._on_def(res)

        self.app.lsp.request(method, params, cb)

    def _word_at(self, pos):
        """(inizio, fine, parola) dell'identificatore sotto 'pos', oppure None."""
        line, col = self._lc(pos)
        src = self.text.document().findBlockByLineNumber(line - 1).text()
        for m in re.finditer(r"[A-Za-z_]\w*", src):
            if m.start() <= col < m.end():
                base = self._pos(line - 1, 0)
                return base + m.start(), base + m.end(), m.group()
        return None

    def _set_link(self, w):
        if self._link == (w[0], w[1]):
            return
        self._clear_link()
        self._link = (w[0], w[1])
        self.apply_overlays()
        self.text.viewport().setCursor(QCursor(Qt.PointingHandCursor))

    def _clear_link(self):
        if self._link:
            self._link = None
            self.apply_overlays()
            self.text.viewport().unsetCursor()

    def hide_tip(self):
        self._hover_token += 1  # invalida le risposte hover ancora in volo
        self._hover_key = None
        if self._hover_job:
            self._hover_job.stop()
            self._hover_job = None
        if self.tip:
            self.tip.deleteLater()
            self.tip = None

    def _do_hover(self, w, gp):
        self._hover_job = None
        token = self._hover_token
        if self.app.dbg_can_eval():  # in debug il tooltip mostra il valore della variabile
            def got(val, _msg):
                if token != self._hover_token:
                    return
                if val is not None:
                    self._tip_box("%s = %s" % (w[2], val), gp)
                else:
                    self._hover_lsp(w, gp, token)
            self.app.dbg_eval(w[2], "hover", got)
        else:
            self._hover_lsp(w, gp, token)

    def _hover_lsp(self, w, gp, token):
        if not self.app.lsp:
            return
        self._flush()
        line, col = self._lc(w[0])
        self.app.lsp.request("textDocument/hover", {
            "textDocument": {"uri": self.uri},
            "position": {"line": line - 1, "character": col}},
            lambda r: self._show_tip(r, token, gp))

    def _show_tip(self, res, token, gp):
        if token != self._hover_token or not res or self.pop:
            return
        txt = core.md_to_text(res.get("contents"))
        if not txt:
            return
        self._tip_box(txt, gp)

    def _tip_box(self, txt, gp):
        if self.tip:
            self.tip.deleteLater()
        self.tip = QFrame(self, Qt.ToolTip)
        v = QVBoxLayout(self.tip)
        v.setContentsMargins(8, 6, 8, 6)
        lab = QLabel(txt)
        lab.setTextFormat(Qt.PlainText)
        lab.setWordWrap(True)
        lab.setMaximumWidth(700)
        lab.setStyleSheet("background:#252526;color:#d4d4d4;border:1px solid #3f3f46;")
        v.addWidget(lab)
        self.tip.adjustSize()
        self.tip.move(gp.x() + 14, gp.y() + 20)
        self.tip.show()

    def _on_def(self, res):
        if not res:
            self.app.status.set("Nessuna definizione/dichiarazione trovata")
            return
        loc = res[0] if isinstance(res, list) else res
        uri = loc.get("uri") or loc.get("targetUri")
        rng = loc.get("range") or loc.get("targetSelectionRange")
        self.app.goto(core.uri_to_path(uri), rng["start"]["line"] + 1, rng["start"]["character"])
        self.app.diagram_refresh(self)  # aggiorna il diagramma alla nuova posizione

    # --- evidenziazioni (diagnostiche, trova, parentesi, link, riga PC)
    def set_diags(self, diags):
        unused_on = self.app.cfg.get("unused_vars", True)
        ranges = []
        for d in diags:
            s, e = d["range"]["start"], d["range"]["end"]
            a = self._pos(s["line"], s["character"])
            b = self._pos(e["line"], e["character"])
            if a == b:
                b = min(a + 1, len(self.get_text()))
            if unused_on and core.is_unused_diag(d):
                tag = "d_unused"
            else:
                tag = "d_err" if d.get("severity", 1) == 1 else "d_warn"
            ranges.append((a, b, tag))
        self._diag_ranges = ranges
        self.apply_overlays()

    def apply_overlays(self):
        from PySide6.QtWidgets import QTextEdit
        sel = []

        def add(a, b, bg=None, fg=None, underline=False):
            if a >= b:
                return
            s = QTextEdit.ExtraSelection()
            c = QTextCursor(self.text.document())
            c.setPosition(a)
            c.setPosition(b, QTextCursor.KeepAnchor)
            s.cursor = c
            f = QTextCharFormat()
            if bg:
                f.setBackground(QColor(bg))
            if fg:
                f.setForeground(QColor(fg))
            if underline:
                f.setFontUnderline(True)
            s.format = f
            sel.append(s)

        for a, b, tag in self._diag_ranges:
            if tag == "d_err":
                add(a, b, bg="#5a1d1d")
            elif tag == "d_warn":
                add(a, b, bg="#4d3f12")
            else:
                add(a, b, fg="#7c7c7c", underline=True)
        for a, b in self._matches[:5000]:
            add(a, b, bg="#5c4a1a")
        pair = getattr(self, "_brk_pair", None)
        if pair:
            bad = getattr(self, "_brk_bad", False)
            # _brk_pair e' ((a,b),(c,d)) se trovata, (a,b) se non trovata
            if bad:
                add(pair[0], pair[1], bg="#7a2f2f")
            else:
                for a, b in pair:
                    add(a, b, bg="#3f5a7a")
        if self._link:
            add(self._link[0], self._link[1], fg="#4fc1ff", underline=True)
        pc = getattr(self, "_brk_sel", None)
        if pc and self.pc_line:
            add(pc[0], pc[1], bg="#4a4a1f")
        # folded blocks: hide inner lines (fg == background -> invisible text)
        for ln in self._hidden_lines:
            r = self._line_range(ln)
            if r and r[1] > r[0]:
                add(r[0], r[1], bg="#1e1e1e", fg="#1e1e1e")
        self.text.setExtraSelections(sel)
