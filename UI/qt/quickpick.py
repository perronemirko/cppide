"""Ricerca rapida (Ctrl+P file, Ctrl+T simboli) per la UI Qt di CppIDE. Portata da UI/tk/app.py."""
from PySide6.QtCore import Qt, QTimer
from PySide6.QtWidgets import QDialog, QHBoxLayout, QLabel, QLineEdit, QListWidget, QVBoxLayout


class QuickPick(QDialog):
    """Ricerca rapida: campo di testo + elenco.
    search(testo, deliver) chiama deliver(elementi, suggerimento) anche in modo asincrono, con
    elementi = [(etichetta, dati)]; on_pick(dati) viene chiamato alla scelta."""

    def __init__(self, app, title, search, on_pick, delay=60):
        super().__init__(app)
        self.search, self.on_pick, self.delay = search, on_pick, delay
        self.setWindowTitle(title)
        w = max(520, min(900, app.width() - 200))
        self.resize(w, 430)
        v = QVBoxLayout(self)
        self.ent = QLineEdit()
        self.ent.setFont(app.fonts["editor"])
        v.addWidget(self.ent)
        self.lb = QListWidget()
        self.lb.setFont(app.fonts["problems"])
        pal = self.lb.palette()
        from PySide6.QtGui import QColor, QPalette
        pal.setColor(QPalette.ColorRole.Base, QColor("#252526"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        pal.setColor(QPalette.ColorRole.Highlight, QColor("#094771"))
        self.lb.setPalette(pal)
        v.addWidget(self.lb, 1)
        self.hint = QLabel("")
        v.addWidget(self.hint)
        self.items, self._tok, self._job = [], 0, None
        self.ent.textChanged.connect(lambda _t: self._soon())
        self.ent.returnPressed.connect(self._pick)
        self.lb.itemDoubleClicked.connect(lambda _i: self._pick())
        self.keyPressEvent = self._key
        self.ent.setFocus()
        self.show()
        self.raise_()
        self.activateWindow()
        self._run()

    def _key(self, e):
        from PySide6.QtCore import QKeyEvent
        if isinstance(e, QKeyEvent):
            key = e.key()
            if key == Qt.Key_Escape:
                self.close()
                return
            if key in (Qt.Key_Down, Qt.Key_PageDown):
                d = 10 if key == Qt.Key_PageDown else 1
            elif key in (Qt.Key_Up, Qt.Key_PageUp):
                d = -10 if key == Qt.Key_PageUp else -1
            else:
                return
            if self.items:
                i = max(0, min(len(self.items) - 1, self.lb.currentRow() + d))
                self.lb.setCurrentRow(i)
                e.accept()
                return
        super().keyPressEvent(e)

    def _soon(self):
        if self._job:
            self._job.stop()
        if self.delay:
            self._job = QTimer(self)
            self._job.setSingleShot(True)
            self._job.timeout.connect(self._run)
            self._job.start(self.delay)
        else:
            self._run()

    def _run(self):
        self._job = None
        self._tok += 1
        tok = self._tok
        q = self.ent.text()
        self.search(q, lambda items, hint="": self._deliver(items, hint, tok))

    def _deliver(self, items, hint, tok):
        if tok != self._tok or not self.isVisible():
            return
        self.items = items
        self.lb.clear()
        from . import core as _c
        _c.keep_none(len(items))  # bilanciare the leaked DECREF of None by addItem (PySide6 bug)
        for label, _data in items:
            self.lb.addItem(label)
        if items:
            self.lb.setCurrentRow(0)
        self.hint.setText(hint or (f"{len(items)} risultati" if items else "nessun risultato"))

    def _pick(self):
        row = self.lb.currentRow()
        if row < 0 and self.items:
            row = 0
        if row < 0:
            return
        data = self.items[row][1]
        self.close()
        self.on_pick(data)

    def closeEvent(self, e):
        if self._job:
            self._job.stop()
            self._job = None
        super().closeEvent(e)
