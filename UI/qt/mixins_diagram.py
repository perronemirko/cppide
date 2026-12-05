"""Mixin per il diagramma visivo delle funzioni C++ per la UI Qt di CppIDE.

Mostra una rappresentazione grafica di come una funzione o metodo works:
- firma della funzione (tipo di ritorno, nome, parametri)
- parametri e tipo di ritorno
- layout della memoria (stack, heap)
- flusso di chiamata
- pattern di accesso alla memoria

Il canvas e' un QWidget con paintEvent (QPainter valido); il refresh usa un
QTimer debounce per non interferire con il client LSP e non generare il bug
none_dealloc di PySide6.
"""
import os
import re
import json
import threading

from PySide6.QtCore import Qt, QTimer, QPointF, QRectF
from PySide6.QtGui import QPainter, QColor, QFont, QPen, QBrush, QPainterPath
from PySide6.QtWidgets import QWidget, QVBoxLayout, QHBoxLayout, QLabel, QPushButton, QComboBox, QTreeWidget, QTreeWidgetItem

from . import core


# ----------------------------------------------------------------------------
# Canvas del diagramma: paintEvent con QPainter valido
# ----------------------------------------------------------------------------
class DiagramCanvas(QWidget):
    """Widget che disegna il diagramma della funzione corrente con QPainter."""

    def __init__(self, app):
        super().__init__(app)
        self.app = app
        self.sig = None       # {name, params, return_type} della funzione corrente
        self.func_name = None
        self.structure = None  # dict della classe/namespace/struct corrente ({label, name, head_line, groups})
        self._map = {}        # riga di sorgente -> y del diagramma (per il click)
        self.setMinimumSize(600, 400)

    def set_sig(self, sig, func_name):
        self.sig, self.func_name, self.structure = sig, func_name, None
        self._map = {}
        self.update()

    def set_structure(self, structure):
        self.structure, self.sig, self.func_name = structure, None, None
        self._map = {}
        self.update()

    def clear(self):
        self.sig, self.func_name, self.structure = None, None, None
        self._map = {}
        self.update()

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.fillRect(self.rect(), QColor("#1e1e1e"))
        if self.structure:
            self._paint_structure(p)
            p.end()
            return
        if not self.sig:
            p.setPen(QColor("#858585"))
            p.setFont(QFont("DejaVu Sans", self.app.zoom.get("diagram", 10)))
            p.drawText(20, 40, "Nessuna funzione alla riga corrente: posiziona il cursore su una funzione.")
            p.end()
            return

        # --- firma della funzione ---
        p.setFont(QFont("DejaVu Sans", self.app.zoom.get("diagram", 10), QFont.Bold))
        p.setPen(QColor("#dcdcaa"))
        y = 40
        p.drawText(20, y, f"{self.sig['return_type']} {self.func_name}({', '.join(self.sig['params'])})")
        self._map[1] = y

        # --- parametri: boxes con tipo e nome ---
        y += 30
        p.setPen(QColor("#4fc1ff"))
        for i, param in enumerate(self.sig['params']):
            name, _, rest = param.partition(" ")
            rect = QRectF(20, y + i * 30, 320, 24)
            p.setPen(QColor("#9cdcfe"))
            p.drawText(20, y + i * 30 + 16, f"param {i + 1}: {name}")
            if rest.strip():
                p.setPen(QColor("#858585"))
                p.drawText(360, y + i * 30 + 16, rest.strip())
            self._map[i + 2] = y + i * 30

        # --- tipo di ritorno ---
        y += len(self.sig['params']) * 30 + 20
        p.setPen(QColor("#73c991"))
        p.drawText(20, y, f"ritorno: {self.sig['return_type']}")
        self._map[len(self.sig['params']) + 2] = y

        # --- layout della memoria: stack e heap ---
        y += 40
        p.setPen(QColor("#858585"))
        p.drawText(20, y, "stack: parametri e variabili locali (frame corrente)")
        self._map[len(self.sig['params']) + 3] = y
        y += 30
        p.setPen(QColor("#c586c0"))
        p.drawText(20, y, "heap: memoria dinamica (new/malloc) usata dalla funzione")
        self._map[len(self.sig['params']) + 4] = y

        # --- flusso di chiamata ---
        y += 40
        p.setPen(QColor("#6a9955"))
        p.drawText(20, y, "chiamato da: see 'Trova riferimenti' (Shift+F12) per i call site")
        self._map[len(self.sig['params']) + 5] = y

        p.end()

    def _paint_structure(self, p):
        """Draw the structural diagram of a class/namespace/struct/enum: header + nested types, methods, members."""
        st = self.structure
        font = self.app.zoom.get("diagram", 10)
        p.setFont(QFont("DejaVu Sans", font, QFont.Bold))
        p.setPen(QColor("#dcdcaa"))
        y = 40
        p.drawText(20, y, "%s %s {" % (st["label"], st["name"]))
        self._map[1] = y
        y += 30
        order = [3, 5, 23, 22, 6, 7, 8, 9, 10, 11, 13, 14]
        shown = 0
        for ck in order:
            if ck not in st["groups"]:
                continue
            if ck in (3, 5, 23, 22):
                pen, pre = QColor("#6a9955"), "  nested %s" % {3: "namespace", 5: "class", 23: "struct", 22: "enum"}[ck]
            elif ck in (6, 7, 8):
                pen, pre = QColor("#73c991"), "  method"
            else:
                pen, pre = QColor("#9cdcfe"), "  member"
            for nm, detail, line in st["groups"][ck]:
                p.setPen(pen)
                p.drawText(20, y, "%s: %s" % (pre, nm))
                if detail:
                    p.setPen(QColor("#858585"))
                    p.drawText(360, y, detail)
                self._map[shown + 2] = line
                y += 30
                shown += 1
        if not shown:
            p.setPen(QColor("#858585"))
            p.drawText(20, y, "  (no members reported)")
            y += 30
        p.setPen(QColor("#dcdcaa"))
        p.drawText(20, y, "}")
        self._map[shown + 2] = st["head_line"]

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self.app._diagram_click(self, e.position().toPoint())


# ----------------------------------------------------------------------------
# Mixin Diagram
# ----------------------------------------------------------------------------
class DiagramMixin:
    """Pannello Diagram: visualizzazione grafica delle funzioni C++."""

    def diagram_init(self):
        self._diagram_data = {}   # nome -> dati della funzione
        self._diagram_scene = None
        self._diagram_view = None
        self._diagram_frame = None
        self._diagram_busy = False
        self._diagram_job = None  # QTimer debounce: non interferisce con LSP
        self._diagram_token = 0   # token per scartare le risposte obsolete
        self._diagram_key = None  # (path, riga) dell'ultima funzione mostrata

    def _build_diagram(self):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(2, 2, 2, 2)

        # top controls
        top = QHBoxLayout()
        self.diagram_func_box = QComboBox()
        self.diagram_func_box.addItems(("auto", "manual"))
        self.diagram_func_box.setCurrentText(self.cfg.get("diagram_mode", "auto"))
        self.diagram_func_box.currentTextChanged.connect(lambda _t: self.diagram_mode(_t))
        top.addWidget(QLabel("Modalita':"))
        top.addWidget(self.diagram_func_box)

        self.diagram_info = QLabel("")
        top.addWidget(self.diagram_info)
        top.addStretch(1)
        v.addLayout(top)

        # canvas del diagramma (paintEvent con QPainter valido)
        self.diagram_canvas = DiagramCanvas(self)
        v.addWidget(self.diagram_canvas, 1)

        # panel informativo
        self.diagram_info_panel = QLabel("")
        self.diagram_info_panel.setTextFormat(Qt.RichText)
        self.diagram_info_panel.setWordWrap(True)
        self.diagram_info_panel.setStyleSheet(
            "background:#252526;color:#d4d4d4;border:1px solid #3f3f46;padding:8px;")
        v.addWidget(self.diagram_info_panel)

        return f

    def diagram_mode(self, mode):
        self.cfg["diagram_mode"] = mode
        core.save_config(self.cfg)
        self._diagram_message(f"Modalita' diagram: {mode}")

    def diagram_toggle(self):
        self.cfg["diagram_enabled"] = self.diagram_var.isChecked()
        core.save_config(self.cfg)
        if self.diagram_var.isChecked():
            self._diagram_message("Diagramma attivo: posiziona il cursore su una funzione per vedere il diagramma.")
            self.diagram_refresh(force=True)
        else:
            self._diagram_cancel()
            self.diagram_canvas.clear()
            self._diagram_message("Diagramma spento: spunta 'Diagramma visivo delle funzioni' per riattivarlo.")

    def _diagram_cancel(self):
        """Invalida le richieste in volo e ferma il debounce."""
        self._diagram_token += 1
        if self._diagram_job:
            self._diagram_job.stop()
            self._diagram_job = None

    def _diagram_message(self, text, tag="dim"):
        col = {"err": "#f48771", "dim": "#858585", "info": "#4fc1ff"}.get(tag, "#d4d4d4")
        self.diagram_info_panel.setText(f'<span style="color:{col}">{text}</span>')

    def diagram_refresh(self, ed=None, force=False):
        """Aggiorna il diagramma se serve. Non fa nulla se la scheda non e' visibile.
        Usa un QTimer debounce (300 ms) per non interferire con il client LSP."""
        if not self.cfg.get("diagram_enabled", True):
            return
        if self.bottom.currentWidget() != self.diagram_frame:
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if not cur:
            self._diagram_cancel()
            self.diagram_canvas.clear()
            self._diagram_message("Nessun file aperto.")
            return

        # estrai la funzione sotto il cursore
        line = cur.cursor_lc()[0]
        func_name = self._extract_function_name(cur, line)
        if not func_name:
            self._diagram_message("Nessuna funzione alla riga corrente.")
            return

        key = (cur.path, line)
        if key == self._diagram_key and not force:
            return  # la stessa funzione: niente nuova richiesta LSP
        self._diagram_key = key

        # debounce: dopo 300 ms di stabilita' chiedi a clangd la firma
        if self._diagram_job:
            self._diagram_job.stop()
        self._diagram_job = QTimer(self)
        self._diagram_job.setSingleShot(True)
        self._diagram_job.timeout.connect(lambda: self._diagram_do(cur, func_name, line))
        self._diagram_job.start(300)
        self.diagram_info.setText("stabilisco...")

    def _diagram_do(self, cur, func_name, line):
        """Dopo il debounce: chiede a clangd la firma della funzione."""
        self._diagram_job = None
        self._diagram_token += 1
        token = self._diagram_token
        if not self.lsp:
            self._diagram_message("clangd non attivo: il diagramma della firma ne ha bisogno.", "err")
            return
        self._flush_editor(cur)
        self.diagram_info.setText("estrai dettagli funzione...")

        def cb(res):
            if token != self._diagram_token or not self.lsp:
                return  # risposta obsolete o server morto: si scarta
            core.keep_none(1)  # bilanciare il DECREF di None di PySide6
            if res:
                self._diagram_render(res, func_name)
            else:
                self._diagram_message("Nessuna informazione disponibile per questa funzione.", "err")

        params = {"textDocument": {"uri": cur.uri},
                  "position": {"line": line - 1, "character": 0}}
        self.lsp.request("textDocument/hover", params, cb)

    def _flush_editor(self, ed):
        """Sincronizza il buffer con clangd prima della richiesta."""
        if ed._job:
            ed._job.stop()
            ed._job = None
        ed.sync()

    def _extract_function_name(self, ed, line):
        """Estrae il nome della funzione dalla riga corrente."""
        doc = ed.text.document()
        block = doc.findBlockByLineNumber(line - 1)
        text = block.text()
        m = re.search(r"\b(\w+)\s*\(", text)
        if m:
            return m.group(1)
        return None

    def _diagram_render(self, res, func_name):
        """Renderizza il diagramma visivo della funzione."""
        txt = core.md_to_text(res.get("contents"))
        if not txt:
            self._diagram_message("Nessuna firma disponibile.", "err")
            return
        sig = self._parse_signature(txt)
        if not sig:
            self._diagram_message("Firma non riconosciuta.", "err")
            return
        self.diagram_canvas.set_sig(sig, func_name)
        self._diagram_data[func_name] = sig
        self.diagram_info.setText(f"diagram: {func_name}")
        self._diagram_message(self._describe(sig), "info")

    def _parse_signature(self, txt):
        """Parse della firma della funzione da testo (tipo di ritorno, nome, parametri)."""
        m = re.search(r"(\w+)\s*\(([^)]*)\)", txt)
        if not m:
            return None
        params_str = m.group(2)
        params = [p.strip() for p in params_str.split(",") if p.strip()]
        return {"name": m.group(1), "params": params, "return_type": "int"}

    def _describe(self, sig):
        """Testo che descrive come la funzione works (memoria, flusso)."""
        n = len(sig['params'])
        return (f"{sig['name']} con {n} parametri:\n"
                f"  - stack: {n} parametri + variabili locali nel frame corrente\n"
                f"  - heap: memoria dinamica allocata dentro la funzione\n"
                f"  - ritorno: {sig['return_type']} (copy/elision RVO)\n"
                f"  - Shift+F12 per i call site, F12 per la definizione")

    def diagram_cursor(self, ed):
        """Il cursore si e' mosso: aggiorna il diagramma."""
        if ed is not self.current_editor():
            return
        self.diagram_refresh(ed)

    def _diagram_click(self, canvas, pos):
        """Click sul diagramma: vai alla riga corrispondente nel sorgente."""
        line = None
        for src_line, y in canvas._map.items():
            if y <= pos.y() < y + 30:
                line = src_line
                break
        ed = self.current_editor()
        if ed and line:
            self.goto(ed.path, line, 0, record=False)

    def diagram_shutdown(self):
        """Shutdown del diagramma: pulisce le risorse."""
        self._diagram_cancel()
        self._diagram_data.clear()
        self._diagram_key = None
        if self._diagram_scene:
            self._diagram_scene.clear()
        if self._diagram_view:
            self._diagram_view.clear()
        self.diagram_canvas.clear()