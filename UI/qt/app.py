"""Finestra principale della UI Qt (PySide6) di CppIDE.

Porta in Qt TUTTE le funzionalita' del backend Tkinter (UI/tk/app.py):
  - editor a schede con numeri di riga, syntax highlighting, breakpoint nel gutter
  - client LSP (clangd): completamento, diagnostica, vai alla definizione, tooltip,
    trova riferimenti, rinomina simbolo, correzioni rapide, formattazione clang-format
  - evidenziazione variabili non usate; build CMake con output cliccabile ed Esegui (F5)
  - Trova/Sostituisci nel file e cerca nel progetto (ripgrep); pannello Struttura;
    scheda Help con la documentazione Javadoc/Doxygen
  - Ctrl+/ commenta, chiusura automatica parentesi/virgolette, parentesi corrispondente
  - pulsante di chiusura su ogni scheda; riapre l'ultimo progetto e i file della sessione
  - Nuovo file/classe/cartella, Salva con nome, menu contestuali, Ctrl+P apri file,
    Ctrl+T cerca simbolo, F4 header<->sorgente, ricarica dei file modificati fuori dall'IDE
  - debugger via DAP (lldb-dap o gdb >= 14): breakpoint, F8/F10/F11/Shift+F11, stack,
    variabili, valutazione espressioni, tooltip con i valori
  - terminale integrato (Ctrl+`), Git (stato nell'albero, diff, stage, commit),
    pannello Test (ctest/GoogleTest)
  - sanitizer e tipo di build dal menu Build; chat AI verso server OpenAI-compatible

Uso: python3 main.py --ui qt [cartella_progetto]   (oppure auto se PySide6 e' installato)
"""
import codecs
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import threading
import time
import traceback
import urllib.request
from pathlib import Path

from PySide6.QtCore import Qt, QEvent, QTimer, QKeyCombination
from PySide6.QtGui import QAction, QFont, QKeySequence, QShortcut
from PySide6.QtWidgets import (QApplication, QCheckBox, QComboBox, QFileDialog, QHBoxLayout,
                               QInputDialog, QLabel, QLineEdit, QListWidget, QMainWindow, QMessageBox,
                               QPlainTextEdit, QPushButton, QSplitter, QTabWidget, QTextBrowser,
                               QTextEdit, QTreeWidget, QVBoxLayout, QWidget)

from . import core
from .editor import Editor
from .lsp_client import LspClient
from .mixins_debug import DebugMixin
from .mixins_term import TermMixin
from .mixins_panels import GitMixin, TestMixin, AsmMixin
from .mixins_diagram import DiagramMixin
from .mixins_files import FilesMixin
from .mixins_build import BuildMixin


class _Status:
    """Proxy per la barra di stato (stessa interfaccia status.set del backend Tk)."""

    def __init__(self, win):
        self.win = win

    def set(self, text=""):
        self.win.statusBar().showMessage(str(text))


class App(BuildMixin, FilesMixin, AsmMixin, TestMixin, GitMixin, TermMixin, DebugMixin, DiagramMixin, QMainWindow):
    def __init__(self, folder=None):
        super().__init__()
        self.setWindowTitle("CppIDE")
        self.resize(1450, 880)
        self.cfg = core.load_config()
        self.root_dir = None
        self.lsp = None
        self.editors = {}
        self.diags = {}
        self.prob_items = []
        self.nav = []       # posizioni da cui siamo partiti (per "indietro")
        self.nav_fwd = []   # posizioni lasciate tornando indietro (per "avanti")
        self.history = [{"role": "system", "content": core.SYSTEM_PROMPT}]
        self.ai_busy = False
        self.job = None           # processo di build/esecuzione in corso (o True mentre parte)
        self.job_stopped = False
        self.dbg_init()
        self.term_init()
        self.git_init()
        self.test_init()
        self.asm_init()
        self.diagram_init()
        self._cdb_cache = None
        self._outline_token = 0
        self._outline_sig = None
        self._outline_pos = {}
        self.search_items = []
        self.zoom = {**core.DEFAULT_ZOOM, **self.cfg.get("zoom", {})}
        self._zoom_save = None
        mono, sans = "DejaVu Sans Mono", "DejaVu Sans"
        self.fonts = {k: QFont(mono if k in ("editor", "problems", "output", "diagram") else sans, self.zoom[k])
                      for k in core.DEFAULT_ZOOM}
        self.help_fonts = [QFont(mono, self.zoom["help"], QFont.Bold),
                           QFont(sans, self.zoom["help"], QFont.Bold)]
        self.status = _Status(self)
        self._build_ui()
        QTimer.singleShot(30, self._pump)
        self._autosave_timer = QTimer(self)
        self._autosave_timer.timeout.connect(self._autosave_tick)
        self._autosave_timer.start(core.AUTOSAVE_MS)
        last = self.cfg.get("last_project", "")
        folder = folder or (last if last and os.path.isdir(last) else None)
        if folder:
            self.open_folder(folder)  # avvia anche clangd e riapre i file della sessione
        else:
            self.start_lsp()
        QTimer.singleShot(800, self.offer_recovery)

    def _pump(self):
        """Svuota la coda dei thread (Qt non e' thread-safe)."""
        try:
            while True:
                fn, args = core.UI.get_nowait()
                try:
                    fn(*args)
                except Exception:
                    traceback.print_exc()
        except KeyboardInterrupt:  # Ctrl+C: quit the app cleanly
            self.close()
            return
        except Exception:  # queue.Empty
            pass
        QTimer.singleShot(30, self._pump)

    def _ed(self, fn):
        ed = self.current_editor()
        if ed:
            fn(ed)

    def _resolve(self, p):
        return str(Path(p).resolve())

    # --- UI -----------------------------------------------------------------
    def _build_ui(self):
        self._build_menus()
        self._build_toolbar()

        outer = QSplitter(Qt.Horizontal)

        # sinistra: albero file + struttura del file
        self.left_nb = QTabWidget()
        left = QWidget()
        lv = QVBoxLayout(left)
        lv.setContentsMargins(0, 0, 0, 0)
        self.tree = QTreeWidget()
        self.tree.setHeaderHidden(True)
        self.tree.setFont(self.fonts["tree"])
        self.tree.itemExpanded.connect(lambda _i: self._tree_open())
        self.tree.itemDoubleClicked.connect(lambda _i, _c: self._tree_dbl())
        self.tree.setContextMenuPolicy(Qt.CustomContextMenu)
        self.tree.customContextMenuRequested.connect(self._tree_menu)
        lv.addWidget(self.tree)
        self.left_nb.addTab(left, "File")
        self.outline_frame = QWidget()
        ov = QVBoxLayout(self.outline_frame)
        ov.setContentsMargins(0, 0, 0, 0)
        self.outline = QTreeWidget()
        self.outline.setHeaderHidden(True)
        self.outline.setFont(self.fonts["tree"])
        self.outline.itemClicked.connect(lambda _i, _c: self._outline_click())
        ov.addWidget(self.outline)
        self.left_nb.addTab(self.outline_frame, "Struttura")
        self.left_nb.currentChanged.connect(lambda _i: self.update_outline())
        outer.addWidget(self.left_nb)

        # centro: editor + pannello inferiore
        center = QSplitter(Qt.Vertical)
        center.addWidget(self._central_holder)
        center.setStretchFactor(0, 0)
        self.nb = QTabWidget()
        self.nb.setTabsClosable(True)
        self.nb.tabCloseRequested.connect(lambda _i: self.close_tab())
        self.nb.currentChanged.connect(self._tab_changed)
        center.addWidget(self.nb)
        self.bottom = QTabWidget()
        pf = QWidget()
        pv = QVBoxLayout(pf)
        pv.setContentsMargins(0, 0, 0, 0)
        self.prob = QListWidget()
        self.prob.setFont(self.fonts["problems"])
        self.prob.itemDoubleClicked.connect(lambda _i: self._prob_click())
        pv.addWidget(self.prob)
        self.bottom.addTab(pf, "Problemi")
        of = QWidget()
        ov2 = QVBoxLayout(of)
        ov2.setContentsMargins(0, 0, 0, 0)
        self.out = QTextEdit()
        self.out.setReadOnly(True)
        self.out.setFont(self.fonts["output"])
        pal = self.out.palette()
        from PySide6.QtGui import QColor, QPalette
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        self.out.setPalette(pal)
        ov2.addWidget(self.out)
        self.bottom.addTab(of, "Output")
        self.out_frame = of
        hf = QWidget()
        hv = QVBoxLayout(hf)
        hv.setContentsMargins(0, 0, 0, 0)
        self.helpbox = QTextBrowser()
        self.helpbox.setFont(self.fonts["help"])
        pal2 = self.helpbox.palette()
        pal2.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal2.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        self.helpbox.setPalette(pal2)
        self.helpbox.anchorClicked.connect(self._help_click)
        hv.addWidget(self.helpbox)
        self.bottom.addTab(hf, "Help")
        # scheda Cerca: ricerca nel progetto (ripgrep) e risultati di "Trova riferimenti"
        self.search_frame = QWidget()
        sv = QVBoxLayout(self.search_frame)
        top = QHBoxLayout()
        self.search_ent = QLineEdit()
        self.search_ent.returnPressed.connect(self.project_search)
        top.addWidget(self.search_ent, 1)
        self.search_re = QCheckBox("Regex")
        top.addWidget(self.search_re)
        bs = QPushButton("Cerca")
        bs.clicked.connect(self.project_search)
        top.addWidget(bs)
        sv.addLayout(top)
        self.found = QListWidget()
        self.found.setFont(self.fonts["problems"])
        self.found.itemDoubleClicked.connect(lambda _i: self._found_click())
        sv.addWidget(self.found, 1)
        self.bottom.addTab(self.search_frame, "Cerca")
        self.debug_frame = self._build_debug()
        self.bottom.addTab(self.debug_frame, "Debug")
        self.term_frame = self._build_term()
        self.bottom.addTab(self.term_frame, "Terminale")
        self.git_frame = self._build_git()
        self.bottom.addTab(self.git_frame, "Git")
        self.test_frame = self._build_test()
        self.bottom.addTab(self.test_frame, "Test")
        self.asm_frame = self._build_asm()
        self.bottom.addTab(self.asm_frame, "Assembly")
        self.diagram_frame = self._build_diagram()
        self.bottom.addTab(self.diagram_frame, "Diagram")
        self.bottom.currentChanged.connect(lambda _i: self._bottom_tab())
        center.addWidget(self.bottom)
        center.setStretchFactor(1, 8)
        center.setStretchFactor(2, 1)
        outer.addWidget(center)

        # destra: chat AI
        outer.addWidget(self._build_ai(outer))
        outer.setStretchFactor(0, 1)
        outer.setStretchFactor(1, 6)
        outer.setStretchFactor(2, 2)
        self.setCentralWidget(outer)

        sb = self.statusBar()
        self.fileinfo_var = QLabel("")
        sb.addPermanentWidget(self.fileinfo_var)

        # zoom: Ctrl + rotella su ogni sezione; Ctrl +/-/0 sulla sezione col focus
        zw = {"tree": (self.tree, self.outline),
              "problems": (self.prob, self.found),
              "output": (self.out, self.dbg_con, self.term, self.git_diff, self.test_det, self.asm_text),
              "chat": (self.chat, self.inp), "help": (self.helpbox,),
              "diagram": (self.diagram_canvas, self.diagram_info_panel)}
        self.zoom_widgets = {id(w): sec for sec, ws in zw.items() for w in ws}
        for ws in zw.values():
            for w in ws:
                w.installEventFilter(self)
        for seq, d in (("Ctrl+=", 1), ("Ctrl+-", -1), ("Ctrl+0", 0)):
            sc = QShortcut(QKeySequence(seq), self)
            sc.activated.connect(lambda _a=False, dd=d: self._zoom_key(dd))

        # scorciatoie globali
        def gk(seq, fn):
            sc = QShortcut(QKeySequence(seq), self)
            sc.setContext(Qt.WindowShortcut)
            sc.activated.connect(fn)
            return sc

        gk("Ctrl+S", lambda: self.save())
        gk("Ctrl+O", lambda: self.open_file_dialog())
        gk("Ctrl+W", lambda: self.close_tab())
        gk("F5", lambda: self.run_target())
        gk("Shift+F5", lambda: self.stop_job())
        gk("F6", lambda: self.cmake_configure())
        gk("F7", lambda: self.cmake_build())
        sc = QShortcut(QKeyCombination(Qt.KeyboardModifier.ControlModifier, Qt.Key_AsciiTilde), self)
        sc.activated.connect(lambda: self.term_focus())
        gk("F8", lambda: self.dbg_cmd("continue"))
        gk("F10", lambda: self.dbg_cmd("next"))
        gk("F11", lambda: self.dbg_cmd("stepIn"))
        gk("Shift+F11", lambda: self.dbg_cmd("stepOut"))
        gk("Ctrl+Shift+F", lambda: self.focus_search())
        gk("Alt+Left", lambda: self.nav_back())
        gk("Alt+Right", lambda: self.nav_forward())

        def _global(fn):  # nella chat Ctrl+N/P muovono il cursore come in Emacs
            sc = QShortcut(QKeySequence(""), self)
            return sc

        gk("Ctrl+P", lambda: None if self.focusWidget() is getattr(self, "inp", None) else self.quick_open())
        gk("Ctrl+T", lambda: None if self.focusWidget() is getattr(self, "inp", None) else self.quick_symbol())
        gk("Ctrl+N", lambda: None if self.focusWidget() is getattr(self, "inp", None) else self.new_file())
        gk("Ctrl+Shift+S", lambda: self.save_as())
        gk("F4", lambda: self.switch_header_source())

        self.files_init_ui()

    def _build_menus(self):
        mb = self.menuBar()
        f = mb.addMenu("&File")
        f.addAction("Apri cartella...", self.open_folder)
        f.addAction("Apri file...  Ctrl+O", self.open_file_dialog)
        f.addAction("Nuovo file...  Ctrl+N", self.new_file)
        f.addAction("Nuova classe...", self.new_class)
        f.addAction("Nuova cartella...", self.new_folder)
        f.addSeparator()
        f.addAction("Apri file veloce...  Ctrl+P", self.quick_open)
        f.addAction("Cerca simbolo nel progetto...  Ctrl+T", self.quick_symbol)
        f.addSeparator()
        f.addAction("Salva  Ctrl+S", self.save)
        f.addAction("Salva con nome...  Ctrl+Shift+S", self.save_as)
        f.addAction("Chiudi scheda  Ctrl+W", self.close_tab)
        f.addSeparator()
        f.addAction("Esci", self.on_close)

        em = mb.addMenu("&Modifica")
        em.addAction("Trova  Ctrl+F", lambda: self._ed(lambda e: e.show_find(False)))
        em.addAction("Sostituisci  Ctrl+H", lambda: self._ed(lambda e: e.show_find(True)))
        em.addAction("Cerca nel progetto  Ctrl+Shift+F", self.focus_search)
        em.addAction("Passa a header/sorgente  F4", self.switch_header_source)
        em.addSeparator()
        em.addAction("Trova riferimenti  Shift+F12", lambda: self._ed(lambda e: e.find_refs()))
        em.addAction("Rinomina simbolo  F2", lambda: self._ed(lambda e: e.rename()))
        em.addAction("Correzioni rapide  Ctrl+.", lambda: self._ed(lambda e: e.quick_fix()))
        em.addSeparator()
        em.addAction("Formatta (selezione o file)  Ctrl+Shift+I", lambda: self._ed(lambda e: e.format()))
        em.addAction("Commenta/decommenta  Ctrl+/", lambda: self._ed(lambda e: e.toggle_comment()))

        b = mb.addMenu("&Build")
        b.insertAction(b.actions()[0] if b.actions() else None,
                       QAction("Esegui test (ctest)", self))
        b.actions()[-1].triggered.connect(lambda: self.test_run())
        b.addAction("Esegui  F5", self.run_target)
        b.addAction("Ferma  Shift+F5", self.stop_job)
        b.addSeparator()
        b.addAction("Configura CMake  F6", self.cmake_configure)
        b.addAction("Compila  F7", self.cmake_build)
        b.addSeparator()
        self.compiler_var = QComboBox()
        for key, (label, _bd, _cc) in core.COMPILERS.items():
            ok = key == "auto" or shutil.which(key)
            self.compiler_var.addItem(label + ("" if ok else " (non installato)"), key)
            if not ok:
                self.compiler_var.setItemData(self.compiler_var.count() - 1, False, Qt.UserRole)
        self.compiler_var.setCurrentIndex(self.compiler_var.findData(self.cfg["compiler"]))
        self.compiler_var.currentIndexChanged.connect(lambda _i: self.set_compiler())
        cm = b.addMenu("Compilatore")
        for i in range(self.compiler_var.count()):
            act = QAction(self.compiler_var.itemText(i), cm)
            act.setData(self.compiler_var.itemData(i))
            if not self.compiler_var.itemData(i, Qt.UserRole):
                act.setEnabled(False)
            act.triggered.connect(lambda _c=False, idx=i: (self.compiler_var.setCurrentIndex(idx), self.set_compiler()))

        self.san_var = QComboBox()
        for key, (label, _sfx, _val) in core.SANITIZERS.items():
            self.san_var.addItem(label, key)
        self.san_var.setCurrentIndex(self.san_var.findData(self.san_key()))
        sm = b.addMenu("Sanitizer")
        for i in range(self.san_var.count()):
            act = sm.addAction(self.san_var.itemText(i))
            act.setData(self.san_var.itemData(i))
            act.triggered.connect(lambda _c=False, idx=i: (self.san_var.setCurrentIndex(idx), self.set_sanitizer()))

        self.type_var = QComboBox()
        for bt in core.BUILD_TYPES:
            self.type_var.addItem(bt, bt)
        self.type_var.setCurrentIndex(self.type_var.findData(self.cfg.get("build_type", "Debug")))
        tm = b.addMenu("Tipo di build")
        for i in range(self.type_var.count()):
            act = tm.addAction(self.type_var.itemText(i))
            act.setData(self.type_var.itemData(i))
            act.triggered.connect(lambda _c=False, idx=i: (self.type_var.setCurrentIndex(idx), self.set_build_type()))

        dm = mb.addMenu("&Debug")
        dm.addAction("Avvia / Continua  F8", lambda: self.dbg_cmd("continue"))
        dm.addAction("Passo sopra  F10", lambda: self.dbg_cmd("next"))
        dm.addAction("Passo dentro  F11", lambda: self.dbg_cmd("stepIn"))
        dm.addAction("Passo fuori  Shift+F11", lambda: self.dbg_cmd("stepOut"))
        dm.addAction("Pausa", lambda: self.dbg_cmd("pause"))
        dm.addAction("Ferma  Shift+F5", self.stop_job)
        dm.addSeparator()
        dm.addAction("Imposta/rimuovi breakpoint  F9", lambda: self._ed(lambda e: e.toggle_bp()))
        dm.addAction("Rimuovi tutti i breakpoint", self.dbg_clear_bps)
        self.adapter_var = QComboBox()
        for key, label in (("auto", "Automatico (lldb-dap, poi gdb)"), ("lldb-dap", "lldb-dap"), ("gdb", "gdb (>= 14)")):
            self.adapter_var.addItem(label, key)
        self.adapter_var.setCurrentIndex(self.adapter_var.findData(self.cfg.get("debug_adapter", "auto")))
        am = dm.addMenu("Adattatore")
        for i in range(self.adapter_var.count()):
            act = am.addAction(self.adapter_var.itemText(i))
            act.setData(self.adapter_var.itemData(i))
            act.triggered.connect(lambda _c=False, idx=i: (self.adapter_var.setCurrentIndex(idx), self.set_adapter()))

        gm = mb.addMenu("&Git")
        gm.addAction("Aggiorna stato", self.git_refresh)
        gm.addAction("Diff del file corrente", self.git_show_current)
        gm.addAction("Stage di tutto", lambda: (self.git_list.clearSelection(), self.git_stage()))
        gm.addAction("Commit...", lambda: (self.bottom.setCurrentWidget(self.git_frame),
                                           self.git_msg_entry.setFocus()))

        tmn = mb.addMenu("&Strumenti")
        tmn.addAction("Terminale  Ctrl+`", self.term_focus)
        tmn.addAction("Riavvia il terminale", self.term_restart)

        s = mb.addMenu("&Impostazioni")
        self.unused_var = QAction("Evidenzia variabili non usate", s, checkable=True,
                                   checked=bool(self.cfg.get("unused_vars", True)))
        self.unused_var.toggled.connect(lambda _c: self.toggle_unused())
        self.fmt_var = QAction("Formatta al salvataggio (clang-format)", s, checkable=True,
                               checked=bool(self.cfg.get("format_on_save", False)))
        self.fmt_var.toggled.connect(lambda _c: self.toggle_fmt())
        self.diagram_var = QAction("Diagramma visivo delle funzioni", s, checkable=True,
                                   checked=bool(self.cfg.get("diagram_enabled", True)))
        self.diagram_var.toggled.connect(lambda _c: self.diagram_toggle())
        asm_act = s.addAction("Assembly in tempo reale (usa CPU)")
        asm_act.setCheckable(True)
        asm_act.setChecked(bool(self.cfg.get("asm_enabled", False)))
        asm_act.toggled.connect(lambda _c: self.asm_toggle())
        s.addSeparator()
        s.addAction("Server AI / clangd...", self.settings)

    def _build_toolbar(self):
        tb = QWidget()
        h = QHBoxLayout(tb)
        h.setContentsMargins(4, 3, 4, 3)
        h.addWidget(QLabel("Target:"))
        self.target_box = QComboBox()
        self.target_box.setEditable(False)
        self.target_box.setMinimumWidth(180)
        h.addWidget(self.target_box)
        h.addWidget(QLabel("Argomenti:"))
        self.args_entry = QLineEdit()
        self.args_entry.setMinimumWidth(260)
        self.args_entry.returnPressed.connect(lambda: self.run_target())
        h.addWidget(self.args_entry, 1)
        b1 = QPushButton("▶ Esegui (F5)")
        b1.clicked.connect(lambda: self.run_target())
        b2 = QPushButton("■ Ferma")
        b2.clicked.connect(self.stop_job)
        b3 = QPushButton("Compila (F7)")
        b3.clicked.connect(self.cmake_build)
        h.addWidget(b1)
        h.addWidget(b2)
        h.addWidget(b3)
        for label, cmd in (("Debug (F8)", "continue"), ("Sopra (F10)", "next"), ("Dentro (F11)", "stepIn"),
                           ("Fuori", "stepOut")):
            bb = QPushButton(label)
            bb.clicked.connect(lambda _c=False, cc=cmd: self.dbg_cmd(cc))
            h.addWidget(bb)
        # la toolbar va sopra lo splitter centrale: la aggiungo al layout della central widget
        cw = QWidget()
        cv = QVBoxLayout(cw)
        cv.setContentsMargins(0, 0, 0, 0)
        cv.setSpacing(0)
        cv.addWidget(tb)
        self._toolbar_widget = tb
        self._central_holder = cw

    def _build_ai(self, parent):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(4, 4, 4, 4)
        v.addWidget(QLabel("Assistente AI"))
        self.chat = QTextEdit()
        self.chat.setReadOnly(True)
        self.chat.setFont(self.fonts["chat"])
        pal = self.chat.palette()
        from PySide6.QtGui import QColor, QPalette
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        self.chat.setPalette(pal)
        v.addWidget(self.chat, 1)
        self.use_ctx = QCheckBox("Includi file/selezione corrente + errori")
        self.use_ctx.setChecked(True)
        v.addWidget(self.use_ctx)
        self.inp = QPlainTextEdit()
        self.inp.setFont(self.fonts["chat"])
        self.inp.setFixedHeight(90)
        self.inp.installEventFilter(self)
        v.addWidget(self.inp)
        row = QHBoxLayout()
        b1 = QPushButton("Invia (Ctrl+Invio)")
        b1.clicked.connect(self.ai_send)
        b2 = QPushButton("Inserisci codice")
        b2.clicked.connect(self.ai_insert)
        b3 = QPushButton("Nuova chat")
        b3.clicked.connect(self.ai_reset)
        row.addWidget(b1)
        row.addWidget(b2)
        row.addWidget(b3)
        v.addLayout(row)
        return f

    def _bottom_tab(self):
        if self.bottom.currentWidget() == self.term_frame:  # il terminale parte alla prima apertura
            self.term_start()
            self.term.setFocus()
        elif self.bottom.currentWidget() == self.asm_frame:  # l'assembly si compila solo a scheda visibile
            self.asm_refresh()
        elif self.bottom.currentWidget() == self.diagram_frame:  # il diagramma si aggiorna alla scheda visibile
            self.diagram_refresh()

    def _tab_changed(self, _i):
        self.update_help()
        self.update_outline()
        self.asm_refresh()
        self.diagram_refresh()
        self.update_fmt()

    # --- zoom ----------------------------------------------------------------
    def eventFilter(self, obj, e):
        if obj is getattr(self, "inp", None) and e.type() == QEvent.KeyPress:
            if e.key() in (Qt.Key_Return, Qt.Key_Enter) \
                    and bool(e.modifiers() & Qt.ControlModifier):
                self.ai_send()
                return True
        if e.type() == QEvent.Wheel:
            mods = e.modifiers()
            if bool(mods & Qt.ControlModifier):
                sec = self.zoom_widgets.get(id(obj))
                if sec:
                    d = 1 if e.angleDelta().y() > 0 else -1
                    self.zoom_step(sec, d)
                    return True
        return super().eventFilter(obj, e)

    def _zoom_key(self, d):
        w = self.focusWidget()
        sec = None
        while w is not None:
            if isinstance(w, Editor):
                sec = "editor"
                break
            s = self.zoom_widgets.get(id(w))
            if s:
                sec = s
                break
            w = w.parent()
        if sec:
            self.zoom_step(sec, d)

    def zoom_step(self, sec, d):
        n = core.DEFAULT_ZOOM[sec] if d == 0 else self.zoom[sec] + d
        n = max(6, min(40, n))
        self.zoom[sec] = n
        f = QFont(self.fonts[sec])
        f.setPointSize(n)
        self.fonts[sec] = f
        if sec == "editor":
            for ed in self.editors.values():
                ed.text.setFont(f)
                ed.update_lines()
        elif sec == "help":
            for hf in self.help_fonts:
                hf.setPointSize(n)
        elif sec == "diagram":
            self.diagram_canvas.update()  # il canvas si ridisegna con la nuova font
        self.status.set("Zoom %s: %d pt   (Ctrl+rotella, Ctrl+0 = reset)" % (core.ZOOM_NAMES[sec], n))
        self.cfg["zoom"] = dict(self.zoom)
        if self._zoom_save:
            self._zoom_save.stop()
        self._zoom_save = QTimer(self)
        self._zoom_save.setSingleShot(True)
        self._zoom_save.timeout.connect(lambda: core.save_config(self.cfg))
        self._zoom_save.start(600)

    # --- cartelle e file ------------------------------------------------------
    def open_folder(self, path=None):
        if not path:
            path = QFileDialog.getExistingDirectory(self, "Apri cartella", self.root_dir or os.path.expanduser("~"))
        if not path:
            return
        path = os.path.abspath(path)
        if self.root_dir and self.root_dir != path:  # cambio progetto: salva la sessione e chiudi le schede
            self.save_session()
            for ed in list(self.editors.values()):
                self.close_tab(ed)
        self.root_dir = path
        self.cfg["last_project"] = self.root_dir
        core.save_config(self.cfg)
        self.setWindowTitle("CppIDE - %s" % os.path.basename(path.rstrip(os.sep)))
        self.tree_reload()
        rc = self.cfg.get("run_cfg", {}).get(self.root_dir, {})
        self.target_box.setCurrentIndex(self.target_box.findText(rc.get("target", "")) if rc.get("target") else 0)
        self.args_entry.setText(rc.get("args", ""))
        self.refresh_targets()
        self.start_lsp()
        self.restore_session()
        self.git_refresh()
        self.test_list()

    def open_file_dialog(self):
        p, _f = QFileDialog.getOpenFileName(self, "Apri file", self.root_dir or os.getcwd())
        if p:
            self.open_file(p)

    def open_file(self, path):
        path = self._resolve(path)
        if path in self.editors:
            self.nb.setCurrentWidget(self.editors[path])
            return self.editors[path]
        props = core.editorconfig(path)
        try:
            data, fmt = core.read_file(path, props)
        except (OSError, ValueError) as e:
            QMessageBox.critical(self, "CppIDE", f"{os.path.basename(path)}: {e}")
            return None
        ed = Editor(self, path)
        ed.fmt, ed.ec = fmt, props
        self.nb.addTab(ed, os.path.basename(path))
        self.nb.setCurrentWidget(ed)
        ed.set_text(data)
        ed.highlight_all() if hasattr(ed, "highlight_all") else None
        ed.update_lines()
        self.editors[path] = ed
        for ln in self.cfg.get("breakpoints", {}).get(path, []):
            ed.add_bp(ln)
        ed.gutter.update()
        ed.lsp_open()
        self.update_help(ed)
        self.update_outline(ed)
        ed._mtime = core._mtime(path)
        ed.text.setFocus()
        self.update_fmt()
        if fmt.mixed:
            self.status.set(f"{os.path.basename(path)}: fine riga miste, al salvataggio diventano tutte "
                            f"{fmt.label.split()[-1]}")
        elif fmt.enc not in ("utf-8", "utf-16-le", "utf-16-be"):
            self.status.set(f"{os.path.basename(path)} non e' UTF-8: lo leggo come {fmt.enc} e lo salvo uguale")
        return ed

    def current_editor(self):
        w = self.nb.currentWidget()
        return w if isinstance(w, Editor) else None

    def refresh_tab(self, ed):
        i = self.nb.indexOf(ed)
        if i >= 0:
            self.nb.setTabText(i, os.path.basename(ed.path) + (" ●" if ed.dirty else ""))

    def update_fmt(self):
        ed = self.current_editor()
        self.fileinfo_var.setText(ed.fmt.label if ed else "")

    # --- salvataggio automatico dei buffer modificati e recupero dopo un crash
    def _autosave_tick(self):
        try:
            for ed in list(self.editors.values()):
                if ed.dirty and getattr(ed, "_rec_n", None) != ed._edits_n:
                    core.recovery_write(ed.path, ed.get_text())
                    ed._rec_n = ed._edits_n
        except Exception:
            traceback.print_exc()

    def offer_recovery(self):
        """All'avvio: ripropone i buffer non salvati di una sessione finita male (o chiusa senza salvare)."""
        todo = []
        for d in core.recovery_list():
            p = d["path"]
            try:
                disk, _ = core.read_file(p)
            except (OSError, ValueError):
                core.recovery_drop(p)  # il file non c'e' piu'
                continue
            if disk == d["text"]:
                core.recovery_drop(p)  # gia' identico a quello su disco
                continue
            todo.append((d, core._mtime(p) != d.get("base_mtime")))
        if not todo:
            return
        lines = [("⚠ " if changed else "• ") + d["path"] for d, changed in todo[:12]]
        more = f"\n… e altri {len(todo) - 12}" if len(todo) > 12 else ""
        warn = "\n\n⚠ = il file e' cambiato anche sul disco dopo l'ultimo salvataggio automatico." \
            if any(c for _, c in todo) else ""
        if QMessageBox.question(
                self, "CppIDE", "Ci sono modifiche non salvate dell'ultima sessione:\n\n" + "\n".join(lines) + more +
                               warn + "\n\nRipristinarle?") != QMessageBox.Yes:
            for d, _ in todo:
                core.recovery_drop(d["path"])
            return
        for d, _ in todo:
            ed = self.open_file(d["path"])
            if not ed:
                continue
            ed.set_text(d["text"])
            ed.dirty = True
            ed._edits_n += 1
            self.refresh_tab(ed)
            ed.refresh()
        self.status.set(f"Ripristinati {len(todo)} file con modifiche non salvate")

    def save(self):
        ed = self.current_editor()
        if not ed:
            return
        if self.cfg.get("format_on_save") and self.lsp:
            ed.format(then=lambda: (ed.save(), self.git_soon()))  # formatta con clangd e poi salva
        else:
            ed.save()
            self.git_soon()

    def save_all(self):
        for ed in self.editors.values():
            if ed.dirty:
                ed.save()

    def close_tab(self, ed=None):
        ed = ed or self.current_editor()
        if not ed:
            return
        if ed.dirty:
            ans = QMessageBox.question(
                self, "CppIDE", f"Salvare le modifiche a {os.path.basename(ed.path)}?",
                QMessageBox.Yes | QMessageBox.No | QMessageBox.Cancel)
            if ans == QMessageBox.Cancel:
                return
            if ans == QMessageBox.Yes:
                ed.save()
            else:
                core.recovery_drop(ed.path)
        self.store_bps(ed)
        if self.lsp:
            self.lsp.notify("textDocument/didClose", {"textDocument": {"uri": ed.uri}})
        i = self.nb.indexOf(ed)
        if i >= 0:
            self.nb.removeTab(i)
        self.editors.pop(ed.path, None)
        self.diags.pop(ed.uri, None)
        ed.deleteLater()
        self.refresh_problems()
        self.update_help()
        self.update_outline()

    # --- sessione (file aperti)
    def save_session(self):
        if not self.root_dir:
            return
        files = []
        for i in range(self.nb.count()):
            w = self.nb.widget(i)
            if isinstance(w, Editor):
                line, col = w.cursor_lc()
                files.append([w.path, f"{line}.{col}"])
        for ed in self.editors.values():
            self.store_bps(ed)
        cur = self.current_editor()
        self.cfg.setdefault("sessions", {})[self.root_dir] = {"files": files, "active": cur.path if cur else ""}

    def restore_session(self):
        s = self.cfg.get("sessions", {}).get(self.root_dir)
        if not s:
            return
        for path, pos in s.get("files", []):
            if os.path.isfile(path):
                ed = self.open_file(path)
                if ed:
                    m = re.match(r"(\d+)\.(\d+)", str(pos))
                    if m:
                        line, col = int(m.group(1)), int(m.group(2))
                        c = type(ed.text.textCursor())(ed.text.document())
                        c.setPosition(min(ed._pos(line - 1, col), ed.text.document().characterCount() - 1))
                        ed.text.setTextCursor(c)
        act = s.get("active")
        if act and os.path.isfile(act):
            ed = self.editors.get(self._resolve(act))
            if ed:
                self.nb.setCurrentWidget(ed)

    # --- navigazione indietro/avanti
    def _here(self):
        cur = self.current_editor()
        if not cur:
            return None
        line, col = cur.cursor_lc()
        return (cur.path, f"{line}.{col}")

    def nav_back(self):
        if not self.nav:
            self.status.set("Nessuna posizione precedente")
            return
        here = self._here()
        if here:
            self.nav_fwd.append(here)
        path, pos = self.nav.pop()
        l, c = pos.split(".")
        self.goto(path, int(l), int(c), record=False)

    def nav_forward(self):
        if not self.nav_fwd:
            self.status.set("Nessuna posizione successiva")
            return
        here = self._here()
        if here:
            self.nav.append(here)
        path, pos = self.nav_fwd.pop()
        l, c = pos.split(".")
        self.goto(path, int(l), int(c), record=False)

    def goto(self, path, line, col, record=True):
        if record:
            here = self._here()
            if here:
                self.nav.append(here)
                del self.nav[:-50]
            self.nav_fwd.clear()  # un nuovo salto cancella la cronologia "avanti"
        ed = self.open_file(path)
        if ed:
            c = type(ed.text.textCursor())(ed.text.document())
            c.setPosition(min(ed._pos(line - 1, col), ed.text.document().characterCount() - 1))
            ed.text.setTextCursor(c)
            ed.text.ensureCursorVisible()
            ed.text.setFocus()

    def chat_write(self, text, tag=None):
        from PySide6.QtGui import QColor, QTextCursor, QTextCharFormat
        c = QTextCursor(self.chat.document())
        c.movePosition(QTextCursor.End)
        if tag == "you":
            f = QTextCharFormat()
            f.setForeground(QColor("#4fc1ff"))
            c.insertText(text, f)
        else:
            c.insertText(text)

    def ai_reset(self):
        self.history = [{"role": "system", "content": core.SYSTEM_PROMPT}]
        self.chat.clear()

    def ai_send(self):
        q = self.inp.toPlainText().strip()
        if not q or self.ai_busy:
            return
        self.inp.clear()
        content = q
        ed = self.current_editor()
        if self.use_ctx.isChecked() and ed:
            sel = ed.text.textCursor().selectedText()
            code = sel or ed.get_text()
            content += (f"\n\n{'Selezione' if sel else 'File'}: {os.path.basename(ed.path)}"
                        f"\n```cpp\n{code[:12000]}\n```")
            errs = [f"riga {d['range']['start']['line'] + 1}: {d.get('message', '')}"
                    for d in self.diags.get(ed.uri, []) if d.get("severity", 1) <= 2][:10]
            if errs:
                content += "\n\nDiagnostica del compilatore:\n" + "\n".join(errs)
        self.history.append({"role": "user", "content": content})
        self.chat_write(f"\nTu: {q}\n", "you")
        self.chat_write("\nAI: ")
        self.ai_busy = True
        self._ai_stream(list(self.history))

    def _ai_stream(self, messages):
        cfg = self.cfg
        url = cfg["base_url"].rstrip("/") + "/chat/completions"
        headers = {"Content-Type": "application/json"}
        if cfg["api_key"]:
            headers["Authorization"] = "Bearer " + cfg["api_key"]
        body = json.dumps({"model": cfg["model"], "messages": messages,
                           "stream": True, "temperature": 0.2}).encode()

        def work():
            full = []
            try:
                with urllib.request.urlopen(urllib.request.Request(url, body, headers), timeout=300) as r:
                    for raw in r:
                        line = raw.decode("utf-8", "replace").strip()
                        if not line.startswith("data:"):
                            continue
                        data = line[5:].strip()
                        if data == "[DONE]":
                            break
                        try:
                            delta = json.loads(data)["choices"][0]["delta"].get("content") or ""
                        except (KeyError, IndexError, ValueError):
                            continue
                        if delta:
                            full.append(delta)
                            core.ui(self.chat_write, delta)
            except Exception as e:
                core.ui(self.chat_write, f"\n[errore: {e}]")
            core.ui(self._ai_done, "".join(full))

        threading.Thread(target=work, daemon=True).start()

    def _ai_done(self, text):
        self.ai_busy = False
        if text:
            self.history.append({"role": "assistant", "content": text})
        self.chat_write("\n")

    def ai_insert(self):
        ed = self.current_editor()
        last = next((m["content"] for m in reversed(self.history) if m["role"] == "assistant"), "")
        blocks = re.findall(r"```[\w+#-]*\n(.*?)```", last, re.S)
        if ed and blocks:
            ed.text.textCursor().insertText(blocks[-1])

    def settings(self):
        for key, label in (("base_url", "URL base API (con /v1), es. http://localhost:1234/v1"),
                           ("model", "Nome modello"),
                           ("api_key", "API key (vuota se non serve)"),
                           ("clangd", "Comando clangd")):
            v, ok = QInputDialog.getText(self, "Impostazioni", label, text=self.cfg[key])
            if not ok:
                return
            self.cfg[key] = v.strip()
        core.save_config(self.cfg)
        self.start_lsp()

    def on_close(self):
        dirty = [e for e in self.editors.values() if e.dirty]
        if dirty:
            if QMessageBox.question(
                    self, "CppIDE", "Ci sono modifications non saved. Exit?\n\n"
                    "Ne remains a copy: at the next startup you can restore them.") != QMessageBox.Yes:
                return
            for e in dirty:
                core.recovery_write(e.path, e.get_text())
        self.save_session()
        self.dbg_shutdown()
        self.term_shutdown()
        self.asm_shutdown()
        self.diagram_shutdown()
        if self.job not in (None, True):
            self.stop_job()
        if self.lsp:
            self.lsp.stop()
        core.save_config(self.cfg)
        self.close()
