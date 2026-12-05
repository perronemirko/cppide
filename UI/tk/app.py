"""
Main window of the Tk backend of CppIDE (Tkinter, standard library only).

Backend Tk dell'IDE: contains the whole interface logic. Started from main.py via the UI selector (UI/__init__.py):
    python3 main.py [--ui tk|qt] [cartella_progetto]

The rest of the logic lives in the sibling modules of this package (core, editor, lsp_client, closeable, mixins_*), mirroring the UI/qt/ layout.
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
from .closeable import CloseableNotebook
from .core import AUTOSAVE_MS, BUILD_TYPES, COMPILERS, DEFAULT_ZOOM, DOC_HIDDEN, DOC_LABELS, ERR_RX, HEADER_EXT, KIND_LABELS, SANITIZERS, SYM_GLYPH, SYSTEM_PROMPT, UI, UNUSED_FLAGS, ZOOM_NAMES, _mtime, apply_text_edits, editorconfig, load_config, parse_docs, read_file, recovery_drop, recovery_list, recovery_write, save_config, ui, uri_to_path, write_text_file
from .editor import Editor
from .lsp_client import LspClient
from .mixins_debug import DebugMixin
from .mixins_diagram import DiagramMixin
from .mixins_files import FilesMixin
from .mixins_panels import AsmMixin, GIT_COLORS, GitMixin, TestMixin
from .mixins_term import TermMixin


class App(FilesMixin, AsmMixin, TestMixin, GitMixin, TermMixin, DebugMixin, DiagramMixin, tk.Tk):
    def __init__(self, folder=None):
        super().__init__()
        self.title("CppIDE")
        self.geometry("1450x880")
        self.cfg = load_config()
        self.root_dir = None
        self.lsp = None
        self.editors = {}
        self.diags = {}
        self.prob_items = []
        self.nav = []       # posizioni da cui siamo partiti (per "indietro")
        self.nav_fwd = []   # posizioni lasciate tornando indietro (per "avanti")
        self.history = [{"role": "system", "content": SYSTEM_PROMPT}]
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
        self.status = tk.StringVar(value="")
        self.zoom = {**DEFAULT_ZOOM, **self.cfg.get("zoom", {})}
        self._zoom_save = None
        mono, sans = "DejaVu Sans Mono", "DejaVu Sans"
        self.fonts = {k: tkfont.Font(family=(mono if k in ("editor", "problems", "output", "diagram") else sans),
                                     size=self.zoom[k]) for k in DEFAULT_ZOOM}
        self.help_fonts = [tkfont.Font(family=mono, size=self.zoom["help"], weight="bold"),
                           tkfont.Font(family=sans, size=self.zoom["help"], weight="bold")]
        self._build_ui()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.after(30, self._pump)
        self.after(AUTOSAVE_MS, self._autosave_tick)
        last = self.cfg.get("last_project", "")
        folder = folder or (last if last and os.path.isdir(last) else None)
        if folder:
            self.open_folder(folder)  # avvia anche clangd e riapre i file della sessione
        else:
            self.start_lsp()
        self.after(800, self.offer_recovery)

    def _pump(self):
        try:
            while True:
                fn, args = UI.get_nowait()
                try:
                    fn(*args)
                except KeyboardInterrupt:  # Ctrl+C: quit the app cleanly (mirror Qt)
                    self.quit()
                    return
                except Exception:
                    traceback.print_exc()
        except queue.Empty:
            pass
        self.after(30, self._pump)

    def report_callback_exception(self, exc, val, tb):
        """Ctrl+C (KeyboardInterrupt) inside a Tk callback: quit cleanly, no traceback noise.

        tkinter's CallWrapper catches every exception raised by a bound callback and
        routes it here (see _report_exception). The default prints "Exception in Tkinter
        callback" + a traceback, which is pure noise on Ctrl+C. We intercept it: KeyboardInterrupt
        exits the app cleanly (like the Qt backend); any other error keeps the default report."""
        if exc is KeyboardInterrupt:
            self.quit()
            return
        print("Exception in Tkinter callback", file=sys.stderr)
        traceback.print_exception(exc, val, tb)

    # --- UI
    def _ed(self, fn):
        ed = self.current_editor()
        if ed:
            fn(ed)

    def _build_ui(self):
        self.unused_var = tk.BooleanVar(value=bool(self.cfg.get("unused_vars", True)))
        self.fmt_var = tk.BooleanVar(value=bool(self.cfg.get("format_on_save", False)))
        self.target_var = tk.StringVar(value="")
        self.args_var = tk.StringVar(value="")
        m = tk.Menu(self)
        f = tk.Menu(m, tearoff=0)
        f.add_command(label="Apri cartella...", command=self.open_folder)
        f.add_command(label="Apri file...  Ctrl+O", command=self.open_file_dialog)
        f.add_command(label="Nuovo file...  Ctrl+N", command=self.new_file)
        f.add_command(label="Nuova classe...", command=self.new_class)
        f.add_command(label="Nuova cartella...", command=self.new_folder)
        f.add_separator()
        f.add_command(label="Apri file veloce...  Ctrl+P", command=self.quick_open)
        f.add_command(label="Cerca simbolo nel progetto...  Ctrl+T", command=self.quick_symbol)
        f.add_separator()
        f.add_command(label="Salva  Ctrl+S", command=self.save)
        f.add_command(label="Salva con nome...  Ctrl+Shift+S", command=self.save_as)
        f.add_command(label="Chiudi scheda  Ctrl+W", command=self.close_tab)
        f.add_separator()
        f.add_command(label="Esci", command=self.on_close)
        m.add_cascade(label="File", menu=f)
        em = tk.Menu(m, tearoff=0)
        em.add_command(label="Trova  Ctrl+F", command=lambda: self._ed(lambda e: e.show_find(False)))
        em.add_command(label="Sostituisci  Ctrl+H", command=lambda: self._ed(lambda e: e.show_find(True)))
        em.add_command(label="Cerca nel progetto  Ctrl+Shift+F", command=self.focus_search)
        em.add_command(label="Passa a header/sorgente  F4", command=self.switch_header_source)
        em.add_separator()
        em.add_command(label="Trova riferimenti  Shift+F12", command=lambda: self._ed(lambda e: e.find_refs()))
        em.add_command(label="Rinomina simbolo  F2", command=lambda: self._ed(lambda e: e.rename()))
        em.add_command(label="Correzioni rapide  Ctrl+.", command=lambda: self._ed(lambda e: e.quick_fix()))
        em.add_separator()
        em.add_command(label="Formatta (selezione o file)  Ctrl+Shift+I", command=lambda: self._ed(lambda e: e.format()))
        em.add_command(label="Commenta/decommenta  Ctrl+/", command=lambda: self._ed(lambda e: e.toggle_comment()))
        m.add_cascade(label="Modifica", menu=em)
        b = tk.Menu(m, tearoff=0)
        b.add_command(label="Esegui  F5", command=self.run_target)
        b.add_command(label="Ferma  Shift+F5", command=self.stop_job)
        b.add_separator()
        b.add_command(label="Configura CMake  F6", command=self.cmake_configure)
        b.add_command(label="Compila  F7", command=self.cmake_build)
        b.add_separator()
        self.compiler_var = tk.StringVar(value=self.cfg["compiler"])
        cm = tk.Menu(b, tearoff=0)
        for key, (label, _bd, _cc) in COMPILERS.items():
            ok = key == "auto" or shutil.which(key)
            cm.add_radiobutton(label=label + ("" if ok else " (non installato)"),
                               variable=self.compiler_var, value=key, command=self.set_compiler,
                               state="normal" if ok else "disabled")
        b.add_cascade(label="Compilatore", menu=cm)
        self.san_var = tk.StringVar(value=self.san_key())
        sm = tk.Menu(b, tearoff=0)
        for key, (label, _sfx, _val) in SANITIZERS.items():
            sm.add_radiobutton(label=label, variable=self.san_var, value=key, command=self.set_sanitizer)
        b.add_cascade(label="Sanitizer", menu=sm)
        self.type_var = tk.StringVar(value=self.cfg.get("build_type", "Debug"))
        tm = tk.Menu(b, tearoff=0)
        for bt in BUILD_TYPES:
            tm.add_radiobutton(label=bt, variable=self.type_var, value=bt, command=self.set_build_type)
        b.add_cascade(label="Tipo di build", menu=tm)
        m.add_cascade(label="Build", menu=b)
        dm = tk.Menu(m, tearoff=0)
        dm.add_command(label="Avvia / Continua  F8", command=lambda: self.dbg_cmd("continue"))
        dm.add_command(label="Passo sopra  F10", command=lambda: self.dbg_cmd("next"))
        dm.add_command(label="Passo dentro  F11", command=lambda: self.dbg_cmd("stepIn"))
        dm.add_command(label="Passo fuori  Shift+F11", command=lambda: self.dbg_cmd("stepOut"))
        dm.add_command(label="Pausa", command=lambda: self.dbg_cmd("pause"))
        dm.add_command(label="Ferma  Shift+F5", command=self.stop_job)
        dm.add_separator()
        dm.add_command(label="Imposta/rimuovi breakpoint  F9", command=lambda: self._ed(lambda e: e.toggle_bp()))
        dm.add_command(label="Rimuovi tutti i breakpoint", command=self.dbg_clear_bps)
        self.adapter_var = tk.StringVar(value=self.cfg.get("debug_adapter", "auto"))
        am = tk.Menu(dm, tearoff=0)
        for key, label in (("auto", "Automatico (lldb-dap, poi gdb)"), ("lldb-dap", "lldb-dap"), ("gdb", "gdb (>= 14)")):
            am.add_radiobutton(label=label, variable=self.adapter_var, value=key, command=self.set_adapter)
        dm.add_cascade(label="Adattatore", menu=am)
        m.add_cascade(label="Debug", menu=dm)
        b.insert_command(0, label="Esegui test (ctest)", command=lambda: self.test_run())
        gm = tk.Menu(m, tearoff=0)
        gm.add_command(label="Aggiorna stato", command=self.git_refresh)
        gm.add_command(label="Diff del file corrente", command=self.git_show_current)
        gm.add_command(label="Stage di tutto", command=lambda: (self.git_list.selection_clear(0, "end"), self.git_stage()))
        gm.add_command(label="Commit...", command=lambda: (self.bottom.select(self.git_frame),
                                                          self.git_msg_entry.focus_set()))
        m.add_cascade(label="Git", menu=gm)
        tmn = tk.Menu(m, tearoff=0)
        tmn.add_command(label="Terminale  Ctrl+`", command=self.term_focus)
        tmn.add_command(label="Riavvia il terminale", command=self.term_restart)
        m.add_cascade(label="Strumenti", menu=tmn)
        s = tk.Menu(m, tearoff=0)
        s.add_checkbutton(label="Evidenzia variabili non usate", variable=self.unused_var,
                          command=self.toggle_unused)
        s.add_checkbutton(label="Formatta al salvataggio (clang-format)", variable=self.fmt_var,
                          command=self.toggle_fmt)
        s.add_checkbutton(label="Assembly in tempo reale (usa CPU)", variable=self.asm_var,
                          command=self.asm_toggle)
        s.add_separator()
        s.add_command(label="Server AI / clangd...", command=self.settings)
        m.add_cascade(label="Impostazioni", menu=s)
        self.config(menu=m)
        self.bind("<Control-s>", lambda e: self.save())
        self.bind("<Control-o>", lambda e: self.open_file_dialog())
        self.bind("<Control-w>", lambda e: self.close_tab())
        self.bind("<F5>", lambda e: self.run_target())
        self.bind("<Shift-F5>", lambda e: self.stop_job())
        self.bind("<F6>", lambda e: self.cmake_configure())
        self.bind("<F7>", lambda e: self.cmake_build())
        self.bind("<Control-grave>", lambda e: self.term_focus())
        self.bind("<FocusIn>", lambda e: self.git_soon(800) if e.widget is self else None)
        self.bind("<F8>", lambda e: self.dbg_cmd("continue"))
        self.bind("<F10>", lambda e: (self.dbg_cmd("next"), "break")[1])  # "break": F10 aprirebbe il menu di Tk
        self.bind("<F11>", lambda e: self.dbg_cmd("stepIn"))
        self.bind("<Shift-F11>", lambda e: self.dbg_cmd("stepOut"))
        self.bind("<Control-F>", lambda e: self.focus_search())
        self.bind("<Alt-Left>", lambda e: self.nav_back())
        self.bind("<Alt-Right>", lambda e: self.nav_forward())
        self.bind_all("<ButtonPress>", self._mouse_nav, add="+")  # tasti laterali (X11: 8 = indietro, 9 = avanti)

        # barra Esegui: target CMake e argomenti
        tb = ttk.Frame(self)
        tb.pack(fill="x", side="top", padx=4, pady=3)
        ttk.Label(tb, text="Target:").pack(side="left")
        self.target_box = ttk.Combobox(tb, textvariable=self.target_var, state="readonly", width=26)
        self.target_box.pack(side="left", padx=(4, 10))
        ttk.Label(tb, text="Argomenti:").pack(side="left")
        ent = ttk.Entry(tb, textvariable=self.args_var, width=48)
        ent.pack(side="left", padx=(4, 10))
        ent.bind("<Return>", lambda e: self.run_target())
        ttk.Button(tb, text="▶ Esegui (F5)", command=self.run_target).pack(side="left")
        ttk.Button(tb, text="■ Ferma", command=self.stop_job).pack(side="left", padx=4)
        ttk.Button(tb, text="Compila (F7)", command=self.cmake_build).pack(side="left")
        ttk.Separator(tb, orient="vertical").pack(side="left", fill="y", padx=8)
        for label, cmd in (("Debug (F8)", "continue"), ("Sopra (F10)", "next"), ("Dentro (F11)", "stepIn"),
                           ("Fuori", "stepOut")):
            ttk.Button(tb, text=label, command=lambda c=cmd: self.dbg_cmd(c)).pack(side="left", padx=1)

        outer = tk.PanedWindow(self, orient="horizontal", sashwidth=5)
        outer.pack(fill="both", expand=True)

        # sinistra: albero file + struttura del file
        self.left_nb = ttk.Notebook(outer)
        left = ttk.Frame(self.left_nb)
        self.tree = ttk.Treeview(left, show="tree", selectmode="browse")
        sb = ttk.Scrollbar(left, command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.tree.bind("<<TreeviewOpen>>", self._tree_open)
        self.tree.bind("<Double-1>", self._tree_dbl)
        self.left_nb.add(left, text="File")
        self.outline_frame = ttk.Frame(self.left_nb)
        self.outline = ttk.Treeview(self.outline_frame, show="tree", selectmode="browse")
        osb = ttk.Scrollbar(self.outline_frame, command=self.outline.yview)
        self.outline.configure(yscrollcommand=osb.set)
        self.outline.pack(side="left", fill="both", expand=True)
        osb.pack(side="right", fill="y")
        self.outline.bind("<ButtonRelease-1>", self._outline_click)
        self.left_nb.add(self.outline_frame, text="Struttura")
        self.left_nb.bind("<<NotebookTabChanged>>", lambda e: self.update_outline())
        outer.add(self.left_nb, width=250)

        # centro: editor + pannello inferiore
        center = tk.PanedWindow(outer, orient="vertical", sashwidth=5)
        self.nb = CloseableNotebook(center, self.close_tab)
        self.nb.bind("<<NotebookTabChanged>>",
                     lambda e: (self.update_help(), self.update_outline(), self.asm_refresh(), self.diagram_refresh(), self.update_fmt()))
        center.add(self.nb, height=600)
        self.bottom = ttk.Notebook(center)
        pf = ttk.Frame(self.bottom)
        self.prob = tk.Listbox(pf, font=self.fonts["problems"], activestyle="none")
        self.prob.pack(fill="both", expand=True)
        self.prob.bind("<Double-1>", self._prob_click)
        of = ttk.Frame(self.bottom)
        self.out = tk.Text(of, font=self.fonts["output"], background="#1e1e1e", foreground="#d4d4d4")
        self.out.tag_configure("err", foreground="#f48771")
        self.out.pack(fill="both", expand=True)
        self.out.bind("<Double-1>", self._out_click)
        self.bottom.add(pf, text="Problemi")
        self.bottom.add(of, text="Output")
        hf = ttk.Frame(self.bottom)
        self.helpbox = tk.Text(hf, wrap="word", state="disabled", font=self.fonts["help"],
                               background="#1e1e1e", foreground="#d4d4d4", borderwidth=0,
                               padx=10, pady=6, cursor="arrow")
        hsb = ttk.Scrollbar(hf, command=self.helpbox.yview)
        self.helpbox.configure(yscrollcommand=hsb.set)
        hsb.pack(side="right", fill="y")
        self.helpbox.pack(side="left", fill="both", expand=True)
        self._help_tags()
        self.helpbox.bind("<Double-1>", self._help_click)
        self.bottom.add(hf, text="Help")
        # scheda Cerca: ricerca nel progetto (ripgrep) e risultati di "Trova riferimenti"
        self.search_frame = ttk.Frame(self.bottom)
        top = ttk.Frame(self.search_frame)
        top.pack(fill="x")
        self.search_var = tk.StringVar()
        self.search_re = tk.BooleanVar(value=False)
        self.search_ent = ttk.Entry(top, textvariable=self.search_var)
        self.search_ent.pack(side="left", fill="x", expand=True, padx=4, pady=3)
        self.search_ent.bind("<Return>", lambda e: self.project_search())
        ttk.Checkbutton(top, text="Regex", variable=self.search_re).pack(side="left")
        ttk.Button(top, text="Cerca", command=self.project_search).pack(side="left", padx=4)
        self.found = tk.Listbox(self.search_frame, font=self.fonts["problems"], activestyle="none")
        self.found.pack(fill="both", expand=True)
        self.found.bind("<Double-1>", self._found_click)
        self.bottom.add(self.search_frame, text="Cerca")
        self.debug_frame = self._build_debug(self.bottom)
        self.bottom.add(self.debug_frame, text="Debug")
        self.term_frame = self._build_term(self.bottom)
        self.bottom.add(self.term_frame, text="Terminale")
        self.git_frame = self._build_git(self.bottom)
        self.bottom.add(self.git_frame, text="Git")
        self.test_frame = self._build_test(self.bottom)
        self.bottom.add(self.test_frame, text="Test")
        self.asm_frame = self._build_asm(self.bottom)
        self.bottom.add(self.asm_frame, text="Assembly")
        self.diagram_frame = self._build_diagram(self.bottom)
        self.bottom.add(self.diagram_frame, text="Diagram")
        self.bottom.bind("<<NotebookTabChanged>>", self._bottom_tab)
        for c, col in GIT_COLORS.items():
            self.tree.tag_configure(f"g_{c}", foreground=col)
        self.out_frame = of
        center.add(self.bottom)
        outer.add(center, width=800)

        outer.add(self._build_ai(outer), width=380)

        sb = ttk.Frame(self)
        sb.pack(fill="x", side="bottom")
        self.fileinfo_var = tk.StringVar()
        ttk.Label(sb, textvariable=self.fileinfo_var, anchor="e").pack(side="right", padx=8)
        ttk.Label(sb, textvariable=self.status, anchor="w").pack(side="left", fill="x", expand=True)

        # zoom: Ctrl + rotella su ogni sezione; Ctrl +/-/0 sulla sezione col focus
        zw = {"tree": (self.tree, self.outline, self.dbg_vars, self.test_tree),
              "problems": (self.prob, self.found, self.dbg_stack, self.git_list),
              "output": (self.out, self.dbg_con, self.term, self.git_diff, self.test_det, self.asm_text),
              "chat": (self.chat, self.inp), "help": (self.helpbox,),
              "diagram": (self.diagram_canvas,)}
        self.zoom_widgets = {str(w): sec for sec, ws in zw.items() for w in ws}
        for ws in zw.values():
            for w in ws:
                self.bind_zoom(w)
        self._tree_style()
        for seq, d in (("<Control-plus>", 1), ("<Control-equal>", 1), ("<Control-KP_Add>", 1),
                       ("<Control-minus>", -1), ("<Control-KP_Subtract>", -1), ("<Control-Key-0>", 0)):
            self.bind_all(seq, lambda e, d=d: self._zoom_key(d))
        self.files_init_ui()

    def _build_ai(self, parent):
        f = ttk.Frame(parent)
        ttk.Label(f, text="Assistente AI").pack(anchor="w", padx=6, pady=(6, 0))
        self.chat = tk.Text(f, wrap="word", width=44, state="disabled", font=self.fonts["chat"],
                            background="#1e1e1e", foreground="#d4d4d4", borderwidth=0, padx=6)
        self.chat.tag_configure("you", foreground="#4fc1ff")
        self.chat.pack(fill="both", expand=True, padx=4, pady=4)
        self.use_ctx = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Includi file/selezione corrente + errori",
                        variable=self.use_ctx).pack(anchor="w", padx=6)
        self.inp = tk.Text(f, height=4, wrap="word", font=self.fonts["chat"])
        self.inp.pack(fill="x", padx=4, pady=4)
        self.inp.bind("<Control-Return>", lambda e: (self.ai_send(), "break")[1])
        row = ttk.Frame(f)
        row.pack(fill="x", padx=4, pady=(0, 6))
        ttk.Button(row, text="Invia (Ctrl+Invio)", command=self.ai_send).pack(side="left")
        ttk.Button(row, text="Inserisci codice", command=self.ai_insert).pack(side="left", padx=4)
        ttk.Button(row, text="Nuova chat", command=self.ai_reset).pack(side="left")
        return f

    def _bottom_tab(self, _e):
        if self.bottom.select() == str(self.term_frame):  # il terminale parte alla prima apertura
            self.term_start()
            self.term.focus_set()
        elif self.bottom.select() == str(self.asm_frame):  # l'assembly si compila solo a scheda visibile
            self.asm_refresh()
        elif self.bottom.select() == str(self.diagram_frame):  # il diagramma si aggiorna alla scheda visibile
            self.diagram_refresh()

    # --- cartelle e file
    def open_folder(self, path=None):
        path = path or filedialog.askdirectory(parent=self)
        if not path:
            return
        path = os.path.abspath(path)
        if self.root_dir and self.root_dir != path:  # cambio progetto: salva la sessione e chiudi le schede
            self.save_session()
            for ed in list(self.editors.values()):
                self.close_tab(ed)
        self.root_dir = path
        self.cfg["last_project"] = self.root_dir
        save_config(self.cfg)
        self.title(f"CppIDE - {self.root_dir}")
        self.tree.delete(*self.tree.get_children())
        root = self.tree.insert("", "end", text=os.path.basename(self.root_dir) or "/",
                                values=(self.root_dir,), open=True)
        self._fill_tree(root, self.root_dir)
        rc = self.cfg.get("run_cfg", {}).get(self.root_dir, {})
        self.target_var.set(rc.get("target", ""))
        self.args_var.set(rc.get("args", ""))
        self.refresh_targets()
        self.start_lsp()
        self.restore_session()
        self.git_refresh()
        self.test_list()

    def _fill_tree(self, parent, path):
        try:
            entries = sorted(os.scandir(path), key=lambda e: (not e.is_dir(), e.name.lower()))
        except OSError:
            return
        for e in entries:
            if e.name.startswith(".") or e.name == "__pycache__" or e.name == "build" or e.name.startswith("build-"):
                continue
            iid = self.tree.insert(parent, "end", text=e.name, values=(e.path,))
            if e.is_dir():
                self.tree.insert(iid, "end", text="…")

    def _tree_open(self, _e):
        iid = self.tree.focus()
        kids = self.tree.get_children(iid)
        if len(kids) == 1 and self.tree.item(kids[0], "text") == "…":
            self.tree.delete(kids[0])
            self._fill_tree(iid, str(self.tree.item(iid, "values")[0]))
            self.git_decorate()

    def _tree_dbl(self, _e):
        iid = self.tree.focus()
        if not iid:
            return
        p = str(self.tree.item(iid, "values")[0])
        if os.path.isfile(p):
            self.open_file(p)

    def open_file_dialog(self):
        p = filedialog.askopenfilename(parent=self, initialdir=self.root_dir or os.getcwd())
        if p:
            self.open_file(p)

    def open_file(self, path):
        path = str(Path(path).resolve())
        if path in self.editors:
            self.nb.select(self.editors[path])
            return self.editors[path]
        props = editorconfig(path)
        try:
            data, fmt = read_file(path, props)
        except (OSError, ValueError) as e:
            messagebox.showerror("CppIDE", f"{os.path.basename(path)}: {e}", parent=self)
            return None
        ed = Editor(self.nb, self, path)
        ed.fmt, ed.ec = fmt, props
        self.nb.add(ed, text=os.path.basename(path))
        self.nb.select(ed)
        ed.text.insert("1.0", data)
        ed.text.edit_reset()
        ed.text.edit_modified(False)
        ed.highlight()
        ed.update_lines()
        self.update_help(ed)
        self.editors[path] = ed
        for ln in self.cfg.get("breakpoints", {}).get(path, []):
            ed.add_bp(ln)
        ed.draw_gutter()
        ed.lsp_open()
        self.update_outline(ed)
        self.files_bind_editor(ed)
        ed.text.focus_set()
        self.update_fmt()
        if fmt.mixed:
            self.status.set(f"{os.path.basename(path)}: fine riga miste, al salvataggio diventano tutte "
                            f"{fmt.label.split()[-1]}")
        elif fmt.enc not in ("utf-8", "utf-16-le", "utf-16-be"):
            self.status.set(f"{os.path.basename(path)} non e' UTF-8: lo leggo come {fmt.enc} e lo salvo uguale")
        return ed

    def current_editor(self):
        sel = self.nb.select()
        return self.nametowidget(sel) if sel else None

    def refresh_tab(self, ed):
        self.nb.tab(ed, text=os.path.basename(ed.path) + (" ●" if ed.dirty else ""))

    def update_fmt(self):
        ed = self.current_editor()
        self.fileinfo_var.set(ed.fmt.label if ed else "")

    # --- salvataggio automatico dei buffer modificati e recupero dopo un crash
    def _autosave_tick(self):
        try:
            for ed in list(self.editors.values()):
                if ed.dirty and getattr(ed, "_rec_n", None) != ed._edits_n:
                    recovery_write(ed.path, ed.text.get("1.0", "end-1c"))
                    ed._rec_n = ed._edits_n
        except Exception:
            traceback.print_exc()
        self.after(AUTOSAVE_MS, self._autosave_tick)

    def offer_recovery(self):
        """All'avvio: ripropone i buffer non salvati di una sessione finita male (o chiusa senza salvare)."""
        todo = []
        for d in recovery_list():
            p = d["path"]
            try:
                disk, _ = read_file(p)
            except (OSError, ValueError):
                recovery_drop(p)  # il file non c'e' piu'
                continue
            if disk == d["text"]:
                recovery_drop(p)  # gia' identico a quello su disco
                continue
            todo.append((d, _mtime(p) != d.get("base_mtime")))
        if not todo:
            return
        lines = [("⚠ " if changed else "• ") + d["path"] for d, changed in todo[:12]]
        more = f"\n… e altri {len(todo) - 12}" if len(todo) > 12 else ""
        warn = "\n\n⚠ = il file e' cambiato anche sul disco dopo l'ultimo salvataggio automatico." \
            if any(c for _, c in todo) else ""
        if not messagebox.askyesno(
                "CppIDE", "Ci sono modifiche non salvate dell'ultima sessione:\n\n" + "\n".join(lines) + more +
                warn + "\n\nRipristinarle?", parent=self):
            for d, _ in todo:
                recovery_drop(d["path"])
            return
        for d, _ in todo:
            ed = self.open_file(d["path"])
            if not ed:
                continue
            t = ed.text
            t.delete("1.0", "end")
            t.insert("1.0", d["text"])
            t.edit_reset()
            t.edit_modified(False)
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
            ans = messagebox.askyesnocancel(
                "CppIDE", f"Salvare le modifiche a {os.path.basename(ed.path)}?", parent=self)
            if ans is None:
                return
            if ans:
                ed.save()
            else:
                recovery_drop(ed.path)
        self.store_bps(ed)
        if self.lsp:
            self.lsp.notify("textDocument/didClose", {"textDocument": {"uri": ed.uri}})
        self.nb.forget(ed)
        self.editors.pop(ed.path, None)
        self.diags.pop(ed.uri, None)
        ed.destroy()
        self.refresh_problems()
        self.update_help()
        self.update_outline()

    # --- sessione (file aperti)
    def save_session(self):
        if not self.root_dir:
            return
        files = [[ed.path, ed.text.index("insert")]
                 for ed in (self.nametowidget(t) for t in self.nb.tabs())]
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
                    ed.text.mark_set("insert", pos)
                    ed.after(200, lambda e=ed: (e.text.see("insert"), e.update_lines()))
        act = s.get("active")
        if act and os.path.isfile(act):
            ed = self.editors.get(str(Path(act).resolve()))
            if ed:
                self.nb.select(ed)

    def _here(self):
        cur = self.current_editor()
        return (cur.path, cur.text.index("insert")) if cur else None

    def _mouse_nav(self, e):
        if e.num == 8:
            self.nav_back()
        elif e.num == 9:
            self.nav_forward()

    def _jump(self, pos):
        l, c = pos[1].split(".")
        self.goto(pos[0], int(l), int(c), record=False)

    def nav_back(self):
        if not self.nav:
            self.status.set("Nessuna posizione precedente")
            return
        here = self._here()
        if here:
            self.nav_fwd.append(here)
        self._jump(self.nav.pop())

    def nav_forward(self):
        if not self.nav_fwd:
            self.status.set("Nessuna posizione successiva")
            return
        here = self._here()
        if here:
            self.nav.append(here)
        self._jump(self.nav_fwd.pop())

    def goto(self, path, line, col, record=True):
        if record:
            here = self._here()
            if here:
                self.nav.append(here)
                del self.nav[:-50]
            self.nav_fwd.clear()  # un nuovo salto cancella la cronologia "avanti"
        ed = self.open_file(path)
        if ed:
            ed.text.mark_set("insert", f"{line}.{col}")
            ed.text.see("insert")
            ed.text.focus_set()

    # --- LSP
    def start_lsp(self):
        if self.lsp:
            self.lsp.stop()
            self.lsp = None
        root = self.root_dir or os.getcwd()
        # --query-driver: clangd chiede a g++/clang++ i propri include di sistema (libstdc++, ecc.)
        # --fallback-style: stile di clang-format se il progetto non ha un file .clang-format
        extra = ["--query-driver=/usr/**/*g++*,/usr/**/*clang++*",
                 "--fallback-style={BasedOnStyle: LLVM, IndentWidth: 4, UseTab: Never, ColumnLimit: 100}"]
        cdb = os.path.join(root, self.build_dir())
        has_cdb = os.path.isfile(os.path.join(cdb, "compile_commands.json"))
        if has_cdb:
            extra.append(f"--compile-commands-dir={cdb}")
        init_opts = None
        if self.cfg.get("unused_vars", True):  # senza compile_commands.json: flag di ripiego con i warning giusti
            init_opts = {"fallbackFlags": ["-std=c++20"] + UNUSED_FLAGS}
        try:
            self.lsp = LspClient(self.cfg["clangd"], root, self.on_diag, extra, init_opts,
                                 on_apply=lambda edit: self.apply_workspace_edit(edit))
        except (FileNotFoundError, PermissionError):
            self.status.set("clangd non trovato: installalo con 'sudo apt install clangd'")
            return
        self.status.set(f"clangd attivo - {root} | build: {self.build_dir()} | {self.compiler_info()}"
                        + ("" if has_cdb or not self.root_dir else "  (premi F6 per configurare)"))
        for ed in self.editors.values():
            ed.lsp_open()

    def cdb_entries(self):
        """{file assoluto: (cartella di lavoro, argomenti)} da compile_commands.json (con cache)."""
        if not self.root_dir:
            return {}
        p = os.path.join(self.root_dir, self.build_dir(), "compile_commands.json")
        try:
            key = (p, os.path.getmtime(p))
        except OSError:
            return {}
        if self._cdb_cache and self._cdb_cache[0] == key:
            return self._cdb_cache[1]
        out = {}
        try:
            for e in json.loads(Path(p).read_text()):
                args = e.get("arguments") or shlex.split(e.get("command", ""))
                f = e.get("file", "")
                if not os.path.isabs(f):
                    f = os.path.join(e.get("directory", ""), f)
                if args:
                    out[str(Path(f).resolve())] = (e.get("directory", ""), args)
        except (OSError, ValueError, AttributeError):
            out = {}
        self._cdb_cache = (key, out)
        return out

    def unused_prepare(self, path):
        """Se l'opzione e' attiva, dice a clangd di compilare il file con i warning sulle variabili non usate
        (senza toccare il CMakeLists.txt ne' compile_commands.json). Per gli header usa i flag di un file vicino."""
        if not (self.lsp and self.cfg.get("unused_vars", True)):
            return
        ents = self.cdb_entries()
        if not ents:
            return
        if path in ents:
            wd, args = ents[path]
            cmd = [args[0]] + UNUSED_FLAGS + args[1:]
        elif path.lower().endswith(HEADER_EXT):
            d = os.path.dirname(path)
            src, (wd, args) = next(((s, v) for s, v in ents.items() if os.path.dirname(s) == d),
                                   next(iter(ents.items())))
            cmd, skip = [args[0]] + UNUSED_FLAGS, False
            for a in args[1:]:
                if skip:
                    skip = False
                elif a == "-o":
                    skip = True
                elif a != "-c" and os.path.normpath(os.path.join(wd, a)) != src:
                    cmd.append(a)
            cmd += ["-x", "c++-header", path]
        else:
            return
        self.lsp.notify("workspace/didChangeConfiguration", {"settings": {"compilationDatabaseChanges": {
            path: {"workingDirectory": wd, "compilationCommand": cmd}}}})

    def toggle_unused(self):
        self.cfg["unused_vars"] = self.unused_var.get()
        save_config(self.cfg)
        for ed in self.editors.values():  # aggiorna subito l'aspetto
            ed.set_diags(self.diags.get(ed.uri, []))
        self.start_lsp()  # riavvia clangd con (o senza) i warning aggiuntivi
        self.status.set("Variabili non usate: " + ("evidenziate" if self.cfg["unused_vars"] else "non evidenziate"))

    def toggle_fmt(self):
        self.cfg["format_on_save"] = self.fmt_var.get()
        save_config(self.cfg)
        self.status.set("Formattazione al salvataggio: " + ("attiva" if self.cfg["format_on_save"] else "disattiva"))

    def on_diag(self, params):
        uri = params["uri"]
        self.diags[uri] = params.get("diagnostics", [])
        for ed in self.editors.values():
            if ed.uri == uri:
                ed.set_diags(self.diags[uri])
        self.refresh_problems()

    def refresh_problems(self):
        self.prob.delete(0, "end")
        self.prob_items = []
        for uri, diags in self.diags.items():
            path = uri_to_path(uri)
            for d in diags:
                sev = d.get("severity", 1)
                if sev > 2:
                    continue
                l, c = d["range"]["start"]["line"] + 1, d["range"]["start"]["character"]
                msg = d.get("message", "").splitlines()[0]
                self.prob.insert("end", f"{os.path.basename(path)}:{l}:{c + 1} [{'E' if sev == 1 else 'W'}] {msg}")
                self.prob_items.append((path, l, c))

    def _prob_click(self, _e):
        sel = self.prob.curselection()
        if sel:
            self.goto(*self.prob_items[sel[0]])

    # --- modifiche dal server (rinomina, correzioni rapide)
    def apply_workspace_edit(self, edit, save_open=False):
        """Applica un WorkspaceEdit. Gli editor aperti vengono modificati in memoria (e salvati se save_open),
        gli altri file vengono riscritti su disco. Ritorna (file, modifiche)."""
        changes = {}
        for uri, eds in (edit.get("changes") or {}).items():
            changes.setdefault(uri_to_path(uri), []).extend(eds)
        for dc in edit.get("documentChanges") or []:
            if "edits" in dc:
                changes.setdefault(uri_to_path(dc["textDocument"]["uri"]), []).extend(dc["edits"])
        nfiles = nedits = 0
        for path, eds in changes.items():
            path = str(Path(path).resolve())
            ed = self.editors.get(path)
            try:
                if ed:
                    ed.apply_edits(eds)
                    if save_open:
                        ed.save()
                else:
                    txt, fmt = read_file(path)
                    write_text_file(path, apply_text_edits(txt, eds), fmt)
            except (OSError, ValueError) as e:
                self.status.set(f"Errore su {path}: {e}")
                continue
            nfiles += 1
            nedits += len(eds)
        return nfiles, nedits

    def rename_done(self, res):
        if not res:
            self.status.set("Rinomina non riuscita (clangd non ha trovato il simbolo)")
            return
        nf, ne = self.apply_workspace_edit(res, save_open=True)
        self.status.set(f"Rinominato: {ne} modifiche in {nf} file (salvati)")

    def run_code_action(self, act):
        if act.get("edit"):
            self.apply_workspace_edit(act["edit"])
        cmd = act.get("command")
        if cmd and self.lsp:
            c = cmd if isinstance(cmd, dict) else act  # CodeAction.command oppure il Command stesso
            self.lsp.request("workspace/executeCommand",
                             {"command": c.get("command"), "arguments": c.get("arguments", [])})

    # --- risultati di ricerca / riferimenti
    def show_locations(self, title, locs):
        """locs = [(percorso, riga (da 1), colonna (da 0), testo o None)]"""
        self.found.delete(0, "end")
        self.search_items = []
        cache = {}

        def text_of(path, line):
            ed = self.editors.get(str(Path(path).resolve()))
            if ed:
                return ed.text.get(f"{line}.0", f"{line}.end").strip()
            if path not in cache:
                try:
                    cache[path] = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
                except OSError:
                    cache[path] = []
            ls = cache[path]
            return ls[line - 1].strip() if 0 < line <= len(ls) else ""

        for path, line, col, txt in locs:
            rel = os.path.relpath(path, self.root_dir) if self.root_dir else path
            if txt is None:
                txt = text_of(path, line)
            self.found.insert("end", f"{rel}:{line}:{col + 1}   {txt}"[:300])
            self.search_items.append((path, line, col))
        self.bottom.select(self.search_frame)
        self.status.set(f"{title}: {len(locs)} risultati" + (" (troncati)" if len(locs) >= 3000 else ""))

    def show_refs(self, res):
        if not res:
            self.status.set("Nessun riferimento trovato")
            return
        locs = sorted(((uri_to_path(r["uri"]), r["range"]["start"]["line"] + 1,
                        r["range"]["start"]["character"], None) for r in res),
                      key=lambda x: (x[0], x[1], x[2]))
        self.show_locations("Riferimenti", locs)

    def _found_click(self, _e):
        sel = self.found.curselection()
        if sel and sel[0] < len(self.search_items):
            self.goto(*self.search_items[sel[0]])

    def focus_search(self):
        ed = self.current_editor()
        if ed:
            try:
                sel = ed.text.get("sel.first", "sel.last")
            except tk.TclError:
                sel = ""
            if sel and "\n" not in sel:
                self.search_var.set(sel)
        self.bottom.select(self.search_frame)
        self.search_ent.focus_set()
        self.search_ent.selection_range(0, "end")
        return "break"

    def project_search(self):
        pat = self.search_var.get()
        if not pat:
            return
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        use_re = self.search_re.get()
        if shutil.which("rg"):
            cmd = ["rg", "--line-number", "--column", "--no-heading", "--color", "never", "--smart-case",
                   "--max-columns", "300", "-g", "!build/", "-g", "!build-*/", "-g", "!.git/"]
            if not use_re:
                cmd.append("-F")
            cmd += ["--", pat, "."]
            rx = re.compile(r"^(.+?):(\d+):(?:(\d+):)?(.*)$")
            has_col = True
        else:  # ripiego se ripgrep non e' installato
            cmd = ["grep", "-rnI", "--exclude-dir=.git", "--exclude-dir=build", "--exclude-dir=build-*",
                   "-E" if use_re else "-F"]
            if pat == pat.lower():
                cmd.append("-i")
            cmd += ["--", pat, "."]
            rx = re.compile(r"^(.+?):(\d+):(.*)$")
            has_col = False
        self.status.set("Ricerca in corso..." + ("" if has_col else " (ripgrep non trovato: uso grep)"))
        root = self.root_dir

        def work():
            locs = []
            try:
                p = subprocess.Popen(cmd, cwd=root, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, text=True, errors="replace")
                for line in p.stdout:
                    m = rx.match(line.rstrip("\n"))
                    if not m:
                        continue
                    path = os.path.normpath(os.path.join(root, m.group(1)))
                    if has_col:
                        col, txt = int(m.group(3) or 1) - 1, m.group(4)
                    else:
                        col, txt = 0, m.group(3)
                    locs.append((path, int(m.group(2)), col, txt.strip()))
                    if len(locs) >= 3000:
                        p.kill()
                        break
                p.wait()
            except OSError as e:
                ui(self.status.set, f"Ricerca non riuscita: {e}")
                return
            ui(self.show_locations, "Cerca", locs)

        threading.Thread(target=work, daemon=True).start()

    # --- Struttura del file (textDocument/documentSymbol)
    def update_outline(self, ed=None):
        if not hasattr(self, "outline_frame"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.left_nb.select() != str(self.outline_frame):  # lavora solo se la scheda e' visibile
            return
        if not cur or not self.lsp:
            self.outline.delete(*self.outline.get_children())
            self._outline_pos, self._outline_sig = {}, None
            return
        self._outline_token += 1
        token, path = self._outline_token, cur.path
        self.lsp.request("textDocument/documentSymbol", {"textDocument": {"uri": cur.uri}},
                         lambda r: self._outline_fill(r, token, path))

    def _outline_fill(self, res, token, path):
        cur = self.current_editor()
        if token != self._outline_token or not cur or cur.path != path:
            return
        rows = []

        def walk(items, depth):
            for s in items:
                rng = s.get("selectionRange") or (s.get("location") or {}).get("range") or s.get("range")
                if not rng:
                    continue
                detail = (s.get("detail") or "")[:50]
                label = SYM_GLYPH.get(s.get("kind"), "· ") + s.get("name", "?") + (f"   {detail}" if detail else "")
                rows.append((depth, label, rng["start"]["line"] + 1, rng["start"]["character"]))
                walk(s.get("children") or [], depth + 1)

        walk(res or [], 0)
        sig = (path, tuple(rows))
        if sig == self._outline_sig:
            return
        self._outline_sig = sig
        y = self.outline.yview()[0]
        self.outline.delete(*self.outline.get_children())
        self._outline_pos = {}
        parents = {-1: ""}
        for depth, label, line, col in rows:
            iid = self.outline.insert(parents.get(depth - 1, ""), "end", text=label, open=True)
            parents[depth] = iid
            self._outline_pos[iid] = (line, col)
        self.outline.yview_moveto(y)

    def _outline_click(self, e):
        try:
            if "indicator" in self.outline.identify("element", e.x, e.y):
                return
        except tk.TclError:
            pass
        pos = self._outline_pos.get(self.outline.identify_row(e.y))
        cur = self.current_editor()
        if pos and cur:
            self.goto(cur.path, pos[0], pos[1])

    # --- Help (documentazione Javadoc/Doxygen del file aperto)
    def _help_tags(self):
        h = self.helpbox
        mono_b, sans_b = self.help_fonts
        h.tag_configure("h_title", font=sans_b, foreground="#ffffff", spacing3=4)
        h.tag_configure("h_dim", foreground="#858585")
        h.tag_configure("h_kind", foreground="#6a9955", spacing1=6)
        h.tag_configure("h_sig", font=mono_b, foreground="#dcdcaa", spacing3=3)
        h.tag_configure("h_label", font=sans_b, foreground="#4fc1ff", spacing1=4)
        h.tag_configure("h_name", font=mono_b, foreground="#9cdcfe")
        h.tag_configure("h_code", font=mono_b, foreground="#ce9178")

    def update_help(self, ed=None):
        if not hasattr(self, "helpbox"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        ed = cur
        h = self.helpbox
        same = getattr(self, "_help_path", None) == (ed.path if ed else None)
        self._help_path = ed.path if ed else None
        y = h.yview()[0] if same else 0
        h.configure(state="normal")
        for t in h.tag_names():
            if t.startswith("go"):
                h.tag_delete(t)
        h.delete("1.0", "end")
        if not ed:
            h.insert("end", "Nessun file aperto.", "h_dim")
        else:
            entries = parse_docs(ed.text.get("1.0", "end-1c"))
            h.insert("end", os.path.basename(ed.path) + "\n", "h_title")
            if not entries:
                h.insert("end", "Nessun commento di documentazione trovato.\n\n"
                                "Scrivi commenti Javadoc/Doxygen sopra funzioni, classi e membri:\n\n", "h_dim")
                h.insert("end", "/**\n * Somma due interi.\n * @param a primo addendo\n"
                                " * @param b secondo addendo\n * @return la somma\n */\n"
                                "int somma(int a, int b);\n", "h_code")
            else:
                h.insert("end", f"{len(entries)} voci documentate - doppio click per andare al codice\n", "h_dim")
                for e in entries:
                    self._help_entry(e)
        h.configure(state="disabled")
        h.yview_moveto(y)

    def _help_entry(self, e):
        h = self.helpbox
        start = h.index("end-1c")
        h.insert("end", f"{KIND_LABELS[e['kind']]}  ·  riga {e['goline']}\n", "h_kind")
        if e["decl"]:
            h.insert("end", e["decl"] + "\n", "h_sig")
        tags = e["tags"]
        brief = " ".join(t[1] for t in tags if t[0] == "brief")
        details = " ".join(t[1] for t in tags if t[0] == "details")
        text = "\n\n".join(x for x in (brief, e["desc"], details) if x)
        if text:
            h.insert("end", text + "\n")
        params = [t[1] for t in tags if t[0] == "param"]
        if params:
            h.insert("end", "Parametri\n", "h_label")
            for body in params:
                name, _, rest = body.partition(" ")
                h.insert("end", "  " + name, "h_name")
                h.insert("end", "  " + rest.strip() + "\n")
        for name, body in tags:
            if name in DOC_HIDDEN:
                continue
            h.insert("end", DOC_LABELS.get(name, name.capitalize()) + "\n", "h_label")
            h.insert("end", "  " + body + "\n")
        h.tag_add(f"go{e['goline']}", start, "end-1c")
        h.insert("end", "─" * 36 + "\n", "h_dim")

    def _help_click(self, _e):
        ed = self.current_editor()
        for t in self.helpbox.tag_names("current"):
            if ed and t.startswith("go") and t[2:].isdigit():
                self.goto(ed.path, int(t[2:]), 0)
                return

    # --- zoom
    def bind_zoom(self, w):
        for ev in ("<Control-MouseWheel>", "<Control-Button-4>", "<Control-Button-5>"):
            w.bind(ev, self._zoom_wheel)  # "break": niente scroll mentre si zooma

    def _zoom_target(self, w):
        while w is not None:
            if isinstance(w, Editor):
                return "editor"
            sec = self.zoom_widgets.get(str(w))
            if sec:
                return sec
            w = getattr(w, "master", None)
        return None

    def _zoom_wheel(self, e):
        sec = self._zoom_target(e.widget)
        if sec:
            num = e.num if isinstance(e.num, int) else 0
            up = num == 4 or (num == 0 and e.delta > 0)
            self.zoom_step(sec, 1 if up else -1)
        return "break"

    def _zoom_key(self, d):
        try:
            sec = self._zoom_target(self.focus_get())
        except KeyError:
            sec = None
        if sec:
            self.zoom_step(sec, d)
            return "break"

    def zoom_step(self, sec, d):
        n = DEFAULT_ZOOM[sec] if d == 0 else self.zoom[sec] + d
        n = max(6, min(40, n))
        self.zoom[sec] = n
        self.fonts[sec].configure(size=n)  # l'oggetto Font aggiorna subito tutti i widget che lo usano
        if sec == "tree":
            self._tree_style()
        elif sec == "editor":
            self.after_idle(lambda: [ed.update_lines() for ed in self.editors.values()])
        elif sec == "help":
            for f in self.help_fonts:
                f.configure(size=n)
        elif sec == "diagram":
            self.diagram_canvas.update()  # il canvas si ridisegna con la nuova font
        self.status.set(f"Zoom {ZOOM_NAMES[sec]}: {n} pt   (Ctrl+rotella, Ctrl+0 = reset)")
        self.cfg["zoom"] = dict(self.zoom)
        if self._zoom_save:
            self.after_cancel(self._zoom_save)
        self._zoom_save = self.after(600, lambda: save_config(self.cfg))

    def _tree_style(self):
        f = self.fonts["tree"]
        ttk.Style(self).configure("Treeview", font=f, rowheight=f.metrics("linespace") + 4)

    def compiler_key(self):
        k = self.cfg.get("compiler", "auto")
        return k if k in COMPILERS else "auto"

    def san_key(self):
        k = self.cfg.get("sanitizer", "none")
        return k if k in SANITIZERS else "none"

    def build_dir(self):  # una cartella per compilatore e per sanitizer (i flag non si mescolano)
        return COMPILERS[self.compiler_key()][1] + SANITIZERS[self.san_key()][1]

    def run_env(self, debug=False):
        """Ambiente dei programmi lanciati (con i sanitizer attivi: leak check spento sotto debugger)."""
        env = dict(os.environ)
        if self.san_key() != "none":
            env.setdefault("UBSAN_OPTIONS", "print_stacktrace=1")
            if debug:
                env.setdefault("ASAN_OPTIONS", "detect_leaks=0")
        return env

    def _reconfigure_after_option(self, what):
        self.refresh_targets()
        self.start_lsp()
        if self.root_dir:
            self.status.set(f"{what}: riconfigurazione di CMake...")
            self.cmake_configure()

    def set_sanitizer(self):
        self.cfg["sanitizer"] = self.san_var.get()
        save_config(self.cfg)
        self._reconfigure_after_option("Sanitizer " + SANITIZERS[self.san_key()][0])

    def set_build_type(self):
        self.cfg["build_type"] = self.type_var.get()
        save_config(self.cfg)
        self._reconfigure_after_option("Tipo di build " + self.type_var.get())

    def debug_needs_symbols(self):
        """True se ha avviato una riconfigurazione (progetto senza simboli di debug e l'utente ha accettato)."""
        try:
            txt = Path(self.root_dir, self.build_dir(), "CMakeCache.txt").read_text(errors="replace")
        except OSError:
            return False
        m = re.search(r"^CMAKE_BUILD_TYPE:\w+=(\w*)", txt, re.M)
        bt = m.group(1) if m else ""
        if bt in ("Debug", "RelWithDebInfo"):
            return False
        if not messagebox.askyesno(
                "CppIDE", f"Il progetto e' configurato come '{bt or 'senza tipo'}', senza simboli di debug: "
                          "i breakpoint non funzionerebbero.\n\nRiconfigurare in modalita' Debug?", parent=self):
            return False
        self.cfg["build_type"] = "Debug"
        self.type_var.set("Debug")
        save_config(self.cfg)
        cmd = self.configure_cmd()
        if cmd:
            self.run_cmds([cmd], restart_lsp=True,
                          then=lambda: (self.refresh_targets(), self.run_target(False, True)))
        return True

    def compiler_info(self):
        k = self.compiler_key()
        if k == "auto":
            return "compilatore predefinito di CMake"
        try:
            out = subprocess.run([k, "--version"], capture_output=True, text=True, timeout=5).stdout
            return out.splitlines()[0]
        except Exception:
            return k

    def set_compiler(self):
        self.cfg["compiler"] = self.compiler_var.get()
        save_config(self.cfg)
        self.refresh_targets()
        self.start_lsp()  # ricarica clangd con la cartella di build del nuovo compilatore

    # --- build ed esecuzione
    def ensure_api_query(self):
        """Chiede a CMake il 'codemodel' (file API): serve per conoscere i target eseguibili."""
        try:
            q = Path(self.root_dir, self.build_dir(), ".cmake", "api", "v1", "query")
            q.mkdir(parents=True, exist_ok=True)
            (q / "codemodel-v2").touch()
        except OSError:
            pass

    def exe_targets(self):
        """{nome target: percorso eseguibile} letti dalla risposta del file API di CMake."""
        if not self.root_dir:
            return {}
        bd = os.path.join(self.root_dir, self.build_dir())
        rd = os.path.join(bd, ".cmake", "api", "v1", "reply")
        try:
            idxs = sorted(f for f in os.listdir(rd) if f.startswith("index-") and f.endswith(".json"))
            if not idxs:
                return {}
            index = json.loads(Path(rd, idxs[-1]).read_text())
            cm = next(o for o in index["objects"] if o["kind"] == "codemodel")
            model = json.loads(Path(rd, cm["jsonFile"]).read_text())
            out = {}
            for tg in model["configurations"][0]["targets"]:
                info = json.loads(Path(rd, tg["jsonFile"]).read_text())
                if info.get("type") == "EXECUTABLE" and info.get("artifacts"):
                    out[info["name"]] = os.path.normpath(os.path.join(bd, info["artifacts"][0]["path"]))
            return out
        except (OSError, ValueError, KeyError, StopIteration, IndexError):
            return {}

    def refresh_targets(self):
        names = sorted(self.exe_targets())
        self.target_box["values"] = names
        if self.target_var.get() not in names:
            self.target_var.set(names[0] if names else "")

    def configure_cmd(self):
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return None
        cmd = ["cmake", "-S", ".", "-B", self.build_dir(), "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON"]
        k = self.compiler_key()
        if k != "auto":
            cxx = shutil.which(k)
            if not cxx:
                self.status.set(f"{k} non trovato nel PATH")
                return None
            cmd.append(f"-DCMAKE_CXX_COMPILER={cxx}")
            cc = shutil.which(COMPILERS[k][2] or "")
            if cc:
                cmd.append(f"-DCMAKE_C_COMPILER={cc}")
        bt = self.cfg.get("build_type", "Debug")
        cmd.append(f"-DCMAKE_BUILD_TYPE={bt}")
        san = SANITIZERS[self.san_key()][2]
        if san:
            fl = f"-fsanitize={san} -fno-omit-frame-pointer" + (" -g" if bt == "Release" else "")
            cmd += [f"-DCMAKE_C_FLAGS={fl}", f"-DCMAKE_CXX_FLAGS={fl}",
                    f"-DCMAKE_EXE_LINKER_FLAGS=-fsanitize={san}", f"-DCMAKE_SHARED_LINKER_FLAGS=-fsanitize={san}"]
        self.ensure_api_query()
        return cmd

    def cmake_configure(self):
        cmd = self.configure_cmd()
        if cmd:
            self.run_cmds([cmd], restart_lsp=True, then=self.refresh_targets)

    def cmake_build(self):
        self.save_all()
        self.run_cmds([["cmake", "--build", self.build_dir(), "-j", str(os.cpu_count() or 2)]])

    def run_target(self, retry=True, debug=False):
        """Compila il target scelto e lo lancia (o lo avvia sotto debugger), mostrando l'output."""
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        if debug and self.dbg:
            return self.dbg_cmd("continue")
        targets = self.exe_targets()
        name = self.target_var.get()
        if name not in targets:
            if retry:  # nessun target noto: configura una volta e riprova
                cmd = self.configure_cmd()
                if cmd:
                    self.run_cmds([cmd], restart_lsp=True,
                                  then=lambda: (self.refresh_targets(), self.run_target(False, debug)))
            else:
                self.status.set("Nessun target eseguibile trovato (serve un add_executable nel CMakeLists.txt)")
            return
        if debug and self.debug_needs_symbols():
            return
        try:
            args = shlex.split(self.args_var.get())
        except ValueError as e:
            self.status.set(f"Argomenti non validi: {e}")
            return
        self.save_all()
        self.cfg.setdefault("run_cfg", {})[self.root_dir] = {"target": name, "args": self.args_var.get()}
        save_config(self.cfg)
        exe = targets[name]
        build = ["cmake", "--build", self.build_dir(), "--target", name, "-j", str(os.cpu_count() or 2)]
        if debug:
            self.run_cmds([build], then=lambda: self.dbg_launch(exe, args, os.path.dirname(exe)))
            return
        # output a righe anche se il programma e' su pipe; stdbuf usa LD_PRELOAD, che ASan/TSan non tollerano
        pre = ["stdbuf", "-oL"] if shutil.which("stdbuf") and self.san_key() == "none" else []
        self.run_cmds([build], run=(pre + [exe] + args, os.path.dirname(exe)))

    def stop_job(self):
        if self.dbg:
            self.dbg_stop()
            return
        p = self.job
        if p is None or p is True:
            return
        self.job_stopped = True
        try:
            os.killpg(os.getpgid(p.pid), signal.SIGTERM)
        except (OSError, ProcessLookupError):
            try:
                p.terminate()
            except OSError:
                pass

    def run_cmds(self, cmds, restart_lsp=False, then=None, run=None):
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        if self.job is not None:
            self.status.set("Un'operazione e' gia' in corso (Shift+F5 per fermarla)")
            return
        self.bottom.select(self.out_frame)
        self.out.delete("1.0", "end")
        steps = [(c, self.root_dir, False) for c in cmds] + ([(run[0], run[1], True)] if run else [])
        self.job, self.job_stopped = True, False

        def work():
            ok = True
            for cmd, cwd, is_run in steps:
                ui(self.out_write, "$ " + " ".join(shlex.quote(c) for c in cmd) + "\n")
                try:
                    p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT, start_new_session=True,
                                         env=self.run_env() if is_run else None)
                except OSError as e:
                    ui(self.out_write, f"impossibile avviare {cmd[0]}: {e}\n")
                    ok = False
                    break
                self.job = p
                dec = codecs.getincrementaldecoder("utf-8")(errors="replace")
                fd = p.stdout.fileno()
                while True:  # lettura a blocchi: si vedono anche i prompt senza a-capo
                    chunk = os.read(fd, 4096)
                    if not chunk:
                        break
                    ui(self.out_write, dec.decode(chunk))
                rc = p.wait()
                if self.job_stopped:
                    ui(self.out_write, "[interrotto]\n")
                    ok = False
                    break
                if is_run:
                    ui(self.out_write, f"[processo terminato con codice {rc}]\n")
                elif rc != 0:
                    ui(self.out_write, f"[uscita con codice {rc}]\n")
                    ok = False
                    break
            if ok and not run:
                ui(self.out_write, "[ok]\n")
            ui(self._job_done, ok, restart_lsp, then)

        threading.Thread(target=work, daemon=True).start()

    def _job_done(self, ok, restart_lsp, then):
        self.job = None
        if ok:
            if restart_lsp:
                self.start_lsp()
            if then:
                then()

    def out_write(self, text):
        for ln in text.splitlines(keepends=True):
            start = self.out.index("end-1c")
            self.out.insert("end", ln)
            if ERR_RX.search(ln):
                self.out.tag_add("err", start, "end-1c")
        self.out.see("end")

    def _out_click(self, _e):
        line = self.out.get("current linestart", "current lineend")
        # prima i percorsi assoluti (anche dentro le tracce dei sanitizer), poi quelli relativi
        m = re.search(r"(/[^\s:()]+\.\w+):(\d+)(?::(\d+))?", line) or re.match(r"(.+?):(\d+):(?:(\d+):)?", line)
        if not m or not self.root_dir:
            return
        p = m.group(1)
        cands = [p] if os.path.isabs(p) else [os.path.join(self.root_dir, self.build_dir(), p),
                                              os.path.join(self.root_dir, p)]
        for c in cands:
            c = os.path.normpath(c)
            if os.path.isfile(c):
                self.goto(c, int(m.group(2)), int(m.group(3) or 1) - 1)
                return

    # --- AI
    def chat_write(self, text, tag=None):
        self.chat.configure(state="normal")
        self.chat.insert("end", text, tag or ())
        self.chat.see("end")
        self.chat.configure(state="disabled")

    def ai_reset(self):
        self.history = [{"role": "system", "content": SYSTEM_PROMPT}]
        self.chat.configure(state="normal")
        self.chat.delete("1.0", "end")
        self.chat.configure(state="disabled")

    def ai_send(self):
        q = self.inp.get("1.0", "end").strip()
        if not q or self.ai_busy:
            return
        self.inp.delete("1.0", "end")
        content = q
        ed = self.current_editor()
        if self.use_ctx.get() and ed:
            try:
                sel = ed.text.get("sel.first", "sel.last")
            except tk.TclError:
                sel = ""
            code = sel or ed.text.get("1.0", "end-1c")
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
                            ui(self.chat_write, delta)
            except Exception as e:
                ui(self.chat_write, f"\n[errore: {e}]")
            ui(self._ai_done, "".join(full))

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
            ed.text.insert("insert", blocks[-1])

    def settings(self):
        for key, label in (("base_url", "URL base API (con /v1), es. http://localhost:1234/v1"),
                           ("model", "Nome modello"),
                           ("api_key", "API key (vuota se non serve)"),
                           ("clangd", "Comando clangd")):
            v = simpledialog.askstring("Impostazioni", label, initialvalue=self.cfg[key], parent=self)
            if v is None:
                return
            self.cfg[key] = v.strip()
        save_config(self.cfg)
        self.start_lsp()

    def on_close(self):
        dirty = [e for e in self.editors.values() if e.dirty]
        if dirty:
            if not messagebox.askyesno("CppIDE", "Ci sono modifiche non salvate. Uscire?\n\n"
                                       "Ne resta una copia: all'avvio successivo potrai ripristinarle.",
                                       parent=self):
                return
            for e in dirty:
                recovery_write(e.path, e.text.get("1.0", "end-1c"))
        self.save_session()
        self.dbg_shutdown()
        self.term_shutdown()
        self.asm_shutdown()
        self.diagram_shutdown()
        if self.job not in (None, True):
            self.stop_job()
        if self.lsp:
            self.lsp.stop()
        save_config(self.cfg)
        self.destroy()


if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 and os.path.isdir(sys.argv[1]) else None
    App(arg).mainloop()  # senza argomento riapre l'ultimo progetto
