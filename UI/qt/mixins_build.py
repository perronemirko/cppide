"""Mixin build/esecuzione/LSP per la UI Qt di CppIDE. Portato da UI/tk/app.py."""
import codecs
import json
import os
import re
import shlex
import shutil
import subprocess
import threading

from PySide6.QtCore import Qt, QTimer
from PySide6.QtGui import QColor, QTextCursor
from PySide6.QtWidgets import QMessageBox


class BuildMixin:
    # --- LSP
    def start_lsp(self):
        from .lsp_client import LspClient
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
            init_opts = {"fallbackFlags": ["-std=c++20"] + core_UNUSED_FLAGS}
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
        from . import core as _c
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
            for e in json.loads(_c.Path(p).read_text()):
                args = e.get("arguments") or shlex.split(e.get("command", ""))
                f = e.get("file", "")
                if not os.path.isabs(f):
                    f = os.path.join(e.get("directory", ""), f)
                if args:
                    out[str(self._resolve(f))] = (e.get("directory", ""), args)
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
            cmd = [args[0]] + core_UNUSED_FLAGS + args[1:]
        elif path.lower().endswith(core_HEADER_EXT):
            d = os.path.dirname(path)
            src, (wd, args) = next(((s, v) for s, v in ents.items() if os.path.dirname(s) == d),
                                   next(iter(ents.items())))
            cmd, skip = [args[0]] + core_UNUSED_FLAGS, False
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
        from . import core as _c
        self.cfg["unused_vars"] = self.unused_var.isChecked()
        _c.save_config(self.cfg)
        for ed in self.editors.values():  # aggiorna subito l'aspetto
            ed.set_diags(self.diags.get(ed.uri, []))
        self.start_lsp()  # riavvia clangd con (o senza) i warning aggiuntivi
        self.status.set("Variabili non usate: " + ("evidenziate" if self.cfg["unused_vars"] else "non evidenziate"))

    def toggle_fmt(self):
        from . import core as _c
        self.cfg["format_on_save"] = self.fmt_var.isChecked()
        _c.save_config(self.cfg)
        self.status.set("Formattazione al salvataggio: " + ("attiva" if self.cfg["format_on_save"] else "disattiva"))

    def on_diag(self, params):
        uri = params["uri"]
        self.diags[uri] = params.get("diagnostics", [])
        for ed in self.editors.values():
            if ed.uri == uri:
                ed.set_diags(self.diags[uri])
        self.refresh_problems()

    def refresh_problems(self):
        from . import core as _c
        self.prob.clear()
        self.prob_items = []
        for uri, diags in self.diags.items():
            path = _c.uri_to_path(uri)
            _c.keep_none(len(diags))  # bilanciare the leaked DECREF of None by addItem (PySide6 bug)
            for d in diags:
                sev = d.get("severity", 1)
                if sev > 2:
                    continue
                l, c = d["range"]["start"]["line"] + 1, d["range"]["start"]["character"]
                msg = d.get("message", "").splitlines()[0]
                self.prob.addItem(f"{os.path.basename(path)}:{l}:{c + 1} [{'E' if sev == 1 else 'W'}] {msg}")
                self.prob_items.append((path, l, c))

    def _prob_click(self):
        sel = self.prob.currentRow()
        if sel is not None and sel >= 0:
            self.goto(*self.prob_items[sel])

    # --- modifiche dal server (rinomina, correzioni rapide)
    def apply_workspace_edit(self, edit, save_open=False):
        """Applica un WorkspaceEdit. Gli editor aperti vengono modificati in memoria (e salvati se save_open),
        gli altri file vengono riscritti su disco. Ritorna (file, modifiche)."""
        from . import core as _c
        changes = {}
        for uri, eds in (edit.get("changes") or {}).items():
            changes.setdefault(_c.uri_to_path(uri), []).extend(eds)
        for dc in edit.get("documentChanges") or []:
            if "edits" in dc:
                changes.setdefault(_c.uri_to_path(dc["textDocument"]["uri"]), []).extend(dc["edits"])
        nfiles = nedits = 0
        for path, eds in changes.items():
            path = str(self._resolve(path))
            ed = self.editors.get(path)
            try:
                if ed:
                    ed.apply_edits(eds)
                    if save_open:
                        ed.save()
                else:
                    txt, fmt = _c.read_file(path)
                    _c.write_text_file(path, _c.apply_text_edits(txt, eds), fmt)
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
        from . import core as _c
        self.found.clear()
        self.search_items = []
        cache = {}

        def text_of(path, line):
            ed = self.editors.get(str(self._resolve(path)))
            if ed:
                return ed.text.document().findBlockByLineNumber(line - 1).text().strip()
            if path not in cache:
                try:
                    cache[path] = _c.Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
                except OSError:
                    cache[path] = []
            ls = cache[path]
            return ls[line - 1].strip() if 0 < line <= len(ls) else ""

        _c.keep_none(len(locs))  # bilanciare the leaked DECREF of None by addItem (PySide6 bug)
        for path, line, col, txt in locs:
            rel = os.path.relpath(path, self.root_dir) if self.root_dir else path
            if txt is None:
                txt = text_of(path, line)
            self.found.addItem(f"{rel}:{line}:{col + 1}   {txt}"[:300])
            self.search_items.append((path, line, col))
        self.bottom.setCurrentWidget(self.search_frame)
        self.status.set(f"{title}: {len(locs)} risultati" + (" (troncati)" if len(locs) >= 3000 else ""))

    def show_refs(self, res):
        from . import core as _c
        if not res:
            self.status.set("Nessun riferimento trovato")
            return
        locs = sorted([(_c.uri_to_path(r["uri"]), r["range"]["start"]["line"] + 1,
                       r["range"]["start"]["character"], None) for r in res],
                      key=lambda x: (x[0], x[1], x[2]))
        self.show_locations("Riferimenti", locs)

    def _found_click(self):
        sel = self.found.currentRow()
        if sel is not None and sel >= 0 and sel < len(self.search_items):
            self.goto(*self.search_items[sel])

    def focus_search(self):
        ed = self.current_editor()
        if ed:
            sel = ed.text.textCursor().selectedText()
            if sel and "\n" not in sel:
                self.search_ent.setText(sel)
        self.bottom.setCurrentWidget(self.search_frame)
        self.search_ent.setFocus()
        self.search_ent.selectAll()

    def project_search(self):
        pat = self.search_ent.text()
        if not pat:
            return
        if not self.root_dir:
            QMessageBox.information(self, "CppIDE", "Apri prima una cartella di progetto.")
            return
        use_re = self.search_re.isChecked()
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
                from . import core as _c
                _c.ui(self.status.set, f"Ricerca non riuscita: {e}")
                return
            from . import core as _c
            _c.ui(self.show_locations, "Cerca", locs)

        threading.Thread(target=work, daemon=True).start()

    # --- Struttura del file (textDocument/documentSymbol)
    def update_outline(self, ed=None):
        if not hasattr(self, "outline_frame"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.left_nb.currentIndex() != 1:  # lavora solo se la scheda e' visibile
            return
        if not cur or not self.lsp:
            self.outline.clear()
            self._outline_pos, self._outline_sig = {}, None
            return
        from . import core as _c
        self._outline_token += 1
        token, path = self._outline_token, cur.path
        self.lsp.request("textDocument/documentSymbol", {"textDocument": {"uri": cur.uri}},
                         lambda r: self._outline_fill(r, token, path))

    def _outline_fill(self, res, token, path):
        from . import core as _c
        from PySide6.QtWidgets import QTreeWidgetItem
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
                label = _c.SYM_GLYPH.get(s.get("kind"), "· ") + str(s.get("name", "?")) + \
                        (f"   {detail}" if detail else "")
                rows.append((depth, label, rng["start"]["line"] + 1, rng["start"]["character"]))
                walk(s.get("children") or [], depth + 1)

        walk(res or [], 0)
        sig = (path, tuple(rows))
        if sig == self._outline_sig:
            return
        self._outline_sig = sig
        y = self.outline.verticalScrollBar().value()
        self.outline.clear()
        self._outline_pos = {}
        parents = {-1: None}
        for depth, label, line, col in rows:
            it = QTreeWidgetItem(self.outline if depth == 0 else parents.get(depth - 1), [label])
            parents[depth] = it
            self._outline_pos[id(it)] = (line, col)
        self.outline.verticalScrollBar().setValue(y)

    def _outline_click(self):
        item = self.outline.currentItem()
        pos = self._outline_pos.get(id(item)) if item else None
        cur = self.current_editor()
        if pos and cur:
            self.goto(cur.path, pos[0], pos[1])
            self.diagram_refresh(cur)  # aggiorna il diagramma alla nuova posizione

    # --- Help (documentazione Javadoc/Doxygen del file aperto)
    def update_help(self, ed=None):
        from . import core as _c
        if not hasattr(self, "helpbox"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        ed = cur
        h = self.helpbox
        same = getattr(self, "_help_path", None) == (ed.path if ed else None)
        self._help_path = ed.path if ed else None
        y = h.verticalScrollBar().value() if same else 0
        if not ed:
            h.setPlainText("Nessun file aperto.")
        else:
            entries = _c.parse_docs(ed.get_text())
            html = [f'<span style="font-size:120%;color:#ffffff">{os.path.basename(ed.path)}</span><br>']
            if not entries:
                html.append('<span style="color:#858585">Nessun commento di documentazione trovato.<br><br>'
                            'Scrivi commenti Javadoc/Doxygen sopra funzioni, classi e membri:<br></span>')
                html.append('<pre style="color:#ce9178">/**\n * Somma due interi.\n'
                            ' * @param a primo addendo\n * @param b secondo addendo\n'
                            ' * @return la somma\n */\nint somma(int a, int b);</pre>')
            else:
                html.append(f'<span style="color:#858585">{len(entries)} voci documentate - '
                            'doppio click per andare al codice</span><br>')
                for e in entries:
                    self._help_entry(e, html)
            h.setHtml("\n".join(html))
        h.verticalScrollBar().setValue(y)

    def _help_anchor(self):
        """Riga di destinazione (anchor goN) della voce Help sotto il cursore."""
        c = self.helpbox.textCursor()
        a = c.charFormat().anchor()
        if a.startswith("go") and a[2:].isdigit():
            return int(a[2:])
        b = c.block()
        while b.isValid():  # cerca l'anchor nel blocco corrente e nei precedenti
            it = b.begin()
            while not it.atEnd():
                f = it.charFormat()
                if f.anchor().startswith("go") and f.anchor()[2:].isdigit():
                    return int(f.anchor()[2:])
                it += 1
            b = b.previous()
        return None

    def _help_click(self):
        ed = self.current_editor()
        line = self._help_anchor()
        if ed and line:
            self.goto(ed.path, line, 0)

    def _help_entry(self, e, html):
        from . import core as _c
        html.append(f'<a href="go{e["goline"]}"><span style="color:#6a9955">{_c.KIND_LABELS[e["kind"]]}  ·  '
                    f'riga {e["goline"]}</span></a><br>')
        if e["decl"]:
            esc = e["decl"].replace("&", "&").replace("<", "<")
            html.append(f'<pre style="color:#dcdcaa">{esc}</pre>')
        tags = e["tags"]
        brief = " ".join(t[1] for t in tags if t[0] == "brief")
        details = " ".join(t[1] for t in tags if t[0] == "details")
        text = "\n\n".join(x for x in (brief, e["desc"], details) if x)
        if text:
            html.append(text.replace("\n", "<br>") + "<br>")
        params = [t[1] for t in tags if t[0] == "param"]
        if params:
            html.append('<span style="color:#4fc1ff">Parametri</span><br>')
            for body in params:
                name, _, rest = body.partition(" ")
                html.append(f'  <span style="color:#9cdcfe">{name}</span>  {rest.strip()}<br>')
        for name, body in tags:
            if name in _c.DOC_HIDDEN:
                continue
            html.append(f'<span style="color:#4fc1ff">{_c.DOC_LABELS.get(name, name.capitalize())}</span><br>'
                        f'  {body}<br>')
        html.append('<span style="color:#858585">' + "─" * 36 + "</span><br>")

    # --- opzioni build
    def compiler_key(self):
        from . import core as _c
        k = self.cfg.get("compiler", "auto")
        return k if k in _c.COMPILERS else "auto"

    def san_key(self):
        from . import core as _c
        k = self.cfg.get("sanitizer", "none")
        return k if k in _c.SANITIZERS else "none"

    def build_dir(self):  # una cartella per compilatore e per sanitizer (i flag non si mescolano)
        from . import core as _c
        return _c.COMPILERS[self.compiler_key()][1] + _c.SANITIZERS[self.san_key()][1]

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
        from . import core as _c
        self.cfg["sanitizer"] = str(self.san_var.currentData())
        _c.save_config(self.cfg)
        self._reconfigure_after_option("Sanitizer " + _c.SANITIZERS[self.san_key()][0])

    def set_build_type(self):
        from . import core as _c
        self.cfg["build_type"] = str(self.type_var.currentData())
        _c.save_config(self.cfg)
        self._reconfigure_after_option("Tipo di build " + self.cfg["build_type"])

    def debug_needs_symbols(self):
        """True se ha avviato una riconfigurazione (progetto senza simboli di debug e l'utente ha accettato)."""
        from . import core as _c
        try:
            txt = _c.Path(self.root_dir, self.build_dir(), "CMakeCache.txt").read_text(errors="replace")
        except OSError:
            return False
        m = re.search(r"^CMAKE_BUILD_TYPE:\w+=(\w*)", txt, re.M)
        bt = m.group(1) if m else ""
        if bt in ("Debug", "RelWithDebInfo"):
            return False
        if QMessageBox.question(self, "CppIDE", f"Il progetto e' configurato come '{bt or 'senza tipo'}', "
                                                "senza simboli di debug: i breakpoint non funzionerebbero.\n\n"
                                                "Riconfigurare in modalita' Debug?") != QMessageBox.Yes:
            return False
        self.cfg["build_type"] = "Debug"
        self.type_var.setCurrentIndex(self.type_var.findData("Debug"))
        _c.save_config(self.cfg)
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
        from . import core as _c
        self.cfg["compiler"] = str(self.compiler_var.currentData())
        _c.save_config(self.cfg)
        self.refresh_targets()
        self.start_lsp()  # ricarica clangd con la cartella di build del nuovo compilatore

    # --- build ed esecuzione
    def ensure_api_query(self):
        """Chiede a CMake il 'codemodel' (file API): serve per conoscere i target eseguibili."""
        from . import core as _c
        try:
            q = _c.Path(self.root_dir, self.build_dir(), ".cmake", "api", "v1", "query")
            q.mkdir(parents=True, exist_ok=True)
            (q / "codemodel-v2").touch()
        except OSError:
            pass

    def exe_targets(self):
        """{nome target: percorso eseguibile} letti dalla risposta del file API di CMake."""
        from . import core as _c
        if not self.root_dir:
            return {}
        bd = os.path.join(self.root_dir, self.build_dir())
        rd = os.path.join(bd, ".cmake", "api", "v1", "reply")
        try:
            idxs = sorted(f for f in os.listdir(rd) if f.startswith("index-") and f.endswith(".json"))
            if not idxs:
                return {}
            index = json.loads(_c.Path(rd, idxs[-1]).read_text())
            cm = next(o for o in index["objects"] if o["kind"] == "codemodel")
            model = json.loads(_c.Path(rd, cm["jsonFile"]).read_text())
            out = {}
            for tg in model["configurations"][0]["targets"]:
                info = json.loads(_c.Path(rd, tg["jsonFile"]).read_text())
                if info.get("type") == "EXECUTABLE" and info.get("artifacts"):
                    out[info["name"]] = os.path.normpath(os.path.join(bd, info["artifacts"][0]["path"]))
            return out
        except (OSError, ValueError, KeyError, StopIteration, IndexError):
            return {}

    def refresh_targets(self):
        names = sorted(self.exe_targets())
        self.target_box.clear()
        self.target_box.addItems(names)
        if self.target_box.currentText() not in names:
            self.target_box.setCurrentIndex(0 if names else -1)

    def configure_cmd(self):
        from . import core as _c
        if not self.root_dir:
            QMessageBox.information(self, "CppIDE", "Apri prima una cartella di progetto.")
            return None
        cmd = ["cmake", "-S", ".", "-B", self.build_dir(), "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON"]
        k = self.compiler_key()
        if k != "auto":
            cxx = shutil.which(k)
            if not cxx:
                self.status.set(f"{k} non trovato nel PATH")
                return None
            cmd.append(f"-DCMAKE_CXX_COMPILER={cxx}")
            cc = shutil.which(_c.COMPILERS[k][2] or "")
            if cc:
                cmd.append(f"-DCMAKE_C_COMPILER={cc}")
        bt = self.cfg.get("build_type", "Debug")
        cmd.append(f"-DCMAKE_BUILD_TYPE={bt}")
        san = _c.SANITIZERS[self.san_key()][2]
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
            QMessageBox.information(self, "CppIDE", "Apri prima una cartella di progetto.")
            return
        if debug and self.dbg:
            return self.dbg_cmd("continue")
        targets = self.exe_targets()
        name = self.target_box.currentText()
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
            args = shlex.split(self.args_entry.text())
        except ValueError as e:
            self.status.set(f"Argomenti non validi: {e}")
            return
        self.save_all()
        from . import core as _c
        self.cfg.setdefault("run_cfg", {})[self.root_dir] = {"target": name, "args": self.args_entry.text()}
        _c.save_config(self.cfg)
        exe = targets[name]
        build = ["cmake", "--build", self.build_dir(), "--target", name, "-j", str(os.cpu_count() or 2)]
        if debug:
            self.run_cmds([build], then=lambda: self.dbg_launch(exe, args, os.path.dirname(exe)))
            return
        # output a righe anche se il programma e' su pipe; stdbuf usa LD_PRELOAD, che ASan/TSan non tollerano
        pre = ["stdbuf", "-oL"] if shutil.which("stdbuf") and self.san_key() == "none" else []
        self.run_cmds([build], run=(pre + [exe] + args, os.path.dirname(exe)))

    def stop_job(self):
        import signal as _signal
        if self.dbg:
            self.dbg_stop()
            return
        p = self.job
        if p is None or p is True:
            return
        self.job_stopped = True
        try:
            os.killpg(os.getpgid(p.pid), _signal.SIGTERM)
        except (OSError, ProcessLookupError):
            try:
                p.terminate()
            except OSError:
                pass

    def run_cmds(self, cmds, restart_lsp=False, then=None, run=None):
        if not self.root_dir:
            QMessageBox.information(self, "CppIDE", "Apri prima una cartella di progetto.")
            return
        if self.job is not None:
            self.status.set("Un'operazione e' gia' in corso (Shift+F5 per fermarla)")
            return
        from . import core as _c
        self.bottom.setCurrentWidget(self.out_frame)
        self.out.clear()
        steps = [(c, self.root_dir, False) for c in cmds] + ([(run[0], run[1], True)] if run else [])
        self.job, self.job_stopped = True, False

        def work():
            ok = True
            for cmd, cwd, is_run in steps:
                _c.ui(self.out_write, "$ " + " ".join(shlex.quote(c) for c in cmd) + "\n")
                try:
                    p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT, start_new_session=True,
                                         env=self.run_env() if is_run else None)
                except OSError as e:
                    _c.ui(self.out_write, f"impossibile avviare {cmd[0]}: {e}\n")
                    ok = False
                    break
                self.job = p
                dec = codecs.getincrementaldecoder("utf-8")(errors="replace")
                fd = p.stdout.fileno()
                while True:  # lettura a blocchi: si vedono anche i prompt senza a-capo
                    chunk = os.read(fd, 4096)
                    if not chunk:
                        break
                    _c.ui(self.out_write, dec.decode(chunk))
                rc = p.wait()
                if self.job_stopped:
                    _c.ui(self.out_write, "[interrotto]\n")
                    ok = False
                    break
                if is_run:
                    _c.ui(self.out_write, f"[processo terminato con codice {rc}]\n")
                elif rc != 0:
                    _c.ui(self.out_write, f"[uscita con codice {rc}]\n")
                    ok = False
                    break
            if ok and not run:
                _c.ui(self.out_write, "[ok]\n")
            _c.ui(self._job_done, ok, restart_lsp, then)

        threading.Thread(target=work, daemon=True).start()

    def _job_done(self, ok, restart_lsp, then):
        self.job = None
        if ok:
            if restart_lsp:
                self.start_lsp()
            if then:
                then()

    def out_write(self, text):
        from . import core as _c
        from PySide6.QtGui import QTextCharFormat
        c = QTextCursor(self.out.document())
        c.movePosition(QTextCursor.End)
        for ln in text.splitlines(keepends=True):
            start = c.position()
            c.insertText(ln)
            if _c.ERR_RX.search(ln):
                f2 = QTextCharFormat()
                f2.setForeground(QColor("#f48771"))
                c.select(start, start + len(ln))  # PySide6: select range (translate/ByPosition absent)
                c.setCharFormat(f2)
        self.out.setTextCursor(c)

    def _out_click(self):
        from . import core as _c
        line = self.out.textCursor().selectedText()
        if not line:
            b = self.out.document().findBlock(self.out.textCursor().position())
            line = b.text()
        # prima i percorsi assoluti (anche dentro le tracce dei sanitizer), poi quelli relativi
        m = re.search(r"(/[^\s:()]+\.\w+):(\d+)(?::(\d+))?", line) or \
            re.match(r"(.+?):(\d+):(?:(\d+):)?", line)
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


from . import core as _core
core_UNUSED_FLAGS = _core.UNUSED_FLAGS
core_HEADER_EXT = _core.HEADER_EXT
