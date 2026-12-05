"""Mixin gestione file per la UI Qt di CppIDE. Portato da UI/tk/app.py (FilesMixin):
nuovo file/classe/cartella, salva con nome, rinomina/elimina, menu contestuali,
Ctrl+P apri file veloce, Ctrl+T simboli, F4 header<->sorgente, modifiche esterne."""
import os
import re
import shutil
import threading

from PySide6.QtCore import Qt, QTimer
from PySide6.QtWidgets import (QApplication, QFileDialog, QInputDialog, QLabel, QLineEdit,
                               QListWidget, QMessageBox, QPushButton, QSplitter, QTextEdit,
                               QVBoxLayout, QWidget)

from . import core


class FilesMixin:
    def files_init_ui(self):
        self._files, self._files_rel = [], []
        self._files_root, self._files_time, self._files_busy = None, 0.0, False
        self._qp = None
        self._ext_busy = False
        self._dir_mtime = {}
        self._fs_job = QTimer(self)
        self._fs_job.timeout.connect(self._fs_watch_tick)
        self._fs_job.start(1000)

    # --- utilita'
    def _need_project(self):
        if not self.root_dir:
            QMessageBox.information(self, "CppIDE", "Apri prima una cartella di progetto.")
            return False
        return True

    def _inside_root(self, path):
        try:
            root = os.path.realpath(self.root_dir)
            return os.path.commonpath([root, os.path.realpath(path)]) == root
        except ValueError:
            return False

    def _default_dir(self):
        sel = self.tree.currentItem()
        if sel:
            p = sel.data(0, Qt.UserRole) or ""
            if p and (os.path.isdir(p) or not os.path.isfile(p)):
                return p if os.path.isdir(p) else os.path.dirname(p)
        ed = self.current_editor()
        return os.path.dirname(ed.path) if ed else self.root_dir

    def _after_fs_change(self):
        self._files_time = 0.0
        self.tree_reload()
        self.git_soon()

    # --- albero dei file
    def tree_reload(self):
        """Ricostruisce l'albero mantenendo aperte le cartelle che lo erano."""
        if not self.root_dir:
            return
        opened = set()

        def collect(item):
            for i in range(item.childCount()):
                k = item.child(i)
                p = k.data(0, Qt.UserRole) or ""
                if p and k.isExpanded():
                    opened.add(p)
                    collect(k)

        for i in range(self.tree.topLevelItemCount()):
            collect(self.tree.topLevelItem(i))
        self.tree.clear()
        root = self._tree_add(None, self.root_dir, os.path.basename(self.root_dir) or "/")
        root.setExpanded(True)
        self._fill_tree(root, self.root_dir)

        def reopen(item):
            for i in range(item.childCount()):
                k = item.child(i)
                p = k.data(0, Qt.UserRole) or ""
                if p in opened and os.path.isdir(p):
                    kids = [k.child(j) for j in range(k.childCount())]
                    if len(kids) == 1 and (kids[0].text(0) or "") == "…":
                        k.removeChild(kids[0])
                        self._fill_tree(k, p)
                    k.setExpanded(True)
                    reopen(k)

        reopen(root)
        self.git_decorate()

    def _tree_add(self, parent_item, path, label):
        from PySide6.QtWidgets import QTreeWidgetItem
        if parent_item is None:
            it = QTreeWidgetItem(self.tree, [label])
        else:
            it = QTreeWidgetItem(parent_item, [label])
        it.setData(0, Qt.UserRole, path)
        return it

    def _fill_tree(self, item, path):
        try:
            entries = sorted(os.scandir(path), key=lambda e: (not e.is_dir(), e.name.lower()))
        except OSError:
            return
        for e in entries:
            if e.name.startswith(".") or e.name == "__pycache__" or e.name == "build" or e.name.startswith("build-"):
                continue
            it = self._tree_add(item, e.path, e.name)
            if e.is_dir():
                from PySide6.QtWidgets import QTreeWidgetItem
                QTreeWidgetItem(it, ["…"])

    def _tree_open(self):
        item = self.tree.currentItem()
        if not item:
            return
        p = item.data(0, Qt.UserRole) or ""
        if os.path.isdir(p):
            kids = [item.child(i) for i in range(item.childCount())]
            if len(kids) == 1 and (kids[0].text(0) or "") == "…":
                item.removeChild(kids[0])
                self._fill_tree(item, p)
                self.git_decorate()

    def _tree_dbl(self):
        item = self.tree.currentItem()
        if not item:
            return
        p = item.data(0, Qt.UserRole) or ""
        if os.path.isfile(p):
            self.open_file(p)

    # --- menu contestuale dell'albero
    def _tree_menu(self, pos):
        from PySide6.QtWidgets import QMenu
        item = self.tree.itemAt(pos)
        path = self.root_dir
        if item:
            self.tree.setCurrentItem(item)
            p = item.data(0, Qt.UserRole) or ""
            if p:
                path = p
        if not path:
            return
        isdir = os.path.isdir(path)
        base = path if isdir else os.path.dirname(path)
        m = QMenu(self)
        m.addAction("Nuovo file qui...", lambda: self.new_file(base))
        m.addAction("Nuova classe qui...", lambda: self.new_class(base))
        m.addAction("Nuova cartella qui...", lambda: self.new_folder(base))
        m.addSeparator()
        if not isdir:
            m.addAction("Apri", lambda: self.open_file(path))
        m.addAction("Rinomina...", lambda: self.rename_path(path))
        m.addAction("Elimina...", lambda: self.delete_path(path))
        m.addSeparator()
        m.addAction("Copia percorso", lambda: self._copy(path))
        m.addAction("Copia percorso relativo",
                    lambda: self._copy(os.path.relpath(path, self.root_dir)))
        m.addAction("Apri nel terminale", lambda: self.open_in_terminal(base))
        act = m.addAction("Mostra nel gestore file")
        if not shutil.which("xdg-open"):
            act.setEnabled(False)
        act.triggered.connect(lambda: self.reveal(base))
        m.addSeparator()
        m.addAction("Aggiorna albero", self._after_fs_change)
        m.exec(self.tree.viewport().mapToGlobal(pos))

    def _copy(self, text):
        QApplication.clipboard().setText(text)
        self.status.set("Copiato: " + text)

    def open_in_terminal(self, base):
        import shlex as _shlex
        self.term_focus()
        self.term_send("cd " + _shlex.quote(base) + "\n")

    def reveal(self, base):
        try:
            subprocess.Popen(["xdg-open", base], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, start_new_session=True)
        except OSError as e:
            self.status.set(f"Impossibile aprire il gestore file: {e}")

    # --- nuovo file / classe / cartella
    def new_file(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        rel = os.path.relpath(base, self.root_dir)
        name, ok = QInputDialog.getText(self, "Nuovo file",
                                        f"Nome del file (anche con sottocartelle, es. util/log.cpp)\nin: {rel}")
        if not ok or not name.strip():
            return
        path = os.path.normpath(os.path.join(base, name.strip()))
        if not self._inside_root(path):
            QMessageBox.critical(self, "CppIDE", "Il file deve stare dentro la cartella del progetto.")
            return
        if os.path.isdir(path):
            QMessageBox.critical(self, "CppIDE", "Esiste gia' una cartella con questo nome.")
            return
        created = not os.path.exists(path)
        if created:
            try:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                core.create_text_file(path, core.new_file_template(path))
            except OSError as e:
                QMessageBox.critical(self, "CppIDE", f"Impossibile creare il file: {e}")
                return
        self._after_fs_change()
        ed = self.open_file(path)
        if created and path.lower().endswith(core.SRC_EXT):
            self._offer_cmake(path)

    def new_folder(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        name, ok = QInputDialog.getText(
            self, "Nuova cartella", f"Nome della cartella\nin: {os.path.relpath(base, self.root_dir)}")
        if not ok or not name.strip():
            return
        path = os.path.normpath(os.path.join(base, name.strip()))
        if not self._inside_root(path):
            QMessageBox.critical(self, "CppIDE", "La cartella deve stare dentro il progetto.")
            return
        try:
            os.makedirs(path, exist_ok=True)
        except OSError as e:
            QMessageBox.critical(self, "CppIDE", f"Impossibile creare la cartella: {e}")
            return
        self._after_fs_change()

    def new_class(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        name, ok = QInputDialog.getText(
            self, "Nuova classe", "Nome della classe (anche con namespace, es. geo::Punto)\n"
                                  f"Crea .h e .cpp in: {os.path.relpath(base, self.root_dir)}")
        if not ok or not name.strip():
            return
        parts = [p.strip() for p in name.split("::") if p.strip()]
        if not parts or not all(re.fullmatch(r"[A-Za-z_]\w*", p) for p in parts):
            QMessageBox.critical(self, "CppIDE", "Nome non valido: usa lettere, cifre e underscore.")
            return
        cls, ns = parts[-1], parts[:-1]
        hp, cp = os.path.join(base, cls + ".h"), os.path.join(base, cls + ".cpp")
        clash = [os.path.basename(p) for p in (hp, cp) if os.path.exists(p)]
        if clash:
            QMessageBox.critical(self, "CppIDE", "Esistono gia': " + ", ".join(clash))
            return
        head, body = core.class_files_text(cls, ns)
        try:
            core.create_text_file(hp, head)
            core.create_text_file(cp, body)
        except OSError as e:
            QMessageBox.critical(self, "CppIDE", f"Impossibile creare i file: {e}")
            return
        self._after_fs_change()
        self.open_file(cp)
        self.open_file(hp)
        self._offer_cmake(cp)

    def _offer_cmake(self, src):
        """Propone di aggiungere il sorgente al CMakeLists.txt piu' vicino che elenca i file a mano."""
        d, root = os.path.dirname(src), self.root_dir
        while True:
            cm = os.path.join(d, "CMakeLists.txt")
            if os.path.isfile(cm):
                try:
                    txt, cm_fmt = core.read_file(cm)
                except (OSError, ValueError):
                    txt = None
                rel = os.path.relpath(src, d).replace(os.sep, "/")
                res = core.cmake_add_source(txt, rel) if txt else None
                if res:
                    new_txt, target = res
                    if new_txt == txt:
                        self.status.set(f"{rel} e' gia' nel target '{target}'")
                        return
                    if QMessageBox.question(
                            self, "CMake", f"Aggiungere {rel} al target '{target}' in "
                                           f"{os.path.relpath(cm, root)}?") == QMessageBox.Yes:
                        ed = self.editors.get(str(self._resolve(cm)))
                        if ed and ed.dirty:
                            self.status.set("CMakeLists.txt ha modifiche non salvate: aggiungi il file a mano")
                            return
                        try:
                            core.write_text_file(cm, new_txt, cm_fmt)
                        except OSError as e:
                            self.status.set(f"Impossibile scrivere {cm}: {e}")
                            return
                        if ed:
                            self.reload_editor(ed)
                        self.status.set(f"{rel} aggiunto al target '{target}': premi F6 per riconfigurare")
                    return
            if os.path.realpath(d) == os.path.realpath(root) or os.path.dirname(d) == d:
                break
            d = os.path.dirname(d)
        self.status.set("File creato. Se CMake usa file(GLOB) premi F6 per rileggerli, "
                        "altrimenti aggiungilo al CMakeLists.txt")

    # --- salva con nome / rinomina / elimina
    def _rekey_editor(self, ed, new):
        """L'editor ora corrisponde a un altro percorso (salva con nome, rinomina di file o cartelle)."""
        new = str(self._resolve(new))
        old_path, old_uri = ed.path, ed.uri
        if self.lsp:
            self.lsp.notify("textDocument/didClose", {"textDocument": {"uri": old_uri}})
        self.diags.pop(old_uri, None)
        self.editors.pop(old_path, None)
        self.cfg.get("breakpoints", {}).pop(old_path, None)
        core.recovery_drop(old_path)
        ed.path, ed.uri = new, core.Path(new).as_uri()
        self.editors[new] = ed
        ed.version += 1
        ed.lsp_open()
        ed._mtime = core._mtime(new)
        self.refresh_tab(ed)

    def save_as(self):
        ed = self.current_editor()
        if not ed:
            return
        p, _f = QFileDialog.getSaveFileName(
            self, "Salva con nome", os.path.join(os.path.dirname(ed.path), os.path.basename(ed.path)))
        if not p:
            return
        p = str(self._resolve(p))
        if p != ed.path and p in self.editors:
            QMessageBox.critical(self, "CppIDE", "Quel file e' gia' aperto in un'altra scheda.")
            return
        if p != ed.path:
            self._rekey_editor(ed, p)
        try:
            ed.save()
        except OSError as e:
            QMessageBox.critical(self, "CppIDE", f"Impossibile salvare: {e}")
            return
        self.refresh_problems()
        self.update_help(ed)
        self._after_fs_change()
        self.status.set("Salvato come " + p)

    def rename_path(self, path):
        if os.path.realpath(path) == os.path.realpath(self.root_dir):
            QMessageBox.information(self, "CppIDE", "La cartella del progetto non si rinomina da qui.")
            return
        old = os.path.basename(path)
        name, ok = QInputDialog.getText(self, "Rinomina", f"Nuovo nome per '{old}':", text=old)
        name = (name or "").strip()
        if not ok or not name or name == old:
            return
        if "/" in name or name in (".", ".."):
            QMessageBox.critical(self, "CppIDE", "Nome non valido.")
            return
        new = os.path.join(os.path.dirname(path), name)
        if os.path.exists(new):
            QMessageBox.critical(self, "CppIDE", "Esiste gia' un file o una cartella con questo nome.")
            return
        rp = os.path.realpath(path)
        try:
            os.rename(path, new)
        except OSError as e:
            QMessageBox.critical(self, "CppIDE", f"Rinomina non riuscita: {e}")
            return
        nrp = os.path.realpath(new)
        bp = self.cfg.get("breakpoints", {})
        for k in [k for k in bp if k == rp or k.startswith(rp + os.sep)]:
            bp[nrp + k[len(rp):]] = bp.pop(k)
        for ed in list(self.editors.values()):
            if ed.path == rp or ed.path.startswith(rp + os.sep):
                self._rekey_editor(ed, nrp + ed.path[len(rp):])
        self.refresh_problems()
        self._after_fs_change()

    def delete_path(self, path):
        if os.path.realpath(path) == os.path.realpath(self.root_dir):
            QMessageBox.information(self, "CppIDE", "La cartella del progetto non si elimina da qui.")
            return
        isdir = os.path.isdir(path) and not os.path.islink(path)
        what = "la cartella e tutto il suo contenuto" if isdir else "il file"
        if QMessageBox.question(
                self, "Elimina", f"Eliminare definitivamente {what} '{os.path.basename(path)}'?\n"
                                 "L'operazione non si puo' annullare.") != QMessageBox.Yes:
            return
        rp = os.path.realpath(path)
        for ed in list(self.editors.values()):
            if ed.path == rp or ed.path.startswith(rp + os.sep):
                ed.dirty = False  # il file sta per sparire: niente domande
                self.close_tab(ed)
        try:
            shutil.rmtree(path) if isdir else os.remove(path)
        except OSError as e:
            QMessageBox.critical(self, "CppIDE", f"Eliminazione non riuscita: {e}")
        bp = self.cfg.get("breakpoints", {})
        for k in [k for k in bp if k == rp or k.startswith(rp + os.sep)]:
            bp.pop(k, None)
        self._after_fs_change()

    # --- Ctrl+P: apri file veloce
    def files_index(self, force=False):
        root = self.root_dir
        if not root or self._files_busy:
            return
        import time as _time
        if not force and self._files_root == root and _time.time() - self._files_time < 20:
            return
        self._files_busy = True

        def work():
            core.ui(self._files_ready, root, sorted(core.list_project_files(root)))

        threading.Thread(target=work, daemon=True).start()

    def _files_ready(self, root, files):
        import time as _time
        self._files_busy = False
        if root != self.root_dir:  # nel frattempo e' cambiato il progetto
            self.files_index(force=True)
            return
        self._files_root, self._files_time, self._files = root, _time.time(), files
        self._files_rel = []
        for f in files:
            rel = os.path.relpath(f, root).replace(os.sep, "/")
            self._files_rel.append((rel, rel.lower(), f))
        dlg = self._qp
        if dlg is not None and dlg.isVisible() and getattr(dlg, "kind", "") == "files":
            dlg._run()

    def _close_qp(self):
        if self._qp is not None:
            try:
                self._qp.close()
            except RuntimeError:
                pass
        self._qp = None

    def quick_open(self):
        from .quickpick import QuickPick
        if not self._need_project():
            return
        self._close_qp()
        self.files_index()

        def search(q, deliver):
            if self._files_root != self.root_dir:
                deliver([], "Indicizzazione in corso...")
                return
            m = re.match(r"^(.*?)(?::(\d+))?$", q.strip())
            text, line = m.group(1).lower(), int(m.group(2) or 0)
            if not text:
                opened = [self.editors[p] for p in self.editors]
                rows = [(os.path.relpath(e.path, self.root_dir).replace(os.sep, "/"), e.path) for e in opened]
                seen = {r[1] for r in rows}
                rows += [(rel, ab) for rel, _low, ab in self._files_rel if ab not in seen][:300]
            else:
                scored = []
                for rel, low, ab in self._files_rel:
                    s = core.fuzzy_score(text, low)
                    if s is not None:
                        scored.append((s, rel, ab))
                scored.sort(key=lambda x: (-x[0], len(x[1]), x[1]))
                rows = [(rel, ab) for _s, rel, ab in scored[:300]]
            items = []
            for rel, ab in rows:
                d = os.path.dirname(rel)
                items.append((os.path.basename(rel) + (f"      {d}" if d else ""), (ab, line)))
            deliver(items, f"{len(items)} file" + ("   (nome:riga per saltare a una riga)" if items else ""))

        def pick(data):
            path, line = data
            if line:
                self.goto(path, line, 0)
            else:
                self.open_file(path)

        self._qp = QuickPick(self, "Apri file", search, pick)
        self._qp.kind = "files"

    # --- Ctrl+T: simboli del progetto (indice di clangd)
    def quick_symbol(self):
        from .quickpick import QuickPick
        if not self.lsp:
            self.status.set("clangd non attivo: la ricerca dei simboli ne ha bisogno")
            return
        self._close_qp()

        def search(q, deliver):
            if len(q.strip()) < 2:
                deliver([], "Scrivi almeno 2 caratteri (usa l'indice di clangd, che si completa in background)")
                return
            if not self.lsp:
                deliver([], "clangd non attivo")
                return
            self.lsp.request("workspace/symbol", {"query": q.strip()},
                             lambda res: deliver(self._sym_items(res or [])))

        self._qp = QuickPick(self, "Cerca simbolo", search, lambda d: self.goto(*d), delay=200)
        self._qp.kind = "symbols"

    def _sym_items(self, res):
        out = []
        for s in res[:200]:
            loc = s.get("location") or {}
            uri, rng = loc.get("uri"), loc.get("range")
            if not uri or not rng:
                continue
            path = core.uri_to_path(uri)
            line, col = rng["start"]["line"] + 1, rng["start"]["character"]
            rel = os.path.relpath(path, self.root_dir) if self.root_dir else path
            cont = s.get("containerName")
            label = core.SYM_GLYPH.get(s.get("kind"), "· ") + str(s.get("name", "?"))
            label += (f"    {cont}" if cont else "") + f"    —  {rel}:{line}"
            out.append((label, (path, line, col)))
        return out

    # --- F4: header <-> sorgente
    def switch_header_source(self):
        ed = self.current_editor()
        if not ed:
            return

        def fallback():
            files = self._files if (self._files and self._files_root == self.root_dir) else None
            if files is None:
                try:
                    d = os.path.dirname(ed.path)
                    files = core.list_project_files(self.root_dir) if self.root_dir else \
                        [os.path.join(d, n) for n in os.listdir(d)]
                except OSError:
                    files = []
            alt = core.find_counterpart(ed.path, files)
            if alt:
                self.goto(alt, 1, 0)
            else:
                self.status.set("Nessun header/sorgente corrispondente trovato")

        if self.lsp:  # estensione di clangd: usa il compile_commands.json, quindi e' la risposta piu' precisa
            self.lsp.request("textDocument/switchSourceHeader", {"uri": ed.uri},
                             lambda r: self.goto(core.uri_to_path(r), 1, 0) if r else fallback())
        else:
            fallback()

    # --- menu contestuale dell'editor
    def editor_menu(self, ed, pos):
        from PySide6.QtWidgets import QMenu
        t = ed.text
        p = t.positionAt(pos)
        cur = t.textCursor()
        if not (cur.selectionStart() <= p < cur.selectionEnd()):
            c2 = type(cur)(t.document())
            c2.setPosition(p)
            t.setTextCursor(c2)
        has_sel = bool(t.textCursor().hasSelection())
        lsp_on = self.lsp is not None
        m = QMenu(self)
        a1 = m.addAction("Vai alla definizione   F12")
        a1.triggered.connect(ed.goto_def)
        a1.setEnabled(lsp_on)
        a2 = m.addAction("Vai alla dichiarazione")
        a2.triggered.connect(lambda: ed.goto_def(method="textDocument/declaration"))
        a2.setEnabled(lsp_on)
        a3 = m.addAction("Trova riferimenti   Shift+F12")
        a3.triggered.connect(ed.find_refs)
        a3.setEnabled(lsp_on)
        a4 = m.addAction("Rinomina simbolo...   F2")
        a4.triggered.connect(ed.rename)
        a4.setEnabled(lsp_on)
        a5 = m.addAction("Passa a header/sorgente   F4")
        a5.triggered.connect(self.switch_header_source)
        m.addSeparator()
        c1 = m.addAction("Taglia")
        c1.triggered.connect(lambda: t.cut())
        c1.setEnabled(has_sel)
        c2 = m.addAction("Copia")
        c2.triggered.connect(lambda: t.copy())
        c2.setEnabled(has_sel)
        c3 = m.addAction("Incolla")
        c3.triggered.connect(lambda: t.paste())
        c4 = m.addAction("Seleziona tutto")
        c4.triggered.connect(lambda: t.selectAll())
        m.addSeparator()
        f1 = m.addAction("Formatta   Ctrl+Shift+I")
        f1.triggered.connect(ed.format)
        f1.setEnabled(lsp_on)
        f2 = m.addAction("Correzioni rapide   Ctrl+.")
        f2.triggered.connect(ed.quick_fix)
        f2.setEnabled(lsp_on)
        f3 = m.addAction("Commenta/decommenta   Ctrl+/")
        f3.triggered.connect(ed.toggle_comment)
        m.addSeparator()
        ai = m.addMenu("Chiedi all'AI")
        for label, prompt in core.AI_PROMPTS:
            act = ai.addAction(label)
            act.triggered.connect(lambda _c=False, p=prompt: self.ai_ask(p))
        gp = t.viewport().mapToGlobal(pos)
        m.exec(gp)

    def ai_ask(self, prompt):
        ed = self.current_editor()
        if ed and not ed.text.textCursor().hasSelection():
            prompt += f" (mi riferisco al codice alla riga {ed.cursor_lc()[0]})"
        self.use_ctx.setChecked(True)
        self.inp.setPlainText(prompt)
        self.ai_send()

    # --- modifiche fatte fuori dall'IDE
    # --- detection of new/removed files (external): watch mtime of open folders
    def _fs_snapshot(self):
        """Return {dir_path: mtime} for every folder currently expanded in the tree."""
        snap = {}

        def walk(item):
            for i in range(item.childCount()):
                k = item.child(i)
                p = k.data(0, Qt.UserRole) or ""
                if p and os.path.isdir(p) and k.isExpanded():
                    try:
                        snap[p] = os.stat(p).st_mtime_ns
                    except OSError:
                        snap[p] = None
                    walk(k)

        for i in range(self.tree.topLevelItemCount()):
            walk(self.tree.topLevelItem(i))
        return snap

    def _fs_watch_tick(self):
        if not self.root_dir:
            return
        snap = self._fs_snapshot()
        changed = any(snap.get(p) != m for p, m in self._dir_mtime.items()) or \
                  any(snap.get(p) != m for p, m in snap.items() if p not in self._dir_mtime)
        self._dir_mtime = snap
        if changed:
            self._after_fs_change()

    def check_external(self):
        if self._ext_busy:
            return
        self._ext_busy = True
        try:
            for ed in list(self.editors.values()):
                cur, old = core._mtime(ed.path), getattr(ed, "_mtime", None)
                if cur == old:
                    continue
                name = os.path.basename(ed.path)
                if cur is None:  # eliminato o spostato
                    ed._mtime = None
                    self.status.set(f"{name} non esiste piu' sul disco: il testo resta nell'editor "
                                    "(salva per ricrearlo)")
                    ed.dirty = True
                    self.refresh_tab(ed)
                    continue
                if ed.dirty:
                    ed._mtime = cur  # si chiede una volta sola
                    if QMessageBox.question(
                            self, "CppIDE", f"{name} e' stato modificato fuori dall'IDE, ma hai modifiche non salvate.\n\n"
                                             "Ricaricarlo dal disco? (le tue modifiche andranno perse)") == QMessageBox.Yes:
                        self.reload_editor(ed)
                else:
                    self.reload_editor(ed)
                    self.status.set(f"{name} ricaricato: era cambiato sul disco")
        finally:
            self._ext_busy = False

    def reload_editor(self, ed):
        """Rilegge il file dal disco mantenendo cursore, scorrimento e breakpoint."""
        try:
            ed.ec = core.editorconfig(ed.path)
            data, ed.fmt = core.read_file(ed.path, ed.ec)
        except (OSError, ValueError) as e:
            self.status.set(f"Impossibile rileggere {os.path.basename(ed.path)}: {e}")
            return
        core.recovery_drop(ed.path)
        t = ed.text
        if ed._job:
            ed._job.stop()
            ed._job = None
        pos, y = t.textCursor().position(), t.verticalScrollBar().value()
        bps = set(ed.bp_lines())
        ed.bp_lines_set.clear()
        ed.set_text(data)
        ed.dirty = False
        self.refresh_tab(ed)
        for ln in bps:
            ed.add_bp(ln)
        c = type(t.textCursor())(t.document())
        c.setPosition(min(pos, t.document().characterCount() - 1))
        t.setTextCursor(c)
        t.verticalScrollBar().setValue(y)
        ed._mtime = core._mtime(ed.path)
        self.update_help(ed)
        self.update_outline(ed)
        self.update_fmt()


import subprocess
