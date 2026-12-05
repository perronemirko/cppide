"""
Mixin file management for the Tk backend of CppIDE. Split from UI/tk/app.py (FilesMixin): new file/class/folder, save-as, rename/delete, contextual menu, Ctrl+P quick open, Ctrl+T symbols, F4 header<->source, external changes.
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
from .core import AI_PROMPTS, SRC_EXT, SYM_GLYPH, _mtime, class_files_text, cmake_add_source, create_text_file, editorconfig, find_counterpart, fuzzy_score, list_project_files, new_file_template, read_file, recovery_drop, ui, uri_to_path, write_text_file
from .quickpick import QuickPick


class FilesMixin:
    """Nuovo file/classe/cartella, salva con nome, rinomina/elimina, menu contestuali, Ctrl+P, Ctrl+T, F4,
    rilevamento delle modifiche esterne."""

    def files_init_ui(self):
        self._files, self._files_rel = [], []
        self._files_root, self._files_time, self._files_busy = None, 0.0, False
        self._qp = None
        self._ext_busy = False
        self._dir_mtime = {}
        for seq, fn in (("<Control-p>", self.quick_open), ("<Control-t>", self.quick_symbol),
                        ("<Control-n>", self.new_file), ("<Control-S>", self.save_as),
                        ("<F4>", self.switch_header_source)):
            self.bind_all(seq, self._global_key(fn))
        self.tree.bind("<Button-3>", self._tree_menu)
        self.bind("<FocusIn>", self._ext_focus, add="+")
        self.after(1000, self._fs_watch_tick)

    def _global_key(self, fn):
        def handler(e):
            if e.widget is self.inp:  # nella chat Ctrl+N/P muovono il cursore come in Emacs
                return None
            fn()
            return "break"
        return handler

    def files_bind_editor(self, ed):
        """Chiamata per ogni editor appena aperto: menu contestuale, tasti, controllo modifiche esterne."""
        ed._mtime = _mtime(ed.path)
        orig = ed.save

        def save_and_track():
            orig()
            ed._mtime = _mtime(ed.path)

        ed.save = save_and_track
        t = ed.text
        t.bind("<Button-3>", lambda e: self.editor_menu(ed, e))
        for seq, fn in (("<Control-p>", self.quick_open), ("<Control-t>", self.quick_symbol),
                        ("<Control-n>", self.new_file)):  # nel Text hanno un significato proprio (Emacs)
            t.bind(seq, lambda e, fn=fn: (fn(), "break")[1])

    # --- utilita'
    def _need_project(self):
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return False
        return True

    def _inside_root(self, path):
        try:
            root = os.path.realpath(self.root_dir)
            return os.path.commonpath([root, os.path.realpath(path)]) == root
        except ValueError:
            return False

    def _default_dir(self):
        try:
            fw = self.focus_get()
        except KeyError:
            fw = None
        if fw is self.tree:
            sel = self.tree.selection()
            v = self.tree.item(sel[0], "values") if sel else None
            if v:
                p = str(v[0])
                return p if os.path.isdir(p) else os.path.dirname(p)
        ed = self.current_editor()
        return os.path.dirname(ed.path) if ed else self.root_dir

    def _after_fs_change(self):
        self._files_time = 0.0
        self.tree_reload()
        self.git_soon()

    # --- albero dei file
    @staticmethod
    def _tree_is_open(tree, iid):
        return str(tree.item(iid, "open")).lower() in ("1", "true")

    def tree_reload(self):
        """Ricostruisce l'albero mantenendo aperte le cartelle che lo erano."""
        if not self.root_dir:
            return
        opened = set()

        def collect(iid):
            for k in self.tree.get_children(iid):
                v = self.tree.item(k, "values")
                if v and self._tree_is_open(self.tree, k):
                    opened.add(str(v[0]))
                    collect(k)

        collect("")
        self.tree.delete(*self.tree.get_children())
        root = self.tree.insert("", "end", text=os.path.basename(self.root_dir) or "/",
                                values=(self.root_dir,), open=True)
        self._fill_tree(root, self.root_dir)

        def reopen(iid):
            for k in self.tree.get_children(iid):
                v = self.tree.item(k, "values")
                p = str(v[0]) if v else ""
                if p in opened and os.path.isdir(p):
                    kids = self.tree.get_children(k)
                    if len(kids) == 1 and self.tree.item(kids[0], "text") == "…":
                        self.tree.delete(kids[0])
                        self._fill_tree(k, p)
                    self.tree.item(k, open=True)
                    reopen(k)

        reopen(root)
        self.git_decorate()

    def _tree_menu(self, e):
        iid = self.tree.identify_row(e.y)
        path = self.root_dir
        if iid:
            self.tree.selection_set(iid)
            self.tree.focus(iid)
            v = self.tree.item(iid, "values")
            if v:
                path = str(v[0])
        if not path:
            return "break"
        isdir = os.path.isdir(path)
        base = path if isdir else os.path.dirname(path)
        m = tk.Menu(self, tearoff=0)
        m.add_command(label="Nuovo file qui...", command=lambda: self.new_file(base))
        m.add_command(label="Nuova classe qui...", command=lambda: self.new_class(base))
        m.add_command(label="Nuova cartella qui...", command=lambda: self.new_folder(base))
        m.add_separator()
        if not isdir:
            m.add_command(label="Apri", command=lambda: self.open_file(path))
        m.add_command(label="Rinomina...", command=lambda: self.rename_path(path))
        m.add_command(label="Elimina...", command=lambda: self.delete_path(path))
        m.add_separator()
        m.add_command(label="Copia percorso", command=lambda: self._copy(path))
        m.add_command(label="Copia percorso relativo",
                      command=lambda: self._copy(os.path.relpath(path, self.root_dir)))
        m.add_command(label="Apri nel terminale", command=lambda: self.open_in_terminal(base))
        m.add_command(label="Mostra nel gestore file", command=lambda: self.reveal(base),
                      state="normal" if shutil.which("xdg-open") else "disabled")
        m.add_separator()
        m.add_command(label="Aggiorna albero", command=self._after_fs_change)
        try:
            m.tk_popup(e.x_root, e.y_root)
        finally:
            m.grab_release()
        return "break"

    def _copy(self, text):
        self.clipboard_clear()
        self.clipboard_append(text)
        self.status.set("Copiato: " + text)

    def open_in_terminal(self, base):
        self.term_focus()
        self.term_send("cd " + shlex.quote(base) + "\n")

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
        name = simpledialog.askstring(
            "Nuovo file", f"Nome del file (anche con sottocartelle, es. util/log.cpp)\nin: {rel}", parent=self)
        if not name or not name.strip():
            return
        path = os.path.normpath(os.path.join(base, name.strip()))
        if not self._inside_root(path):
            messagebox.showerror("CppIDE", "Il file deve stare dentro la cartella del progetto.", parent=self)
            return
        if os.path.isdir(path):
            messagebox.showerror("CppIDE", "Esiste gia' una cartella con questo nome.", parent=self)
            return
        created = not os.path.exists(path)
        if created:
            try:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                create_text_file(path, new_file_template(path))
            except OSError as e:
                messagebox.showerror("CppIDE", f"Impossibile creare il file: {e}", parent=self)
                return
        self._after_fs_change()
        ed = self.open_file(path)
        if ed and created:
            ed.text.mark_set("insert", "end-1c")
            ed.text.see("insert")
        if created and path.lower().endswith(SRC_EXT):
            self._offer_cmake(path)

    def new_folder(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        name = simpledialog.askstring("Nuova cartella", f"Nome della cartella\nin: {os.path.relpath(base, self.root_dir)}",
                                      parent=self)
        if not name or not name.strip():
            return
        path = os.path.normpath(os.path.join(base, name.strip()))
        if not self._inside_root(path):
            messagebox.showerror("CppIDE", "La cartella deve stare dentro il progetto.", parent=self)
            return
        try:
            os.makedirs(path, exist_ok=True)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile creare la cartella: {e}", parent=self)
            return
        self._after_fs_change()

    def new_class(self, base=None):
        if not self._need_project():
            return
        base = base or self._default_dir() or self.root_dir
        name = simpledialog.askstring(
            "Nuova classe", "Nome della classe (anche con namespace, es. geo::Punto)\n"
            f"Crea .h e .cpp in: {os.path.relpath(base, self.root_dir)}", parent=self)
        if not name or not name.strip():
            return
        parts = [p.strip() for p in name.split("::") if p.strip()]
        if not parts or not all(re.fullmatch(r"[A-Za-z_]\w*", p) for p in parts):
            messagebox.showerror("CppIDE", "Nome non valido: usa lettere, cifre e underscore.", parent=self)
            return
        cls, ns = parts[-1], parts[:-1]
        hp, cp = os.path.join(base, cls + ".h"), os.path.join(base, cls + ".cpp")
        clash = [os.path.basename(p) for p in (hp, cp) if os.path.exists(p)]
        if clash:
            messagebox.showerror("CppIDE", "Esistono gia': " + ", ".join(clash), parent=self)
            return
        head, body = class_files_text(cls, ns)
        try:
            create_text_file(hp, head)
            create_text_file(cp, body)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile creare i file: {e}", parent=self)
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
                    txt, cm_fmt = read_file(cm)
                except (OSError, ValueError):
                    txt = None
                rel = os.path.relpath(src, d).replace(os.sep, "/")
                res = cmake_add_source(txt, rel) if txt else None
                if res:
                    new_txt, target = res
                    if new_txt == txt:
                        self.status.set(f"{rel} e' gia' nel target '{target}'")
                        return
                    if messagebox.askyesno(
                            "CMake", f"Aggiungere {rel} al target '{target}' in "
                                     f"{os.path.relpath(cm, root)}?", parent=self):
                        ed = self.editors.get(str(Path(cm).resolve()))
                        if ed and ed.dirty:
                            self.status.set("CMakeLists.txt ha modifiche non salvate: aggiungi il file a mano")
                            return
                        try:
                            write_text_file(cm, new_txt, cm_fmt)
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
        new = str(Path(new).resolve())
        old_path, old_uri = ed.path, ed.uri
        if self.lsp:
            self.lsp.notify("textDocument/didClose", {"textDocument": {"uri": old_uri}})
        self.diags.pop(old_uri, None)
        self.editors.pop(old_path, None)
        self.cfg.get("breakpoints", {}).pop(old_path, None)
        recovery_drop(old_path)
        ed.path, ed.uri = new, Path(new).as_uri()
        self.editors[new] = ed
        ed.version += 1
        ed.lsp_open()
        ed._mtime = _mtime(new)
        self.refresh_tab(ed)

    def save_as(self):
        ed = self.current_editor()
        if not ed:
            return
        p = filedialog.asksaveasfilename(parent=self, initialdir=os.path.dirname(ed.path),
                                         initialfile=os.path.basename(ed.path))
        if not p:
            return
        p = str(Path(p).resolve())
        if p != ed.path and p in self.editors:
            messagebox.showerror("CppIDE", "Quel file e' gia' aperto in un'altra scheda.", parent=self)
            return
        if p != ed.path:
            self._rekey_editor(ed, p)
        try:
            ed.save()
        except OSError as e:
            messagebox.showerror("CppIDE", f"Impossibile salvare: {e}", parent=self)
            return
        self.refresh_problems()
        self.update_help(ed)
        self._after_fs_change()
        self.status.set("Salvato come " + p)

    def rename_path(self, path):
        if os.path.realpath(path) == os.path.realpath(self.root_dir):
            messagebox.showinfo("CppIDE", "La cartella del progetto non si rinomina da qui.", parent=self)
            return
        old = os.path.basename(path)
        name = simpledialog.askstring("Rinomina", f"Nuovo nome per '{old}':", initialvalue=old, parent=self)
        name = (name or "").strip()
        if not name or name == old:
            return
        if "/" in name or name in (".", ".."):
            messagebox.showerror("CppIDE", "Nome non valido.", parent=self)
            return
        new = os.path.join(os.path.dirname(path), name)
        if os.path.exists(new):
            messagebox.showerror("CppIDE", "Esiste gia' un file o una cartella con questo nome.", parent=self)
            return
        rp = os.path.realpath(path)
        try:
            os.rename(path, new)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Rinomina non riuscita: {e}", parent=self)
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
            messagebox.showinfo("CppIDE", "La cartella del progetto non si elimina da qui.", parent=self)
            return
        isdir = os.path.isdir(path) and not os.path.islink(path)
        what = "la cartella e tutto il suo contenuto" if isdir else "il file"
        if not messagebox.askyesno(
                "Elimina", f"Eliminare definitivamente {what} '{os.path.basename(path)}'?\n"
                           "L'operazione non si puo' annullare.", icon="warning", parent=self):
            return
        rp = os.path.realpath(path)
        for ed in list(self.editors.values()):
            if ed.path == rp or ed.path.startswith(rp + os.sep):
                ed.dirty = False  # il file sta per sparire: niente domande
                self.close_tab(ed)
        try:
            shutil.rmtree(path) if isdir else os.remove(path)
        except OSError as e:
            messagebox.showerror("CppIDE", f"Eliminazione non riuscita: {e}", parent=self)
        bp = self.cfg.get("breakpoints", {})
        for k in [k for k in bp if k == rp or k.startswith(rp + os.sep)]:
            bp.pop(k, None)
        self._after_fs_change()

    # --- Ctrl+P: apri file veloce
    def files_index(self, force=False):
        root = self.root_dir
        if not root or self._files_busy:
            return
        if not force and self._files_root == root and time.time() - self._files_time < 20:
            return
        self._files_busy = True

        def work():
            ui(self._files_ready, root, sorted(list_project_files(root)))

        threading.Thread(target=work, daemon=True).start()

    def _files_ready(self, root, files):
        self._files_busy = False
        if root != self.root_dir:  # nel frattempo e' cambiato il progetto
            self.files_index(force=True)
            return
        self._files_root, self._files_time, self._files = root, time.time(), files
        self._files_rel = []
        for f in files:
            rel = os.path.relpath(f, root).replace(os.sep, "/")
            self._files_rel.append((rel, rel.lower(), f))
        dlg = self._qp
        try:
            if dlg is not None and dlg.winfo_exists() and dlg.kind == "files":
                dlg._run()
        except tk.TclError:
            pass

    def _close_qp(self):
        try:
            if self._qp is not None and self._qp.winfo_exists():
                self._qp.destroy()
        except tk.TclError:
            pass
        self._qp = None

    def quick_open(self):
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
                    s = fuzzy_score(text, low)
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
            path = uri_to_path(uri)
            line, col = rng["start"]["line"] + 1, rng["start"]["character"]
            rel = os.path.relpath(path, self.root_dir) if self.root_dir else path
            cont = s.get("containerName")
            label = SYM_GLYPH.get(s.get("kind"), "· ") + s.get("name", "?")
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
                    files = list_project_files(self.root_dir) if self.root_dir else \
                        [os.path.join(d, n) for n in os.listdir(d)]
                except OSError:
                    files = []
            alt = find_counterpart(ed.path, files)
            if alt:
                self.goto(alt, 1, 0)
            else:
                self.status.set("Nessun header/sorgente corrispondente trovato")

        if self.lsp:  # estensione di clangd: usa il compile_commands.json, quindi e' la risposta piu' precisa
            self.lsp.request("textDocument/switchSourceHeader", {"uri": ed.uri},
                             lambda r: self.goto(uri_to_path(r), 1, 0) if r else fallback())
        else:
            fallback()

    # --- menu contestuale dell'editor
    def editor_menu(self, ed, e):
        t = ed.text
        idx = t.index(f"@{e.x},{e.y}")
        try:
            inside = t.compare(t.index("sel.first"), "<=", idx) and t.compare(idx, "<", t.index("sel.last"))
        except tk.TclError:
            inside = False
        if not inside:
            t.tag_remove("sel", "1.0", "end")
            t.mark_set("insert", idx)
        t.focus_set()
        has_sel = bool(t.tag_ranges("sel"))
        lsp = "normal" if self.lsp else "disabled"
        m = tk.Menu(self, tearoff=0)
        m.add_command(label="Vai alla definizione   F12", command=ed.goto_def, state=lsp)
        m.add_command(label="Vai alla dichiarazione", state=lsp,
                      command=lambda: ed.goto_def(method="textDocument/declaration"))
        m.add_command(label="Trova riferimenti   Shift+F12", command=ed.find_refs, state=lsp)
        m.add_command(label="Rinomina simbolo...   F2", command=ed.rename, state=lsp)
        m.add_command(label="Passa a header/sorgente   F4", command=self.switch_header_source)
        m.add_separator()
        m.add_command(label="Taglia", command=lambda: t.event_generate("<<Cut>>"),
                      state="normal" if has_sel else "disabled")
        m.add_command(label="Copia", command=lambda: t.event_generate("<<Copy>>"),
                      state="normal" if has_sel else "disabled")
        m.add_command(label="Incolla", command=lambda: t.event_generate("<<Paste>>"))
        m.add_command(label="Seleziona tutto", command=lambda: t.tag_add("sel", "1.0", "end-1c"))
        m.add_separator()
        m.add_command(label="Formatta   Ctrl+Shift+I", command=ed.format, state=lsp)
        m.add_command(label="Correzioni rapide   Ctrl+.", command=ed.quick_fix, state=lsp)
        m.add_command(label="Commenta/decommenta   Ctrl+/", command=ed.toggle_comment)
        m.add_separator()
        ai = tk.Menu(m, tearoff=0)
        for label, prompt in AI_PROMPTS:
            ai.add_command(label=label, command=lambda p=prompt: self.ai_ask(p))
        m.add_cascade(label="Chiedi all'AI", menu=ai)
        try:
            m.tk_popup(e.x_root, e.y_root)
        finally:
            m.grab_release()
        return "break"

    def ai_ask(self, prompt):
        ed = self.current_editor()
        if ed and not ed.text.tag_ranges("sel"):
            prompt += f" (mi riferisco al codice alla riga {ed.text.index('insert').split('.')[0]})"
        self.use_ctx.set(True)
        self.inp.delete("1.0", "end")
        self.inp.insert("1.0", prompt)
        self.ai_send()

    # --- modifiche fatte fuori dall'IDE
    def _ext_focus(self, e):
        if e.widget is self:
            self.after(200, self.check_external)

    def check_external(self):
        if self._ext_busy:
            return
        self._ext_busy = True
        try:
            for ed in list(self.editors.values()):
                cur, old = _mtime(ed.path), getattr(ed, "_mtime", None)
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
                    if messagebox.askyesno(
                            "CppIDE", f"{name} e' stato modificato fuori dall'IDE, ma hai modifiche non salvate.\n\n"
                                      "Ricaricarlo dal disco? (le tue modifiche andranno perse)", parent=self):
                        self.reload_editor(ed)
                else:
                    self.reload_editor(ed)
                    self.status.set(f"{name} ricaricato: era cambiato sul disco")
        finally:
            self._ext_busy = False

    # --- detection of new/removed files (external): watch mtime of open folders
    def _fs_snapshot(self):
        """Return {dir_path: mtime} for every folder currently expanded in the tree."""
        snap = {}

        def walk(iid):
            for k in self.tree.get_children(iid):
                v = self.tree.item(k, "values")
                p = str(v[0]) if v else ""
                if p and os.path.isdir(p) and self._tree_is_open(self.tree, k):
                    try:
                        snap[p] = os.stat(p).st_mtime_ns
                    except OSError:
                        snap[p] = None
                    walk(k)

        walk("")
        return snap

    def _fs_watch_tick(self):
        if not self.root_dir:
            return
        try:
            snap = self._fs_snapshot()
        except tk.TclError:
            return
        changed = any(snap.get(p) != m for p, m in self._dir_mtime.items()) or \
                  any(snap.get(p) != m for p, m in snap.items() if p not in self._dir_mtime)
        self._dir_mtime = snap
        if changed:
            self._after_fs_change()
        self.after(1000, self._fs_watch_tick)

    def reload_editor(self, ed):
        """Rilegge il file dal disco mantenendo cursore, scorrimento e breakpoint."""
        try:
            ed.ec = editorconfig(ed.path)
            data, ed.fmt = read_file(ed.path, ed.ec)
        except (OSError, ValueError) as e:
            self.status.set(f"Impossibile rileggere {os.path.basename(ed.path)}: {e}")
            return
        recovery_drop(ed.path)
        t = ed.text
        if ed._job:
            ed.after_cancel(ed._job)
            ed._job = None
        pos, y = t.index("insert"), t.yview()[0]
        bps = ed.bp_lines()
        for mk in [mk for mk in t.mark_names() if mk.startswith("bp_")]:
            t.mark_unset(mk)
        t.delete("1.0", "end")
        t.insert("1.0", data)
        t.edit_reset()
        t.edit_modified(False)
        ed.dirty = False
        self.refresh_tab(ed)
        for ln in bps:
            ed.add_bp(ln)
        try:
            t.mark_set("insert", pos)
        except tk.TclError:
            pass
        ed.highlight()
        ed.update_lines()
        ed.sync()
        t.yview_moveto(y)
        ed.lines.yview_moveto(y)
        ed._mtime = _mtime(ed.path)
        self.update_help(ed)
        self.update_outline(ed)
        self.update_fmt()
