"""Mixin pannelli Git, Test e Assembly per la UI Qt di CppIDE. Portati da UI/tk/app.py."""
import os
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time

from PySide6.QtCore import Qt, QTimer
from PySide6.QtGui import QPalette, QColor, QTextCharFormat, QTextCursor
from PySide6.QtWidgets import (QCheckBox, QComboBox, QHBoxLayout, QHeaderView, QLabel, QLineEdit,
                               QListWidget, QMessageBox, QPushButton, QSplitter, QTextEdit, QTreeWidget,
                               QTreeWidgetItem, QVBoxLayout, QWidget)

from . import core


class GitMixin:
    """Stato dei file nell'albero, diff, stage e commit (usa il comando git)."""

    def git_init(self):
        self.git_root = None
        self.git_files = []   # [(X, Y, percorso nell'albero, percorso relativo al repository)]
        self.git_codes = {}   # percorso -> lettera di stato
        self.git_dirs = {}    # cartella -> lettera piu' grave tra i file contenuti
        self._git_job = None
        self._git_busy = False
        self._git_again = False

    def _build_git(self):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(2, 2, 2, 2)
        top = QHBoxLayout()
        self.git_branch = QLabel("")
        top.addWidget(self.git_branch)
        b1 = QPushButton("Aggiorna")
        b2 = QPushButton("Stage")
        b3 = QPushButton("Unstage")
        b1.clicked.connect(self.git_refresh)
        b2.clicked.connect(self.git_stage)
        b3.clicked.connect(self.git_unstage)
        top.addWidget(b1)
        top.addWidget(b2)
        top.addWidget(b3)
        top.addStretch(1)
        v.addLayout(top)
        pw = QSplitter(Qt.Horizontal)
        self.git_list = QListWidget()
        self.git_list.setFont(self.fonts["problems"])
        self.git_list.setSelectionMode(QListWidget.ExtendedSelection)
        self.git_list.itemSelectionChanged.connect(lambda: self.git_show_diff())
        self._git_open_action = None

        def _dbl(_i):
            sel = self.git_list.currentRow()
            if sel >= 0 and os.path.isfile(self.git_files[sel][2]):
                self.open_file(self.git_files[sel][2])

        self.git_list.itemDoubleClicked.connect(lambda _i: _dbl(None))
        pw.addWidget(self.git_list)
        df = QWidget()
        dv = QVBoxLayout(df)
        dv.setContentsMargins(0, 0, 0, 0)
        self.git_diff = QTextEdit()
        self.git_diff.setReadOnly(True)
        self.git_diff.setFont(self.fonts["output"])
        pal = self.git_diff.palette()
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        self.git_diff.setPalette(pal)
        dv.addWidget(self.git_diff, 1)
        pw.addWidget(df)
        v.addWidget(pw, 1)
        bot = QHBoxLayout()
        self.git_msg_entry = QLineEdit()
        self.git_msg_entry.returnPressed.connect(self.git_commit)
        bot.addWidget(self.git_msg_entry, 1)
        bc = QPushButton("Commit")
        bc.clicked.connect(self.git_commit)
        bot.addWidget(bc)
        v.addLayout(bot)
        return f

    def git_run(self, args, cb=None, cwd=None):
        cwd = cwd or self.git_root or self.root_dir
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
        if args[:1] == ["status"]:
            env["GIT_OPTIONAL_LOCKS"] = "0"  # lo stato non deve mai bloccare altri git in corso

        def work():
            try:
                p = subprocess.run(["git", *args], cwd=cwd, env=env, capture_output=True, text=True,
                                   errors="replace", timeout=120, stdin=subprocess.DEVNULL)
                res = (p.returncode, p.stdout, p.stderr)
            except (OSError, subprocess.SubprocessError) as e:
                res = (127, "", str(e))
            if cb:
                core.ui(cb, *res)

        threading.Thread(target=work, daemon=True).start()

    def git_soon(self, ms=600):
        if self._git_job:
            self._git_job.stop()
        self._git_job = QTimer(self)
        self._git_job.setSingleShot(True)
        self._git_job.timeout.connect(self.git_refresh)
        self._git_job.start(ms)

    def git_refresh(self):
        self._git_job = None
        if not self.root_dir:
            return
        if self._git_busy:
            self._git_again = True
            return
        self._git_busy = True
        root = self.root_dir

        def got_root(rc, out, _err):
            if rc != 0:
                self._git_apply(None, "", [])
                return
            top = os.path.realpath(out.strip())
            self.git_run(["status", "--porcelain=v1", "-z", "--branch"],
                         lambda rc2, o2, _e2: self._git_status(top, rc2, o2), cwd=root)

        self.git_run(["rev-parse", "--show-toplevel"], got_root, cwd=root)

    def _git_status(self, top, rc, out):
        branch, files, recs, i = "", [], out.split("\0"), 0
        real_root = os.path.realpath(self.root_dir)
        while i < len(recs):
            r = recs[i]
            i += 1
            if not r:
                continue
            if r.startswith("## "):
                branch = r[3:]
                continue
            x, y, rel = r[0], r[1], r[3:]
            if x in "RC":
                i += 1  # il record successivo e' il nome originale
            full = os.path.normpath(os.path.join(top, rel))
            if full == real_root or full.startswith(real_root + os.sep):
                full = os.path.normpath(os.path.join(self.root_dir, os.path.relpath(full, real_root)))
            files.append((x, y, full, rel))
        self._git_apply(top, branch, files)

    def _git_apply(self, top, branch, files):
        self.git_root, self.git_files = top, files
        codes = {}
        for x, y, p, _rel in files:
            if "U" in (x, y) or (x == y and x in "AD"):
                c = "!"
            elif x == "?":
                c = "U"
            elif "D" in (x, y):
                c = "D"
            elif x == "A":
                c = "A"
            elif x in "RC":
                c = "R"
            else:
                c = "M"
            codes[p] = c
        dirs = {}
        for p, c in codes.items():
            d = os.path.dirname(p)
            while d.startswith(self.root_dir):
                if core.GIT_RANK[c] > core.GIT_RANK.get(dirs.get(d), 0):
                    dirs[d] = c
                if d == self.root_dir:
                    break
                d = os.path.dirname(d)
        self.git_codes, self.git_dirs = codes, dirs
        self.git_list.clear()
        core.keep_none(len(files))  # bilanciare the leaked DECREF of None by addItem (PySide6 bug)
        for x, y, _p, rel in files:
            self.git_list.addItem(f"{x}{y}  {rel}")
        self.git_branch.setText(("⎇ " + branch.split("...")[0]) if top else "Non e' un repository Git")
        self.git_decorate()
        self._git_busy = False
        if self._git_again:
            self._git_again = False
            self.git_refresh()

    def git_decorate(self):
        t = self.tree

        def walk(item, inherit):
            for i in range(item.childCount()):
                k = item.child(i)
                p = k.data(0, Qt.UserRole) or ""
                if not p:
                    continue
                code = self.git_codes.get(p) or inherit
                dcode = self.git_dirs.get(p)
                mark, col = (code, code) if code else (("●", dcode) if dcode else ("", None))
                base = os.path.basename(p) or p
                k.setText(0, base + (f"   {mark}" if mark else ""))
                if col:
                    k.setForeground(0, QColor(core.GIT_COLORS[col]))
                else:
                    k.setForeground(0, QColor("#d4d4d4"))
                walk(k, "U" if code == "U" else None)

        for i in range(t.topLevelItemCount()):
            walk(t.topLevelItem(i), None)

    def git_show_diff(self):
        sel = self.git_list.currentRow()
        if sel is None or sel < 0:
            return
        x, y, _p, rel = self.git_files[sel]
        if x == "?" and y == "?":
            args = ["diff", "--no-index", "--", "/dev/null", rel]
        else:
            args = ["diff", "HEAD", "--", rel]

        def done(rc, out, err):
            if rc not in (0, 1) and args[1] == "diff" and "HEAD" in args:  # repository senza commit
                return self.git_run(["diff", "--cached", "--", rel], done)
            d = self.git_diff
            html = []
            for ln in (out or err or "(nessuna differenza)").splitlines():
                if ln.startswith("@@"):
                    col = "#4fc1ff"
                elif ln.startswith(("diff ", "index ", "+++", "---", "new file", "deleted file")):
                    col = "#858585"
                elif ln.startswith("+"):
                    col = "#73c991"
                elif ln.startswith("-"):
                    col = "#f48771"
                else:
                    col = None
                esc = ln.replace("&", "&").replace("<", "<").replace(">", ">")
                html.append(f'<span style="color:{col}">{esc}</span>' if col else esc)
            d.setHtml("\n".join(html))

        self.git_run(args, done)

    def _git_selected(self):
        return [self.git_files[i.row()][3] for i in self.git_list.selectedItems()]

    def git_stage(self):
        rels = self._git_selected()
        self.git_run(["add", "--", *rels] if rels else ["add", "-A"], lambda *a: self.git_refresh())

    def git_unstage(self):
        rels = self._git_selected() or ["."]

        def fallback(rc, _o, _e):
            if rc != 0:  # repository senza commit: restore --staged non funziona
                self.git_run(["rm", "--cached", "-r", "-q", "--", *rels], lambda *a: self.git_refresh())
            else:
                self.git_refresh()

        self.git_run(["restore", "--staged", "--", *rels], fallback)

    def git_commit(self):
        msg = self.git_msg_entry.text().strip()
        if not self.git_root:
            self.status.set("Questa cartella non e' un repository Git")
            return
        if not msg:
            self.status.set("Scrivi il messaggio di commit")
            self.bottom.setCurrentWidget(self.git_frame)
            self.git_msg_entry.setFocus()
            return
        self.save_all()

        def done(rc, out, err):
            text = (out + err).strip()
            if rc == 0:
                self.git_msg_entry.clear()
                self.status.set("Commit eseguito: " + (text.splitlines()[0] if text else ""))
            else:
                QMessageBox.critical(self, "Git", text or "commit non riuscito")
            self.git_refresh()

        if any(x not in " ?" for x, _y, _p, _r in self.git_files):
            self.git_run(["commit", "-m", msg], done)
        elif not self.git_files:
            self.status.set("Niente da committare")
        elif QMessageBox.question(self, "CppIDE", "Nessun file in stage. Aggiungere tutte le modifiche "
                                                  "(anche i file nuovi) al commit?") == QMessageBox.Yes:
            self.git_run(["add", "-A"], lambda *a: self.git_run(["commit", "-m", msg], done))

    def git_show_current(self):
        ed = self.current_editor()
        self.bottom.setCurrentWidget(self.git_frame)
        if ed:
            for i, (_x, _y, p, _r) in enumerate(self.git_files):
                if p == ed.path:
                    self.git_list.clearSelection()
                    self.git_list.setCurrentRow(i)
                    self.git_show_diff()
                    return
        self.status.set("Il file corrente non ha modifiche")


class TestMixin:
    """Pannello Test: ctest (quindi anche GoogleTest con gtest_discover_tests), esito per ogni test."""

    def test_init(self):
        self.test_out = {}   # nome -> righe di output
        self.test_log = []   # tutto l'output di ctest
        self._test_cur = None

    def _build_test(self):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(2, 2, 2, 2)
        top = QHBoxLayout()
        b1 = QPushButton("▶ Esegui tutti")
        b2 = QPushButton("▶ Esegui selezionati")
        b3 = QPushButton("Aggiorna elenco")
        b1.clicked.connect(lambda: self.test_run())
        b2.clicked.connect(lambda: self.test_run(True))
        b3.clicked.connect(self.test_list)
        top.addWidget(b1)
        top.addWidget(b2)
        top.addWidget(b3)
        self.test_sum = QLabel("")
        top.addWidget(self.test_sum)
        top.addStretch(1)
        v.addLayout(top)
        pw = QSplitter(Qt.Horizontal)
        tf = QWidget()
        tv = QVBoxLayout(tf)
        tv.setContentsMargins(0, 0, 0, 0)
        self.test_tree = QTreeWidget()
        self.test_tree.setHeaderLabels(("Test", "Esito", "Tempo"))
        self.test_tree.setColumnWidth(0, 300)
        self.test_tree.setColumnWidth(1, 120)
        self.test_tree.setColumnWidth(2, 70)
        self.test_tree.header().setSectionResizeMode(0, QHeaderView.Stretch)
        self.test_tree.itemSelectionChanged.connect(lambda: self._test_show())
        tv.addWidget(self.test_tree, 1)
        pw.addWidget(tf)
        df = QWidget()
        dv = QVBoxLayout(df)
        dv.setContentsMargins(0, 0, 0, 0)
        self.test_det = QTextEdit()
        self.test_det.setReadOnly(True)
        self.test_det.setFont(self.fonts["output"])
        pal = self.test_det.palette()
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        self.test_det.setPalette(pal)
        dv.addWidget(self.test_det, 1)
        pw.addWidget(df)
        v.addWidget(pw, 1)
        return f

    def _test_set(self, name, res=None, secs=None, tag="idle"):
        t = self.test_tree
        item = None
        for i in range(t.topLevelItemCount()):
            if t.topLevelItem(i).text(0) == name:
                item = t.topLevelItem(i)
                break
        if not item:
            item = QTreeWidgetItem(t, [name])
        item.setText(1, res or "")
        item.setText(2, f"{secs} s" if secs else "")
        col = {"ok": "#73c991", "fail": "#f14c4c", "run": "#e2c08d", "idle": "#858585"}[tag]
        item.setForeground(1, QColor(col))

    def test_list(self):
        """Legge l'elenco dei test con 'ctest -N' (non li esegue)."""
        if not self.root_dir:
            return
        bd = os.path.join(self.root_dir, self.build_dir())
        self.test_tree.clear()
        if not os.path.isfile(os.path.join(bd, "CTestTestfile.cmake")):
            self.test_sum.setText("Nessun test: configura (F6) un progetto con enable_testing() e add_test()")
            return

        def work():
            try:
                out = subprocess.run(["ctest", "-N"], cwd=bd, capture_output=True, text=True, errors="replace",
                                     stdin=subprocess.DEVNULL, timeout=60).stdout
            except (OSError, subprocess.SubprocessError):
                out = ""
            core.ui(self._test_listed, [m.group(1) for m in map(core.TEST_LIST_RX.match, out.splitlines()) if m])

        threading.Thread(target=work, daemon=True).start()

    def _test_listed(self, names):
        self.test_tree.clear()
        for n in names:
            self._test_set(n, "—")
        self.test_sum.setText(f"{len(names)} test" if names else
                              "Nessun test trovato (add_test o gtest_discover_tests nel CMakeLists.txt)")

    def test_run(self, selected=False):
        """Compila tutto, poi esegue ctest (tutti i test o solo quelli selezionati)."""
        if not self.root_dir:
            QMessageBox.information(self, "CppIDE", "Apri prima una cartella di progetto.")
            return
        names = [i.text(0) for i in self.test_tree.selectedItems()] if selected else []
        if selected and not names:
            self.status.set("Seleziona uno o piu' test")
            return
        rx = "|".join("^" + re.escape(n) + "$" for n in names) if names else None
        self.save_all()
        self.run_cmds([["cmake", "--build", self.build_dir(), "-j", str(os.cpu_count() or 2)]],
                      then=lambda: self._test_exec(rx, names))

    def _test_exec(self, rx, names):
        if self.job is not None:
            return
        bd = os.path.join(self.root_dir, self.build_dir())
        cmd = ["ctest", "--output-on-failure", "-j", str(os.cpu_count() or 2)] + (["-R", rx] if rx else [])
        self.bottom.setCurrentWidget(self.test_frame)
        self.test_out, self.test_log, self._test_cur = {}, [], None
        all_names = [self.test_tree.topLevelItem(i).text(0) for i in range(self.test_tree.topLevelItemCount())]
        for n in (names or all_names):
            self._test_set(n, "in coda…", tag="run")
        self.test_sum.setText("Esecuzione dei test…")

        def work():
            try:
                p = subprocess.Popen(cmd, cwd=bd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True)
            except OSError as e:
                core.ui(self._test_line, f"impossibile avviare ctest: {e}")
                core.ui(self._test_end)
                return
            self.job = p
            for line in p.stdout:
                core.ui(self._test_line, line.rstrip("\n"))
            p.wait()
            core.ui(self._test_end)

        threading.Thread(target=work, daemon=True).start()

    def _test_line(self, line):
        self.test_log.append(line)
        m = core.TEST_RX.match(line)
        if m:
            name, res, secs = m.group(1), m.group(2).strip(), m.group(3)
            ok = res.startswith("Passed")
            self._test_set(name, ("✔ " if ok else "✘ ") + res, secs, "ok" if ok else "fail")
            self._test_cur = name
        elif re.match(r"^\d+% tests passed", line):
            self._test_cur = None
        elif self._test_cur and not re.match(r"^\s*Start\s+\d+:", line):
            self.test_out.setdefault(self._test_cur, []).append(line)
        if not self.test_tree.selectedItems():
            self._test_text(self.test_log[-1:], append=True)

    def _test_end(self):
        self.job = None
        rows = [self.test_tree.topLevelItem(i) for i in range(self.test_tree.topLevelItemCount())]
        ok, bad = 0, 0
        for r in rows:
            col = r.foreground(1).color().name() if r.foreground(1) else ""
            if col == "#73c991":
                ok += 1
            elif col == "#f14c4c":
                bad += 1
            elif (r.text(1) or "") in ("in coda…",):
                self._test_set(r.text(0), "non eseguito")
        self.test_sum.setText(f"{ok} superati" + (f", {bad} falliti" if bad else "") + f" su {len(rows)}"
                              if rows else "Nessun test eseguito")
        if bad:
            self.status.set(f"Test: {bad} falliti")
        else:
            self.status.set("Test: " + self.test_sum.text())

    def _test_text(self, lines, append=False):
        d = self.test_det
        txt = "\n".join(lines) + ("\n" if lines else "")
        if not append:
            d.setPlainText(txt)
        else:
            c = QTextCursor(d.document())
            c.movePosition(QTextCursor.End)
            c.insertText(txt)

    def _test_show(self):
        sel = [i.text(0) for i in self.test_tree.selectedItems()]
        if not sel:
            self._test_text(self.test_log)
            return
        out = []
        for n in sel:
            out.append(f"== {n} ==")
            out += self.test_out.get(n) or ["(nessun output: il test e' passato oppure non e' ancora stato eseguito)"]
        self._test_text(out)


class AsmMixin:
    """Scheda Assembly: compila il file aperto con -S in background e mostra l'assembly collegato al sorgente.
    Opzionale: se l'opzione e' spenta (default) non parte nessun processo; se e' accesa, compila solo
    quando la scheda e' quella visibile, con priorita' bassa (nice) e scartando le compilazioni superate."""

    def asm_init(self):
        self._asm_proc = None
        self._asm_tok = 0
        self._asm_key = None
        self._asm_blocks = []
        self._asm_path = None
        self._asm_shown = None
        self._asm_map = {}
        self._asm_dir = None

    def _build_asm(self):
        f = QWidget()
        v = QVBoxLayout(f)
        v.setContentsMargins(2, 2, 2, 2)
        top = QHBoxLayout()
        self.asm_var = QCheckBox("Attiva (usa CPU)")
        self.asm_var.setChecked(bool(self.cfg.get("asm_enabled", False)))
        self.asm_var.toggled.connect(lambda _c: self.asm_toggle())
        top.addWidget(self.asm_var)
        self.asm_opts = {}
        for key, label, values in (("asm_compiler", "Compilatore", ("auto", "g++", "clang++")),
                                   ("asm_opt", "Ottimizzazione", core.ASM_OPTS),
                                   ("asm_syntax", "Sintassi", ("intel", "att")),
                                   ("asm_scope", "Mostra", ("funzione", "file"))):
            top.addWidget(QLabel(label + ":"))
            box = QComboBox()
            box.addItems(values)
            box.setCurrentText(self.cfg.get(key, values[0]))
            self.asm_opts[key] = box
            box.currentTextChanged.connect(lambda _t, k=key: self.asm_option(k))
            top.addWidget(box)
        self.asm_info = QLabel("")
        top.addWidget(self.asm_info)
        top.addStretch(1)
        v.addLayout(top)
        self.asm_text = QTextEdit()
        self.asm_text.setReadOnly(True)
        self.asm_text.setFont(self.fonts["output"])
        pal = self.asm_text.palette()
        pal.setColor(QPalette.ColorRole.Base, QColor("#1e1e1e"))
        pal.setColor(QPalette.ColorRole.Text, QColor("#d4d4d4"))
        self.asm_text.setPalette(pal)
        v.addWidget(self.asm_text, 1)
        self._asm_message("Assembly spento: spunta \"Attiva\" per vedere la traduzione in tempo reale "
                          "del file aperto (compila in background, quindi usa CPU).")
        return f

    # --- accensione e opzioni
    def asm_toggle(self):
        self.cfg["asm_enabled"] = self.asm_var.isChecked()
        core.save_config(self.cfg)
        if self.asm_var.isChecked():
            self._asm_message("Compilazione in corso...")
            self.asm_refresh(force=True)
        else:
            self._asm_cancel()
            self._asm_key = None
            self._asm_blocks, self._asm_shown = [], None
            self.asm_info.setText("")
            self._asm_message("Assembly spento: spunta \"Attiva\" per vedere la traduzione in tempo reale "
                              "del file aperto (compila in background, quindi usa CPU).")

    def asm_option(self, key):
        self.cfg[key] = self.asm_opts[key].currentText()
        core.save_config(self.cfg)
        if key == "asm_scope":  # cambia solo cosa si vede, non serve ricompilare
            self._asm_shown = None
            ed = self.current_editor()
            if ed and self._asm_blocks:
                self._asm_render(ed)
        else:
            self.asm_refresh(force=True)

    def _asm_cancel(self):
        self._asm_tok += 1  # i risultati in arrivo da compilazioni vecchie vengono ignorati
        p, self._asm_proc = self._asm_proc, None
        if p:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass

    def asm_shutdown(self):
        self._asm_cancel()
        if self._asm_dir:
            shutil.rmtree(self._asm_dir, ignore_errors=True)

    def _asm_message(self, text, tag="dim"):
        col = {"err": "#f48771", "dim": "#858585"}.get(tag, "#d4d4d4")
        self.asm_text.setHtml(f'<span style="color:{col};white-space:pre-wrap">{text.replace(chr(10), "<br>")}</span>')
        self._asm_map = {}

    # --- compilazione
    def asm_refresh(self, ed=None, force=False):
        """Ricompila se serve. Non fa nulla (nemmeno un processo) se spenta o se la scheda non e' visibile."""
        if not self.cfg.get("asm_enabled"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.bottom.currentWidget() != self.asm_frame:
            return
        if not cur:
            self._asm_cancel()
            self._asm_message("Nessun file aperto.")
            return
        if not cur.path.lower().endswith(core.ASM_SRC_EXT):
            self._asm_cancel()
            self._asm_blocks, self._asm_path = [], None
            self.asm_info.setText("")
            self._asm_message("L'assembly si genera solo per i file sorgente (.cpp, .cc, .c...): "
                              "un header non si compila da solo.")
            return
        src = cur.get_text()
        opts = tuple(self.cfg.get(k) for k in ("asm_compiler", "asm_opt", "asm_syntax"))
        key = (cur.path, hash(src), opts)
        if key == self._asm_key and not force:
            self.asm_cursor(cur)
            return
        self._asm_key = key
        self._asm_cancel()
        tok = self._asm_tok
        try:
            cmd, cwd = self.asm_command(cur, src)
        except OSError as e:
            self._asm_message(f"Impossibile preparare la compilazione: {e}", "err")
            return
        self.asm_info.setText("compilo...")
        path, t0 = cur.path, time.time()

        def work():
            try:
                p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, text=True, errors="replace", start_new_session=True)
            except OSError as e:
                core.ui(self._asm_done, tok, path, 127, [], str(e), 0)
                return
            if tok != self._asm_tok:  # superata mentre partiva
                p.kill()
                return
            self._asm_proc = p
            try:
                out, err = p.communicate(timeout=40)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.communicate()
                core.ui(self._asm_done, tok, path, 124, [], "timeout: compilazione troppo lenta", 0)
                return
            blocks = []
            if p.returncode == 0 and tok == self._asm_tok:
                blocks = core.parse_asm(out)
                core.demangle_blocks(blocks)
            core.ui(self._asm_done, tok, path, p.returncode, blocks, err, time.time() - t0)

        threading.Thread(target=work, daemon=True).start()

    def asm_command(self, ed, src):
        if not self._asm_dir:
            self._asm_dir = tempfile.mkdtemp(prefix="cppide-asm-")
        ext = os.path.splitext(ed.path)[1].lower() or ".cpp"
        tmp = os.path.join(self._asm_dir, core.ASM_MAIN + ext)
        core.Path(tmp).write_text(src, encoding="utf-8")  # compila il buffer, anche non salvato
        is_c = ext == ".c"
        ent = self.cdb_entries().get(ed.path)
        cwd = ent[0] if ent and os.path.isdir(ent[0]) else (self.root_dir or os.path.dirname(ed.path))
        pref = self.cfg.get("asm_compiler", "auto")
        if pref in ("g++", "clang++"):
            comp = shutil.which({"g++": "gcc", "clang++": "clang"}[pref] if is_c else pref) or pref
        elif ent:
            comp = ent[1][0]
        else:
            k = self.compiler_key()
            comp = shutil.which(k if k != "auto" else "g++") or shutil.which("c++") or "c++"
        flags = []
        if ent:  # flag veri del progetto, senza output, dipendenze, ottimizzazione e debug
            skip = False
            for a in ent[1][1:]:
                if skip:
                    skip = False
                elif a in ("-o", "-MF", "-MT", "-MQ"):
                    skip = True
                elif a in ("-c", "-MD", "-MMD", "-MP", "-pipe") or a.startswith(("-O", "-g", "-Werror")):
                    continue
                elif a.startswith("-") or os.path.normpath(os.path.join(cwd, a)) != ed.path:
                    flags.append(a)
        else:
            flags = [] if is_c else ["-std=c++20"]
            for d in (os.path.dirname(ed.path), os.path.join(self.root_dir or "", "include")):
                if os.path.isdir(d):
                    flags += ["-I", d]
        cmd = [comp] + flags + ["-w", "-S", "-o", "-", "-g", self.cfg.get("asm_opt", "-O0"),
                                "-fno-asynchronous-unwind-tables", "-fno-stack-protector",
                                "-iquote", os.path.dirname(ed.path)]
        if core.ASM_X86:
            cmd.append("-fcf-protection=none")
            if self.cfg.get("asm_syntax", "intel") == "intel":
                cmd.append("-masm=intel")
        cmd.append(tmp)
        if shutil.which("nice"):
            cmd = ["nice", "-n", "10"] + cmd  # priorita' bassa: l'editor resta fluido
        return cmd, cwd

    def _asm_done(self, tok, path, rc, blocks, err, secs):
        if tok != self._asm_tok:
            return
        self._asm_proc = None
        ed = self.current_editor()
        if rc != 0:
            self._asm_blocks, self._asm_shown = [], None
            self.asm_info.setText("errore")
            tmp = os.path.join(self._asm_dir or "?", core.ASM_MAIN + os.path.splitext(path)[1].lower())
            msg = "\n".join(l.replace(tmp, path) for l in err.splitlines()[:40])
            self._asm_message("Compilazione non riuscita:\n" + (msg or f"codice {rc}"), "err")
            return
        self._asm_blocks, self._asm_path, self._asm_shown = blocks, path, None
        self.asm_info.setText(f"{len(blocks)} funzioni - {secs:.1f} s")
        if ed and ed.path == path:
            self._asm_render(ed)

    # --- visualizzazione
    def _asm_render(self, ed):
        blocks = self._asm_blocks
        line = ed.cursor_lc()[0]
        if not blocks:
            self._asm_message("Nessun codice generato per questo file (funzioni non usate, template non "
                              "istanziati o eliminati dall'ottimizzatore).")
            return
        if self.cfg.get("asm_scope", "funzione") == "funzione":
            b = core.pick_block(blocks, line)
            show, key = ([b] if b else []), (b["name"] if b else None)
        else:
            show, key = blocks, "*"
        if key != self._asm_shown or key is None:
            self._asm_shown = key
            self._asm_draw(show, line)
        self._asm_highlight(line)

    def _asm_draw(self, show, line):
        t = self.asm_text
        self._asm_map = {}
        if not show:
            t.setPlainText(f"Nessun codice per la riga {line}: scegli \"file\" in Mostra per vedere tutto.")
            return
        html = []
        n = 0
        for b in show:
            n += 1
            html.append(f'<span style="color:#dcdcaa">{b["name"]}</span>:')
            self._asm_map[n] = b["min"]
            for text, src, kind in b["lines"]:
                n += 1
                if kind == "lbl":
                    html.append(f'    <span style="color:#c586c0">{text}</span>')
                    continue
                parts = text.split(None, 1)
                rest = ""
                if len(parts) > 1:
                    rest = re.sub(r"\b(0x[0-9a-fA-F]+|\d+)\b", r'<span style="color:#b5cea8">\1</span>', parts[1])
                html.append(f'    <span style="color:#569cd6">{parts[0]}</span> {rest}')
                self._asm_map[n] = src
            html.append("")
        t.setHtml("<pre>" + "\n".join(html) + "</pre>")

    def _asm_highlight(self, line):
        # evidenzia le righe mappate alla riga di sorgente corrente (semplice: scroll al primo hit)
        hit = [n for n, s in self._asm_map.items() if s == line]
        if not hit:
            return
        c = QTextCursor(self.asm_text.document())
        b = self.asm_text.document().findBlockByLineNumber(hit[0] - 1)
        if b.isValid():
            c.setPosition(b.position())
            self.asm_text.setTextCursor(c)

    def asm_cursor(self, ed):
        """Il cursore dell'editor si e' mosso: aggiorna la funzione mostrata e le righe evidenziate."""
        if not self.cfg.get("asm_enabled") or ed is not self.current_editor():
            return
        if not self._asm_blocks or self._asm_path != ed.path or self.bottom.currentWidget() != self.asm_frame:
            return
        self._asm_render(ed)

    def _asm_click(self, pos):
        ed = self.current_editor()
        src = self._asm_map.get(pos + 1)
        if ed and src:
            self.goto(ed.path, src, 0, record=False)
