"""
Mixin panels Git, Test and Assembly for the Tk backend of CppIDE. Split from UI/tk/app.py.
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
from .core import ASM_MAIN, ASM_OPTS, ASM_SRC_EXT, ASM_X86, demangle_blocks, parse_asm, pick_block, save_config, ui


GIT_COLORS = {"M": "#e2c08d", "A": "#73c991", "U": "#73c991", "D": "#c74e39", "R": "#73c991", "!": "#f14c4c"}


GIT_RANK = {"!": 5, "D": 4, "M": 3, "A": 2, "R": 2, "U": 1}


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

    def _build_git(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        self.git_branch = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.git_branch).pack(side="left", padx=6)
        for label, cmd in (("Aggiorna", self.git_refresh), ("Stage", self.git_stage), ("Unstage", self.git_unstage)):
            ttk.Button(top, text=label, command=cmd).pack(side="left", padx=2, pady=2)
        pw = tk.PanedWindow(f, orient="horizontal", sashwidth=4)
        bot = ttk.Frame(f)
        bot.pack(side="bottom", fill="x")
        pw.pack(fill="both", expand=True)
        self.git_list = tk.Listbox(pw, font=self.fonts["problems"], activestyle="none", selectmode="extended",
                                   exportselection=False)
        self.git_list.bind("<<ListboxSelect>>", lambda e: self.git_show_diff())
        self.git_list.bind("<Double-1>", self._git_open)
        pw.add(self.git_list, width=380)
        df = ttk.Frame(pw)
        self.git_diff = tk.Text(df, wrap="none", state="disabled", font=self.fonts["output"],
                                background="#1e1e1e", foreground="#d4d4d4", borderwidth=0)
        sby = ttk.Scrollbar(df, command=self.git_diff.yview)
        self.git_diff.configure(yscrollcommand=sby.set)
        sby.pack(side="right", fill="y")
        self.git_diff.pack(fill="both", expand=True)
        for tag, col in (("add", "#73c991"), ("del", "#f48771"), ("hunk", "#4fc1ff"), ("meta", "#858585")):
            self.git_diff.tag_configure(tag, foreground=col)
        pw.add(df)
        self.git_msg = tk.StringVar()
        ent = ttk.Entry(bot, textvariable=self.git_msg)
        ent.pack(side="left", fill="x", expand=True, padx=4, pady=3)
        ent.bind("<Return>", lambda e: self.git_commit())
        ttk.Button(bot, text="Commit", command=self.git_commit).pack(side="left", padx=4)
        self.git_msg_entry = ent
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
                ui(cb, *res)

        threading.Thread(target=work, daemon=True).start()

    def git_soon(self, ms=600):
        if self._git_job:
            self.after_cancel(self._git_job)
        self._git_job = self.after(ms, self.git_refresh)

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
                if GIT_RANK[c] > GIT_RANK.get(dirs.get(d), 0):
                    dirs[d] = c
                if d == self.root_dir:
                    break
                d = os.path.dirname(d)
        self.git_codes, self.git_dirs = codes, dirs
        self.git_list.delete(0, "end")
        for x, y, _p, rel in files:
            self.git_list.insert("end", f"{x}{y}  {rel}")
        self.git_branch.set(("⎇ " + branch.split("...")[0]) if top else "Non e' un repository Git")
        self.git_decorate()
        self._git_busy = False
        if self._git_again:
            self._git_again = False
            self.git_refresh()

    def git_decorate(self):
        t = self.tree

        def walk(iid, inherit):
            for k in t.get_children(iid):
                vals = t.item(k, "values")
                if not vals:
                    continue
                p = str(vals[0])
                code = self.git_codes.get(p) or inherit
                dcode = self.git_dirs.get(p)
                mark, col = (code, code) if code else (("●", dcode) if dcode else ("", None))
                base = os.path.basename(p) or p
                t.item(k, text=base + (f"   {mark}" if mark else ""), tags=(f"g_{col}",) if col else ())
                walk(k, "U" if code == "U" else None)

        walk("", None)

    def _git_open(self, _e):
        sel = self.git_list.curselection()
        if sel:
            p = self.git_files[sel[0]][2]
            if os.path.isfile(p):
                self.open_file(p)

    def git_show_diff(self):
        sel = self.git_list.curselection()
        if len(sel) != 1:
            return
        x, y, _p, rel = self.git_files[sel[0]]
        if x == "?" and y == "?":
            args = ["diff", "--no-index", "--", "/dev/null", rel]
        else:
            args = ["diff", "HEAD", "--", rel]

        def done(rc, out, err):
            if rc not in (0, 1) and args[1] == "diff" and "HEAD" in args:  # repository senza commit
                return self.git_run(["diff", "--cached", "--", rel], done)
            d = self.git_diff
            d.configure(state="normal")
            d.delete("1.0", "end")
            for ln in (out or err or "(nessuna differenza)").splitlines():
                tag = "hunk" if ln.startswith("@@") else "meta" if ln.startswith(
                    ("diff ", "index ", "+++", "---", "new file", "deleted file")) else \
                    "add" if ln.startswith("+") else "del" if ln.startswith("-") else None
                d.insert("end", ln + "\n", tag or ())
            d.configure(state="disabled")

        self.git_run(args, done)

    def _git_selected(self):
        return [self.git_files[i][3] for i in self.git_list.curselection()]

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
        msg = self.git_msg.get().strip()
        if not self.git_root:
            self.status.set("Questa cartella non e' un repository Git")
            return
        if not msg:
            self.status.set("Scrivi il messaggio di commit")
            self.bottom.select(self.git_frame)
            self.git_msg_entry.focus_set()
            return
        self.save_all()

        def done(rc, out, err):
            text = (out + err).strip()
            if rc == 0:
                self.git_msg.set("")
                self.status.set("Commit eseguito: " + (text.splitlines()[0] if text else ""))
            else:
                messagebox.showerror("Git", text or "commit non riuscito", parent=self)
            self.git_refresh()

        if any(x not in " ?" for x, _y, _p, _r in self.git_files):
            self.git_run(["commit", "-m", msg], done)
        elif not self.git_files:
            self.status.set("Niente da committare")
        elif messagebox.askyesno("CppIDE", "Nessun file in stage. Aggiungere tutte le modifiche "
                                           "(anche i file nuovi) al commit?", parent=self):
            self.git_run(["add", "-A"], lambda *a: self.git_run(["commit", "-m", msg], done))

    def git_show_current(self):
        ed = self.current_editor()
        self.bottom.select(self.git_frame)
        if ed:
            for i, (_x, _y, p, _r) in enumerate(self.git_files):
                if p == ed.path:
                    self.git_list.selection_clear(0, "end")
                    self.git_list.selection_set(i)
                    self.git_show_diff()
                    return
        self.status.set("Il file corrente non ha modifiche")


TEST_RX = re.compile(r"^\s*\d+/\d+\s+Test\s+#\d+:\s+(.+?)\s+\.{2,}\s*\**\s*(.+?)\s+([\d.]+)\s+sec\s*$")


TEST_LIST_RX = re.compile(r"^\s*Test\s+#\d+:\s+(.+?)\s*$")


class TestMixin:
    """Pannello Test: ctest (quindi anche GoogleTest con gtest_discover_tests), esito per ogni test."""

    def test_init(self):
        self.test_out = {}   # nome -> righe di output
        self.test_log = []   # tutto l'output di ctest
        self._test_cur = None

    def _build_test(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        for label, cmd in (("▶ Esegui tutti", lambda: self.test_run()),
                           ("▶ Esegui selezionati", lambda: self.test_run(True)),
                           ("Aggiorna elenco", self.test_list)):
            ttk.Button(top, text=label, command=cmd).pack(side="left", padx=2, pady=2)
        self.test_sum = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.test_sum).pack(side="left", padx=10)
        pw = tk.PanedWindow(f, orient="horizontal", sashwidth=4)
        pw.pack(fill="both", expand=True)
        tf = ttk.Frame(pw)
        self.test_tree = ttk.Treeview(tf, columns=("res", "time"), selectmode="extended")
        for col, txt, w in (("#0", "Test", 300), ("res", "Esito", 120), ("time", "Tempo", 70)):
            self.test_tree.heading(col, text=txt)
            self.test_tree.column(col, width=w, stretch=(col == "#0"))
        tsb = ttk.Scrollbar(tf, command=self.test_tree.yview)
        self.test_tree.configure(yscrollcommand=tsb.set)
        tsb.pack(side="right", fill="y")
        self.test_tree.pack(fill="both", expand=True)
        for tag, col in (("ok", "#73c991"), ("fail", "#f14c4c"), ("run", "#e2c08d"), ("idle", "#858585")):
            self.test_tree.tag_configure(tag, foreground=col)
        self.test_tree.bind("<<TreeviewSelect>>", lambda e: self._test_show())
        pw.add(tf, width=560)
        df = ttk.Frame(pw)
        self.test_det = tk.Text(df, wrap="none", state="disabled", font=self.fonts["output"],
                                background="#1e1e1e", foreground="#d4d4d4", borderwidth=0)
        dsb = ttk.Scrollbar(df, command=self.test_det.yview)
        self.test_det.configure(yscrollcommand=dsb.set)
        dsb.pack(side="right", fill="y")
        self.test_det.pack(fill="both", expand=True)
        pw.add(df)
        return f

    def _test_set(self, name, res=None, secs=None, tag="idle"):
        t = self.test_tree
        if not t.exists(name):
            t.insert("", "end", iid=name, text=name)
        t.item(name, values=(res or "", f"{secs} s" if secs else ""), tags=(tag,))

    def test_list(self):
        """Legge l'elenco dei test con 'ctest -N' (non li esegue)."""
        if not self.root_dir:
            return
        bd = os.path.join(self.root_dir, self.build_dir())
        self.test_tree.delete(*self.test_tree.get_children())
        if not os.path.isfile(os.path.join(bd, "CTestTestfile.cmake")):
            self.test_sum.set("Nessun test: configura (F6) un progetto con enable_testing() e add_test()")
            return

        def work():
            try:
                out = subprocess.run(["ctest", "-N"], cwd=bd, capture_output=True, text=True, errors="replace",
                                     stdin=subprocess.DEVNULL, timeout=60).stdout
            except (OSError, subprocess.SubprocessError):
                out = ""
            ui(self._test_listed, [m.group(1) for m in map(TEST_LIST_RX.match, out.splitlines()) if m])

        threading.Thread(target=work, daemon=True).start()

    def _test_listed(self, names):
        self.test_tree.delete(*self.test_tree.get_children())
        for n in names:
            self._test_set(n, "—")
        self.test_sum.set(f"{len(names)} test" if names else
                          "Nessun test trovato (add_test o gtest_discover_tests nel CMakeLists.txt)")

    def test_run(self, selected=False):
        """Compila tutto, poi esegue ctest (tutti i test o solo quelli selezionati)."""
        if not self.root_dir:
            messagebox.showinfo("CppIDE", "Apri prima una cartella di progetto.", parent=self)
            return
        names = list(self.test_tree.selection()) if selected else []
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
        self.bottom.select(self.test_frame)
        self.test_out, self.test_log, self._test_cur = {}, [], None
        for n in (names or self.test_tree.get_children()):
            self._test_set(n, "in coda…", tag="run")
        self.test_sum.set("Esecuzione dei test…")
        self._test_show()
        self.job, self.job_stopped = True, False

        def work():
            try:
                p = subprocess.Popen(cmd, cwd=bd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True)
            except OSError as e:
                ui(self._test_line, f"impossibile avviare ctest: {e}")
                ui(self._test_end)
                return
            self.job = p
            for line in p.stdout:
                ui(self._test_line, line.rstrip("\n"))
            p.wait()
            ui(self._test_end)

        threading.Thread(target=work, daemon=True).start()

    def _test_line(self, line):
        self.test_log.append(line)
        m = TEST_RX.match(line)
        if m:
            name, res, secs = m.group(1), m.group(2).strip(), m.group(3)
            ok = res.startswith("Passed")
            self._test_set(name, ("✔ " if ok else "✘ ") + res, secs, "ok" if ok else "fail")
            self._test_cur = name
        elif re.match(r"^\d+% tests passed", line):
            self._test_cur = None
        elif self._test_cur and not re.match(r"^\s*Start\s+\d+:", line):
            self.test_out.setdefault(self._test_cur, []).append(line)
        if not self.test_tree.selection():
            self._test_text(self.test_log[-1:], append=True)

    def _test_end(self):
        self.job = None
        rows = self.test_tree.get_children()
        tags = [self.test_tree.item(r, "tags") for r in rows]
        ok, bad = sum("ok" in t for t in tags), sum("fail" in t for t in tags)
        for r, t in zip(rows, tags):
            if "run" in t:  # in coda ma mai eseguiti (es. interrotti)
                self._test_set(r, "non eseguito", tag="idle")
        self.test_sum.set(f"{ok} superati" + (f", {bad} falliti" if bad else "") + f" su {len(rows)}"
                          if rows else "Nessun test eseguito")
        if bad:
            self.status.set(f"Test: {bad} falliti")
        else:
            self.status.set("Test: " + self.test_sum.get())

    def _test_text(self, lines, append=False):
        d = self.test_det
        d.configure(state="normal")
        if not append:
            d.delete("1.0", "end")
        d.insert("end", "\n".join(lines) + ("\n" if lines else ""))
        d.configure(state="disabled")
        d.see("end")

    def _test_show(self):
        sel = self.test_tree.selection()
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
        self.asm_var = tk.BooleanVar(value=bool(self.cfg.get("asm_enabled", False)))
        self._asm_proc = None
        self._asm_tok = 0
        self._asm_key = None
        self._asm_blocks = []
        self._asm_path = None
        self._asm_shown = None
        self._asm_map = {}
        self._asm_dir = None

    def _build_asm(self, parent):
        f = ttk.Frame(parent)
        top = ttk.Frame(f)
        top.pack(fill="x")
        ttk.Checkbutton(top, text="Attiva (usa CPU)", variable=self.asm_var,
                        command=self.asm_toggle).pack(side="left", padx=6, pady=2)
        self.asm_opts = {}
        for key, label, values, default in (
                ("asm_compiler", "Compilatore", ("auto", "g++", "clang++"), "auto"),
                ("asm_opt", "Ottimizzazione", ASM_OPTS, "-O0"),
                ("asm_syntax", "Sintassi", ("intel", "att"), "intel"),
                ("asm_scope", "Mostra", ("funzione", "file"), "funzione")):
            ttk.Label(top, text=label + ":").pack(side="left", padx=(8, 2))
            var = tk.StringVar(value=self.cfg.get(key, default))
            self.asm_opts[key] = var
            box = ttk.Combobox(top, textvariable=var, values=values, state="readonly", width=9)
            box.pack(side="left")
            box.bind("<<ComboboxSelected>>", lambda e, k=key: self.asm_option(k))
        self.asm_info = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.asm_info).pack(side="left", padx=10)
        self.asm_text = tk.Text(f, wrap="none", state="disabled", font=self.fonts["output"],
                                background="#1e1e1e", foreground="#d4d4d4", borderwidth=0, padx=6, cursor="arrow")
        sby = ttk.Scrollbar(f, command=self.asm_text.yview)
        sbx = ttk.Scrollbar(f, orient="horizontal", command=self.asm_text.xview)
        self.asm_text.configure(yscrollcommand=sby.set, xscrollcommand=sbx.set)
        sbx.pack(side="bottom", fill="x")
        sby.pack(side="right", fill="y")
        self.asm_text.pack(fill="both", expand=True)
        for tag, col in (("fn", "#dcdcaa"), ("mn", "#569cd6"), ("num", "#b5cea8"), ("lbl", "#c586c0"),
                         ("err", "#f48771"), ("dim", "#858585")):
            self.asm_text.tag_configure(tag, foreground=col)
        self.asm_text.tag_configure("hl", background="#3b3b1f")
        self.asm_text.tag_raise("sel")
        self.asm_text.bind("<ButtonRelease-1>", self._asm_click)
        self._asm_message("Assembly spento: spunta \"Attiva\" per vedere la traduzione in tempo reale "
                          "del file aperto (compila in background, quindi usa CPU).")
        return f

    # --- accensione e opzioni
    def asm_toggle(self):
        self.cfg["asm_enabled"] = self.asm_var.get()
        save_config(self.cfg)
        if self.asm_var.get():
            self._asm_message("Compilazione in corso...")
            self.asm_refresh(force=True)
        else:
            self._asm_cancel()
            self._asm_key = None
            self._asm_blocks, self._asm_shown = [], None
            self.asm_info.set("")
            self._asm_message("Assembly spento: spunta \"Attiva\" per vedere la traduzione in tempo reale "
                              "del file aperto (compila in background, quindi usa CPU).")

    def asm_option(self, key):
        self.cfg[key] = self.asm_opts[key].get()
        save_config(self.cfg)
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
        t = self.asm_text
        t.configure(state="normal")
        t.delete("1.0", "end")
        t.insert("end", text + "\n", tag)
        t.configure(state="disabled")
        self._asm_map = {}

    # --- compilazione
    def asm_refresh(self, ed=None, force=False):
        """Ricompila se serve. Non fa nulla (nemmeno un processo) se spenta o se la scheda non e' visibile."""
        if not self.cfg.get("asm_enabled"):
            return
        cur = self.current_editor()
        if ed is not None and ed is not cur:
            return
        if self.bottom.select() != str(self.asm_frame):
            return
        if not cur:
            self._asm_cancel()
            self._asm_message("Nessun file aperto.")
            return
        if not cur.path.lower().endswith(ASM_SRC_EXT):
            self._asm_cancel()
            self._asm_blocks, self._asm_path = [], None
            self.asm_info.set("")
            self._asm_message("L'assembly si genera solo per i file sorgente (.cpp, .cc, .c...): "
                              "un header non si compila da solo.")
            return
        src = cur.text.get("1.0", "end-1c")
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
        self.asm_info.set("compilo...")
        path, t0 = cur.path, time.time()

        def work():
            try:
                p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, text=True, errors="replace", start_new_session=True)
            except OSError as e:
                ui(self._asm_done, tok, path, 127, [], str(e), 0)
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
                ui(self._asm_done, tok, path, 124, [], "timeout: compilazione troppo lenta", 0)
                return
            blocks = []
            if p.returncode == 0 and tok == self._asm_tok:
                blocks = parse_asm(out)
                demangle_blocks(blocks)
            ui(self._asm_done, tok, path, p.returncode, blocks, err, time.time() - t0)

        threading.Thread(target=work, daemon=True).start()

    def asm_command(self, ed, src):
        if not self._asm_dir:
            self._asm_dir = tempfile.mkdtemp(prefix="cppide-asm-")
        ext = os.path.splitext(ed.path)[1].lower() or ".cpp"
        tmp = os.path.join(self._asm_dir, ASM_MAIN + ext)
        Path(tmp).write_text(src, encoding="utf-8")  # compila il buffer, anche non salvato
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
        if ASM_X86:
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
            self.asm_info.set("errore")
            tmp = os.path.join(self._asm_dir or "?", ASM_MAIN + os.path.splitext(path)[1].lower())
            msg = "\n".join(l.replace(tmp, path) for l in err.splitlines()[:40])
            self._asm_message("Compilazione non riuscita:\n" + (msg or f"codice {rc}"), "err")
            return
        self._asm_blocks, self._asm_path, self._asm_shown = blocks, path, None
        self.asm_info.set(f"{len(blocks)} funzioni - {secs:.1f} s")
        if ed and ed.path == path:
            self._asm_render(ed)

    # --- visualizzazione
    def _asm_render(self, ed):
        blocks = self._asm_blocks
        line = int(ed.text.index("insert").split(".")[0])
        if not blocks:
            self._asm_message("Nessun codice generato per questo file (funzioni non usate, template non "
                              "istanziati o eliminati dall'ottimizzatore).")
            return
        if self.cfg.get("asm_scope", "funzione") == "funzione":
            b = pick_block(blocks, line)
            show, key = ([b] if b else []), (b["name"] if b else None)
        else:
            show, key = blocks, "*"
        if key != self._asm_shown or key is None:
            self._asm_shown = key
            self._asm_draw(show, line)
        self._asm_highlight(line)

    def _asm_draw(self, show, line):
        t = self.asm_text
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._asm_map = {}
        if not show:
            t.insert("end", f"Nessun codice per la riga {line}: scegli \"file\" in Mostra per vedere tutto.\n", "dim")
            t.configure(state="disabled")
            return
        n = 0
        for b in show:
            n += 1
            t.insert("end", b["name"] + ":\n", "fn")
            self._asm_map[n] = b["min"]
            for text, src, kind in b["lines"]:
                n += 1
                if kind == "lbl":
                    t.insert("end", text + "\n", "lbl")
                    continue
                parts = text.split(None, 1)
                t.insert("end", "    ")
                t.insert("end", parts[0], "mn")
                if len(parts) > 1:
                    start = t.index("end-1c")
                    t.insert("end", " " + parts[1])
                    for m in re.finditer(r"\b(?:0x[0-9a-fA-F]+|\d+)\b", " " + parts[1]):
                        t.tag_add("num", f"{start}+{m.start()}c", f"{start}+{m.end()}c")
                t.insert("end", "\n")
                self._asm_map[n] = src
            t.insert("end", "\n")
            n += 1
        t.configure(state="disabled")

    def _asm_highlight(self, line):
        t = self.asm_text
        t.tag_remove("hl", "1.0", "end")
        hit = [n for n, s in self._asm_map.items() if s == line]
        for n in hit:
            t.tag_add("hl", f"{n}.0", f"{n}.end+1c")
        if hit:
            t.see(f"{hit[0]}.0")

    def asm_cursor(self, ed):
        """Il cursore dell'editor si e' mosso: aggiorna la funzione mostrata e le righe evidenziate."""
        if not self.cfg.get("asm_enabled") or ed is not self.current_editor():
            return
        if not self._asm_blocks or self._asm_path != ed.path or self.bottom.select() != str(self.asm_frame):
            return
        self._asm_render(ed)

    def _asm_click(self, _e):
        ed = self.current_editor()
        src = self._asm_map.get(int(self.asm_text.index("current").split(".")[0]))
        if ed and src:
            self.goto(ed.path, src, 0, record=False)
