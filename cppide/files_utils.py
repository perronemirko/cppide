"""Utilita' per gestione file del progetto: fuzzy search, project files, counterpart header/sorgente,
template nuovi file, class scaffolding, CMakeLists.txt manipulation.

Funzioni:
  - fuzzy_score: punteggio di rilevanza per ricerca testuale
  - list_project_files: elenco file del progetto (con git o os.walk)
  - find_counterpart: trova il file gemello header<->sorgente
  - new_file_template: template per nuovi file .h/.cpp
  - class_files_text: scaffolding per nuova classe C++
  - cmake_add_source: aggiunge un file a un target CMake
"""

import os
import re
import subprocess


SRC_EXT = (".cpp", ".cc", ".cxx", ".c++", ".cp", ".c")
HEADER_EXT = (".h", ".hpp", ".hh", ".hxx", ".h++", ".inl", ".ipp", ".tpp")
FILE_SKIP_EXT = {".o", ".obj", ".a", ".so", ".dll", ".dylib", ".exe", ".pyc", ".class",
                 ".png", ".jpg", ".jpeg", ".gif", ".ico", ".webp", ".pdf", ".zip", ".gz", ".xz",
                 ".bz2", ".tar", ".7z", ".mp3", ".mp4", ".ttf", ".woff", ".woff2"}

# Regex per parsing CMakeLists.txt
CMAKE_TARGET_RX = re.compile(r"add_(?:executable|library)\s*\(\s*(\S+)\s+((?:(?!;|\)).)*?)\)", re.S)
CMAKE_SRC_RX = re.compile(r"\b([A-Za-z0-9_]+\.(?:cpp|cc|cxx|c\+\+|cp|c))\b")


def fuzzy_score(q, t):
    """q e t gia' in minuscolo. None se q non e' una sottosequenza di t; piu' alto = piu' pertinente."""
    if not q:
        return 0
    base = t.rfind("/") + 1
    i = t.find(q, base)
    if i >= 0:  # il nome del file contiene il testo cercato
        return 3000 - len(t) + (800 if i == base else 0)
    if q in t:
        return 2000 - len(t)
    pos, last, score = 0, -2, 0
    for ch in q:
        j = t.find(ch, pos)
        if j < 0:
            return None
        if j == last + 1:
            score += 15
        if j == 0 or t[j - 1] in "/_-. ":
            score += 10
        if j >= base:
            score += 3
        last, pos = j, j + 1
    return score - len(t) // 10


def _skip_rel(rel):
    parts = rel.split("/")
    if any(p == "build" or p.startswith("build-") or p in ("node_modules", "__pycache__", "CMakeFiles", ".git")
           for p in parts[:-1]):
        return True
    return os.path.splitext(parts[-1])[1].lower() in FILE_SKIP_EXT


def list_project_files(root, limit=60000):
    """File del progetto (percorsi assoluti). Con git rispetta .gitignore; altrimenti visita le cartelle."""
    out = []
    try:
        p = subprocess.run(["git", "ls-files", "-z", "-co", "--exclude-standard"], cwd=root,
                           capture_output=True, timeout=20, stdin=subprocess.DEVNULL)
        if p.returncode == 0 and p.stdout:
            for rel in p.stdout.decode("utf-8", "replace").split("\0"):
                if rel and not _skip_rel(rel):
                    f = os.path.join(root, rel)
                    if os.path.isfile(f):
                        out.append(f)
                        if len(out) >= limit:
                            break
            return out
    except (OSError, subprocess.SubprocessError):
        pass
    skip = ("node_modules", "__pycache__", "CMakeFiles")
    for dirpath, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d != "build"
                   and not d.startswith("build-") and d not in skip]
        for n in names:
            rel = os.path.relpath(os.path.join(dirpath, n), root).replace(os.sep, "/")
            if not _skip_rel(rel):
                out.append(os.path.join(dirpath, n))
        if len(out) >= limit:
            break
    return out


def find_counterpart(path, files):
    """Il file 'gemello' (header <-> sorgente) tra quelli del progetto, oppure None."""
    stem, ext = os.path.splitext(os.path.basename(path))
    ext = ext.lower()
    if ext in HEADER_EXT:
        want = SRC_EXT
    elif ext in SRC_EXT:
        want = HEADER_EXT
    else:
        return None
    here = os.path.dirname(path)
    best = None
    for f in files:
        s, e = os.path.splitext(os.path.basename(f))
        e = e.lower()
        if s != stem or e not in want or f == path:
            continue
        d = os.path.dirname(f)
        try:
            common = len(os.path.commonpath([d, here]))
        except ValueError:
            common = 0
        key = (d == here, common, -want.index(e))
        if best is None or key > best[0]:
            best = (key, f)
    return best[1] if best else None


def new_file_template(path):
    ext = os.path.splitext(path)[1].lower()
    stem = os.path.splitext(os.path.basename(path))[0]
    if ext in HEADER_EXT:
        return "#pragma once\n\n"
    if ext in (".cpp", ".cc", ".cxx", ".c++"):
        # Se esiste un header con lo stesso stem, includilo
        here = os.path.dirname(path)
        for hext in HEADER_EXT:
            hp = os.path.join(here, stem + hext)
            if os.path.isfile(hp):
                return f'#include "{stem}{hext}"\n\n'
    return ""


def class_files_text(cls, ns):
    """(testo dell'header, testo del sorgente) per una classe vuota, con namespace opzionale."""
    ns_block = "\n".join("namespace " + n + " {" for n in ns) + \
               ("class " + cls + " {\npublic:\n  " + cls + "();\n  ~" + cls + "();\n};\n") + \
               "".join("} // namespace " + n for n in reversed(ns))
    src_ns = "\n".join(["namespace " + n for n in ns])
    if ns:
        src_ns += "\n{\n"
    return (f"#pragma once\n\n{ns_block}\n",
            f'#include "{cls}.h"\n'
            f"{src_ns}"
            f"{cls}::{cls}() {{}}\n"
            f"{cls}::~{cls}() {{}}\n"
            + "".join("} // namespace " + n for n in reversed(ns)))


def cmake_add_source(text, rel):
    """Aggiunge 'rel' all'elenco dei sorgenti di un add_executable/add_library.
    Ritorna (nuovo_testo, target) oppure None se gia' presente o nessun target trovato."""
    best = None
    for m in CMAKE_TARGET_RX.finditer(text):
        tgt = m.group(1).strip('"\'')
        srcs = m.group(2).split()
        if rel in srcs:
            return text, tgt  # gia' presente
        if len(srcs) > (len(best[1]) if best else -1):
            best = (m, tgt, srcs)
    if not best:
        return None
    m, tgt, srcs = best
    new_srcs = " ".join(srcs + [rel])
    start, end = m.start(2), m.end(2)
    return text[:start] + new_srcs + text[end:], tgt
