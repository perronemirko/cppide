"""Utilita' per parsing assembly del compilatore (gcc/clang).

Funzioni:
  - parse_asm: pulisce l'assembly e lo divide in funzioni con mappatura righe sorgente
  - demangle_blocks: de-mangla i nomi C++ nei blocchi di assembly
  - pick_block: trova la funzione che contiene una data riga di sorgente
"""

import re
import shutil
import subprocess


ASM_MAIN = "__cppide_asm__"
ASM_X86 = False  # True se il target e' x86/x86_64
ASM_OPTS = ("-O0", "-O1", "-O2", "-O3", "-Os")

# Pattern regex per parsing assembly
ASM_LABEL = re.compile(r"^([.\w]+):")
ASM_LOC = re.compile(r"^\s*\.loc\s+(\d+)\s+(\d+)\s+\d+")
ASM_NOISE = re.compile(r"^(?:\.L[A-Za-z0-9$_]+|\.LC[0-9]+|\.LBB[0-9]+)$")


def parse_asm(text, main=ASM_MAIN):
    """Pulisce l'assembly del compilatore (gcc o clang) e lo divide in funzioni.
    Ritorna [{name, lines: [(testo, riga_sorgente|None, 'ins'|'lbl')], min, max}] con solo le funzioni
    che hanno istruzioni collegate al nostro file (il codice di libreria istanziato viene scartato)."""
    main_idx = {int(m.group(1)) for m in re.finditer(r"^\s*\.file\s+(\d+)\s+(.*)$", text, re.M)
                if main in m.group(2)}
    raw = text.splitlines()
    refs = set()  # etichette locali davvero usate (salti, tabelle)
    for ln in raw:
        m = ASM_LABEL.match(ln)
        refs.update(re.findall(r"\.L[\w.$]+", ln[m.end():] if m else ln))
    blocks, cur, src, in_code = [], None, None, True
    for ln in raw:
        m = ASM_LOC.match(ln)
        if m:
            src = int(m.group(2)) if int(m.group(1)) in main_idx else None
            continue
        s = ln.strip()
        if not s or s[0] in "#;@" or s.startswith("//"):
            continue
        m = re.match(r"\.(text|data|bss|section)\b\s*([^\s,]*)", s)  # solo le sezioni di codice contano
        if m:
            in_code = m.group(1) == "text" or (m.group(1) == "section" and m.group(2).startswith(".text"))
            continue
        if not in_code:
            continue
        m = ASM_LABEL.match(s)
        if m:
            name = m.group(1)
            if name.startswith(".L"):
                if cur is not None and name in refs and not ASM_NOISE.match(name):
                    cur["lines"].append((name + ":", None, "lbl"))
            else:
                cur = {"name": name, "lines": []}
                blocks.append(cur)
                src = None
            s = s[m.end():].strip()
            if not s or s[0] == "#":
                continue
        if s.startswith("."):  # direttive
            continue
        if cur is not None:
            cur["lines"].append((re.sub(r"\s+#.*$", "", s), src, "ins"))
    out = []
    for b in blocks:
        mapped = [s for _t, s, k in b["lines"] if k == "ins" and s]
        if mapped:
            b["min"], b["max"] = min(mapped), max(mapped)
            out.append(b)
    return out


def demangle_blocks(blocks):
    """De-mangla i nomi C++ nei blocchi di assembly usando c++filt."""
    toks = set()
    for b in blocks:
        toks.update(re.findall(r"_Z[\w$]+", b["name"]))
        for t, _s, _k in b["lines"]:
            toks.update(re.findall(r"_Z[\w$]+", t))
    if not toks or not shutil.which("c++filt"):
        return
    names = sorted(toks)
    try:
        out = subprocess.run(["c++filt"], input="\n".join(names), capture_output=True, text=True,
                             timeout=10).stdout.splitlines()
    except (OSError, subprocess.SubprocessError):
        return
    if len(out) != len(names):
        return
    mp = dict(zip(names, out))

    def sub(s):
        return re.sub(r"_Z[\w$]+", lambda m: mp.get(m.group(0), m.group(0)), s)

    for b in blocks:
        b["name"] = sub(b["name"])
        b["lines"] = [(sub(t), s, k) for t, s, k in b["lines"]]


def pick_block(blocks, line):
    """La funzione che contiene la riga di sorgente (la piu' stretta); se nessuna, la piu' vicina sopra."""
    inside = [b for b in blocks if b["min"] <= line <= b["max"]]
    if inside:
        return min(inside, key=lambda b: b["max"] - b["min"])
    above = [b for b in blocks if b["min"] <= line]
    return max(above, key=lambda b: b["min"]) if above else None
