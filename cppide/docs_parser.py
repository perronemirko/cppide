"""Parsing documentazione Javadoc/Doxygen da commenti C++.

Funzioni:
  - parse_docs: estrae commenti /** */, /*! */, ///, //! con la dichiarazione che li segue
  - split_doc: separa descrizione e tag (@param, @return, ...)
  - _doc_kind: determina il tipo di dichiarazione (funzione, classe, enum, ...)
"""

import re


def _strip_doc_block(block):
    block = re.sub(r"^\s*/\*[*!]+", "", block.strip())
    block = re.sub(r"\*+/\s*$", "", block)
    return "\n".join(re.sub(r"^\s*\*\s?", "", ln).rstrip() for ln in block.splitlines()).strip("\n")


def split_doc(text):
    """Separa descrizione e tag (@param, @return, ...). Ritorna (descrizione, [[tag, testo], ...])."""
    desc, tags, cur = [], [], None
    for ln in text.splitlines():
        m = re.match(r"^\s*[@\\](\w+)(?:\[[^\]]*\])?\s*(.*)$", ln)
        if m:
            cur = [m.group(1).lower(), m.group(2).strip()]
            tags.append(cur)
        elif cur is not None and ln.strip():
            cur[1] = (cur[1] + " " + ln.strip()).strip()
        else:
            cur = None
            desc.append(ln)
    for t in tags:  # "@file nome.h descrizione": il nome si scarta, il resto e' descrizione
        if t[0] in ("file", "class", "struct", "fn", "defgroup"):
            rest = t[1].partition(" ")[2].strip()
            if rest:
                desc.append(rest)
    return "\n".join(desc).strip(), tags


def _doc_kind(decl):
    """Determina il tipo di dichiarazione C++ dal testo della dichiarazione."""
    if not decl:
        return "file"
    m = re.search(r"\b(class|struct|enum|union|namespace|concept)\b", decl.split("(")[0])
    if m:
        return m.group(1)
    if re.match(r"(using|typedef)\b", decl):
        return "alias"
    return "funzione" if "(" in decl else "membro"


def parse_docs(src):
    """Estrae i commenti /** */, /*! */, /// e //! con la dichiarazione che li segue.
    Ritorna [{line, goline, decl, kind, desc, tags}]. Non e' un parser C++ completo."""
    lines = src.splitlines()
    n, i, out = len(lines), 0, []

    def is_line_doc(t):
        return (t.startswith("///") and not t.startswith("////")) or t.startswith("//!")

    while i < n:
        s = lines[i].strip()
        if s.startswith("/**") or s.startswith("/*!"):
            j, first = i, s[3:]
            while "*/" not in (first if j == i else lines[j]) and j < n - 1:
                j += 1
            doc, start, i = _strip_doc_block("\n".join(lines[i:j + 1])), i, j + 1
        elif is_line_doc(s):
            j, buf = i, []
            while j < n and is_line_doc(lines[j].strip()):
                t = lines[j].strip()[3:]
                buf.append(t[1:] if t.startswith(" ") else t)
                j += 1
            doc, start, i = "\n".join(buf).strip("\n"), i, j
        else:
            i += 1
            continue
        if not doc.strip():
            continue
        k = i + 1 if (i < n and not lines[i].strip()) else i  # al massimo una riga vuota
        decl_lines, m = [], k
        while m < n and len(decl_lines) < 8:
            t = lines[m].strip()
            if not t or t.startswith("//") or t.startswith("/*"):
                break
            decl_lines.append(t)
            if re.search(r"[{;]", t):
                break
            m += 1
        decl = re.split(r"[{;]", " ".join(decl_lines))[0].strip() if decl_lines else ""
        if decl.startswith("#"):
            decl = ""
        desc, tags = split_doc(doc)
        out.append({"line": start + 1, "goline": (k + 1) if decl else start + 1, "decl": decl,
                    "kind": _doc_kind(decl), "desc": desc, "tags": tags})
    return out
