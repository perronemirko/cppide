"""Syntax highlighting C++ e utilita' per testo.

Funzioni:
  - make_idx: crea indice offset -> posizione Tk
  - apply_text_edits: applica TextEdit LSP a una stringa
  - is_unused_diag: controlla se un diagnostic e' relativo a variabile non usata
"""

import bisect
import re


def make_idx(src):
    """(inizi_riga, idx) dove idx(offset) = indice Tk 'riga.colonna'."""
    starts = [0] + [m.end() for m in re.finditer("\n", src)]

    def idx(off):
        ln = bisect.bisect_right(starts, off) - 1
        return f"{ln + 1}.{off - starts[ln]}"

    return starts, idx


def apply_text_edits(text, edits):
    """Applica TextEdit LSP a una stringa (per i file non aperti in un editor)."""
    starts = [0] + [m.end() for m in re.finditer("\n", text)]

    def off(p):
        ln = min(p["line"], len(starts) - 1)
        return min(starts[ln] + p["character"], len(text))

    spans = sorted(((off(e["range"]["start"]), off(e["range"]["end"]), e.get("newText", "")) for e in edits),
                   key=lambda s: s[0], reverse=True)
    for a, b, new in spans:
        text = text[:a] + new + text[b:]
    return text


# Warning che fanno comparire a clangd le variabili non usate (aggiunti ai flag solo se l'opzione e' attiva)
UNUSED_RX = re.compile(r"unused[- ](but[- ]set[- ])?variable|set but not used", re.I)


def is_unused_diag(d):
    """Verifica se un diagnostic LSP riguarda una variabile non usata."""
    return bool(UNUSED_RX.search(str(d.get("code", "")) + " " + d.get("message", "")))
