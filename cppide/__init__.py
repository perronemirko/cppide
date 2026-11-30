"""CppIDE - mini IDE per C++ in Python + Tkinter (solo libreria standard).

Pacchetto modulare con funzioni pure testabili indipendentemente.
"""

from .config_utils import FileFmt, decode_bytes, encode_text, read_file, write_atomic
from .syntax_utils import make_idx, apply_text_edits, is_unused_diag
from .docs_parser import parse_docs, split_doc, _doc_kind
from .asm_utils import parse_asm, demangle_blocks, pick_block
from .files_utils import (
    fuzzy_score, list_project_files, find_counterpart,
    new_file_template, class_files_text, cmake_add_source,
)
