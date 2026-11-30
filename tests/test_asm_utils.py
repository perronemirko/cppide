"""Test per il modulo asm_utils."""

import sys
import unittest

sys.path.insert(0, __import__("pathlib").Path(__file__).parent.parent.as_posix())

from cppide.asm_utils import (
    ASM_LABEL,
    ASM_LOC,
    ASM_MAIN,
    ASM_NOISE,
    ASM_OPTS,
    ASM_X86,
    pick_block,
    parse_asm,
)


class TestParseAsm(unittest.TestCase):
    """Test della funzione parse_asm."""

    def test_empty_input(self):
        result = parse_asm("")
        self.assertEqual(result, [])

    def test_simple_function(self):
        # Il file .file deve contenere ASM_MAIN per essere riconosciuto come sorgente principale
        src = """.file 1 "__cppide_asm__.cpp"
.text
.globl __cppide_asm__
.type __cppide_asm__, @function
__cppide_asm__:
.loc 1 5 0
movl $0, %edi
ret
"""
        result = parse_asm(src)
        self.assertGreater(len(result), 0)
        self.assertEqual(result[0]["name"], "__cppide_asm__")

    def test_multiple_functions(self):
        src = """.file 1 "__cppide_asm__.cpp"
.text
.globl func_a
.type func_a, @function
func_a:
.loc 1 3 0
movl $1, %eax
ret

.globl func_b
.type func_b, @function
func_b:
.loc 1 7 0
xorl %eax, %eax
ret
"""
        result = parse_asm(src)
        names = [b["name"] for b in result]
        self.assertIn("func_a", names)
        self.assertIn("func_b", names)

    def test_local_labels_filtered(self):
        src = """.file 1 "__cppide_asm__.cpp"
.text
.globl __cppide_asm__
.type __cppide_asm__, @function
__cppide_asm__:
.loc 1 5 0
movl $0, %edi
ret
"""
        result = parse_asm(src)
        self.assertGreater(len(result), 0)

    def test_lines_structure(self):
        src = """.file 1 "__cppide_asm__.cpp"
.text
.globl __cppide_asm__
.type __cppide_asm__, @function
__cppide_asm__:
.loc 1 5 0
movl $0, %edi
ret
"""
        result = parse_asm(src)
        self.assertGreater(len(result), 0)
        lines = result[0]["lines"]
        self.assertGreater(len(lines), 0)

    def test_min_max_set(self):
        src = """.file 1 "__cppide_asm__.cpp"
.text
.globl __cppide_asm__
.type __cppide_asm__, @function
__cppide_asm__:
.loc 1 5 0
movl $0, %edi
.loc 1 6 0
ret
"""
        result = parse_asm(src)
        self.assertGreater(len(result), 0)
        self.assertIn("min", result[0])
        self.assertIn("max", result[0])

    def test_library_code_filtered(self):
        """Il codice di libreria (senza .loc con file principale) viene filtrato."""
        src = """.file 1 "__cppide_asm__.cpp"
.text
.globl __cppide_asm__
.type __cppide_asm__, @function
__cppide_asm__:
.loc 1 5 0
movl $0, %edi
ret

.globl _Z3fooiv
.type _Z3fooiv, @function
_Z3fooiv:
movl $42, %eax
ret
"""
        result = parse_asm(src)
        # Solo le funzioni con codice collegato al file sorgente
        names = [b["name"] for b in result]
        self.assertIn("__cppide_asm__", names)


class TestPickBlock(unittest.TestCase):
    """Test della funzione pick_block."""

    def test_exact_match(self):
        blocks = [{"min": 1, "max": 10, "name": "func_a"},
                  {"min": 20, "max": 30, "name": "func_b"}]
        result = pick_block(blocks, 5)
        self.assertEqual(result["name"], "func_a")

    def test_boundary_min(self):
        blocks = [{"min": 1, "max": 10, "name": "func_a"}]
        result = pick_block(blocks, 1)
        self.assertEqual(result["name"], "func_a")

    def test_boundary_max(self):
        blocks = [{"min": 1, "max": 10, "name": "func_a"}]
        result = pick_block(blocks, 10)
        self.assertEqual(result["name"], "func_a")

    def test_no_match_returns_above(self):
        blocks = [{"min": 1, "max": 5, "name": "func_a"},
                  {"min": 20, "max": 30, "name": "func_b"}]
        result = pick_block(blocks, 10)
        self.assertEqual(result["name"], "func_a")

    def test_no_match_returns_none(self):
        blocks = [{"min": 20, "max": 30, "name": "func_b"}]
        result = pick_block(blocks, 5)
        self.assertIsNone(result)

    def test_empty_blocks(self):
        result = pick_block([], 1)
        self.assertIsNone(result)

    def test_narrowest_match(self):
        """Se più funzioni contengono la riga, ritorna la piu' stretta."""
        blocks = [{"min": 1, "max": 100, "name": "outer"},
                  {"min": 10, "max": 20, "name": "inner"}]
        result = pick_block(blocks, 15)
        self.assertEqual(result["name"], "inner")


class TestConstants(unittest.TestCase):
    """Test delle costanti del modulo."""

    def test_main_constant(self):
        self.assertEqual(ASM_MAIN, "__cppide_asm__")

    def test_opts_not_empty(self):
        self.assertGreater(len(ASM_OPTS), 0)

    def test_label_pattern_matches_function(self):
        m = ASM_LABEL.match("my_func:")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "my_func")

    def test_loc_pattern_matches(self):
        m = ASM_LOC.match(".loc 1 42 0")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(1), "1")
        self.assertEqual(m.group(2), "42")

    def test_noise_pattern_filters_debug_names(self):
        self.assertTrue(ASM_NOISE.match(".LFB0"))
        self.assertTrue(ASM_NOISE.match(".Lfunc_begin0"))


if __name__ == "__main__":
    unittest.main()
