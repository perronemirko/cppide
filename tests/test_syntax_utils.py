"""Test per il modulo syntax_utils."""

import sys
import unittest

sys.path.insert(0, __import__("pathlib").Path(__file__).parent.parent.as_posix())

from cppide.syntax_utils import make_idx, apply_text_edits, is_unused_diag


class TestMakeIdx(unittest.TestCase):
    """Test della funzione make_idx."""

    def test_simple(self):
        src = "hello\nworld\n"
        starts, idx = make_idx(src)
        self.assertEqual(starts, [0, 6, 12])
        # offset 0 -> riga 1 colonna 0
        self.assertEqual(idx(0), "1.0")
        # offset 5 (fine prima riga) -> riga 1 colonna 5
        self.assertEqual(idx(5), "1.5")
        # offset 6 (inizio seconda riga) -> riga 2 colonna 0
        self.assertEqual(idx(6), "2.0")

    def test_empty(self):
        starts, idx = make_idx("")
        self.assertEqual(starts, [0])
        self.assertEqual(idx(0), "1.0")

    def test_single_line_no_newline(self):
        starts, idx = make_idx("hello")
        self.assertEqual(starts, [0])
        self.assertEqual(idx(3), "1.3")


class TestApplyTextEdits(unittest.TestCase):
    """Test della funzione apply_text_edits."""

    def test_insert_at_start(self):
        text = "world"
        edits = [{"range": {"start": {"line": 0, "character": 0},
                            "end": {"line": 0, "character": 0}},
                   "newText": "hello "}]
        result = apply_text_edits(text, edits)
        self.assertEqual(result, "hello world")

    def test_replace(self):
        text = "hello world"
        edits = [{"range": {"start": {"line": 0, "character": 6},
                            "end": {"line": 0, "character": 11}},
                   "newText": "there"}]
        result = apply_text_edits(text, edits)
        self.assertEqual(result, "hello there")

    def test_multiple_edits(self):
        text = "aaa bbb ccc"
        edits = [
            {"range": {"start": {"line": 0, "character": 4},
                        "end": {"line": 0, "character": 7}},
             "newText": "XXX"},
            {"range": {"start": {"line": 0, "character": 0},
                        "end": {"line": 0, "character": 3}},
             "newText": "YYY"}]
        # Le edits vengono applicate in ordine inverso (dalla fine all'inizio)
        result = apply_text_edits(text, edits)
        self.assertEqual(result, "YYY XXX ccc")

    def test_multiline(self):
        text = "hello\nworld"
        edits = [{"range": {"start": {"line": 1, "character": 0},
                            "end": {"line": 1, "character": 5}},
                   "newText": "earth"}]
        result = apply_text_edits(text, edits)
        self.assertEqual(result, "hello\nearth")


class TestIsUnusedDiag(unittest.TestCase):
    """Test della funzione is_unused_diag."""

    def test_unused_variable(self):
        diag = {"code": "unused-variable", "message": "unused variable 'x'"}
        self.assertTrue(is_unused_diag(diag))

    def test_set_but_not_used(self):
        diag = {"code": 503, "message": "set but not used variable"}
        self.assertTrue(is_unused_diag(diag))

    def test_other_diagnostic(self):
        diag = {"code": "syntax-error", "message": "expected ';' before '}'"}
        self.assertFalse(is_unused_diag(diag))

    def test_empty_diagnostic(self):
        diag = {}
        self.assertFalse(is_unused_diag(diag))


if __name__ == "__main__":
    unittest.main()
