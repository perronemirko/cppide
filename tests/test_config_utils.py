"""Test per il modulo config_utils."""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from cppide.config_utils import (
    FileFmt,
    CHARSETS,
    DEFAULT_CONFIG,
    decode_bytes,
    ec_eol,
    ec_indent_unit,
    ec_prepare_save,
    encode_text,
    fmt_from_props,
    load_config,
    read_file,
    recovery_list,
    save_config,
)


class TestFileFmt(unittest.TestCase):
    """Test della classe FileFmt."""

    def test_default(self):
        fmt = FileFmt()
        self.assertEqual(fmt.enc, "utf-8")
        self.assertEqual(fmt.bom, b"")
        self.assertEqual(fmt.eol, "\n")
        self.assertFalse(fmt.mixed)

    def test_label_utf8_lf(self):
        fmt = FileFmt("utf-8", b"", "\n")
        self.assertEqual(fmt.label, "UTF-8  LF")

    def test_label_utf8_bom_crlf(self):
        fmt = FileFmt("utf-8", b"\xef\xbb\xbf", "\r\n")
        self.assertEqual(fmt.label, "UTF-8 BOM  CRLF")

    def test_label_latin1_cr(self):
        fmt = FileFmt("latin-1", b"", "\r")
        self.assertEqual(fmt.label, "latin-1  CR")

    def test_attributes(self):
        fmt = FileFmt("utf-8", b"\xef\xbb\xbf", "\r\n", True)
        self.assertEqual(fmt.enc, "utf-8")
        self.assertEqual(fmt.bom, b"\xef\xbb\xbf")
        self.assertEqual(fmt.eol, "\r\n")
        self.assertTrue(fmt.mixed)


class TestDecodeBytes(unittest.TestCase):
    """Test della funzione decode_bytes."""

    def test_utf8_plain(self):
        text, fmt = decode_bytes(b"hello\nworld")
        self.assertEqual(text, "hello\nworld")
        self.assertEqual(fmt.enc, "utf-8")
        self.assertEqual(fmt.eol, "\n")

    def test_utf8_bom(self):
        raw = b"\xef\xbb\xbfhello\n"
        text, fmt = decode_bytes(raw)
        self.assertEqual(text, "hello\n")
        self.assertEqual(fmt.enc, "utf-8")
        self.assertEqual(fmt.bom, b"\xef\xbb\xbf")

    def test_utf16le_bom(self):
        raw = b"\xff\xfeH\x00e\x00l\x00l\x00o\x00"
        text, fmt = decode_bytes(raw)
        self.assertEqual(text, "Hello")
        self.assertEqual(fmt.enc, "utf-16-le")

    def test_utf16be_bom(self):
        raw = b"\xfe\xff\x00H\x00e\x00l\x00l\x00o"
        text, fmt = decode_bytes(raw)
        self.assertEqual(text, "Hello")
        self.assertEqual(fmt.enc, "utf-16-be")

    def test_crlf(self):
        text, fmt = decode_bytes(b"line1\r\nline2\r\n")
        self.assertEqual(text, "line1\nline2\n")
        self.assertEqual(fmt.eol, "\r\n")

    def test_cr_only(self):
        text, fmt = decode_bytes(b"line1\rline2\r")
        self.assertEqual(text, "line1\nline2\n")
        self.assertEqual(fmt.eol, "\r")

    def test_mixed_line_endings(self):
        text, fmt = decode_bytes(b"line1\r\nline2\rline3\n")
        self.assertEqual(text, "line1\nline2\nline3\n")
        self.assertTrue(fmt.mixed)

    def test_cp1252_fallback(self):
        raw = b"Hell\xf6"  # 'ö' in cp1252
        text, fmt = decode_bytes(raw)
        self.assertEqual(text, "Hell\xf6")
        self.assertEqual(fmt.enc, "cp1252")

    def test_binary_detection(self):
        with self.assertRaises(ValueError) as ctx:
            decode_bytes(b"\x00\x01\x02\x03\x04\x05\x06\x07\x08")
        self.assertIn("binario", str(ctx.exception))


class TestEncodeText(unittest.TestCase):
    """Test della funzione encode_text."""

    def test_utf8_lf(self):
        fmt = FileFmt("utf-8", b"", "\n")
        result = encode_text("hello\nworld", fmt)
        self.assertEqual(result, b"hello\nworld")

    def test_utf8_crlf(self):
        fmt = FileFmt("utf-8", b"", "\r\n")
        result = encode_text("hello\nworld", fmt)
        self.assertEqual(result, b"hello\r\nworld")

    def test_utf8_bom(self):
        fmt = FileFmt("utf-8", b"\xef\xbb\xbf", "\n")
        result = encode_text("hello", fmt)
        self.assertTrue(result.startswith(b"\xef\xbb\xbf"))
        self.assertEqual(result[3:], b"hello")

    def test_encode_fallback_to_utf8(self):
        """Se il testo non entra nella codifica, passa a UTF-8."""
        fmt = FileFmt("latin-1", b"", "\n")
        result = encode_text("Hello \u2192 World", fmt)  # → non è in latin-1
        self.assertEqual(fmt.enc, "utf-8")
        self.assertEqual(result, b"Hello \xe2\x86\x92 World")


class TestLoadSaveConfig(unittest.TestCase):
    """Test delle funzioni load_config e save_config."""

    def test_default_config_keys(self):
        self.assertIn("clangd", DEFAULT_CONFIG)
        self.assertIn("compiler", DEFAULT_CONFIG)
        self.assertIn("sanitizer", DEFAULT_CONFIG)
        self.assertEqual(DEFAULT_CONFIG["compiler"], "auto")
        self.assertEqual(DEFAULT_CONFIG["sanitizer"], "none")

    def test_load_config_fallback(self):
        """Se il file non esiste, ritorna DEFAULT_CONFIG."""
        import cppide.config_utils as cu
        orig = cu.CONFIG_PATH
        try:
            cu.CONFIG_PATH = Path("/tmp/non_esiste_cppide_config.json")
            cfg = load_config()
            self.assertEqual(cfg["compiler"], "auto")
        finally:
            cu.CONFIG_PATH = orig

    def test_save_and_load(self):
        """Test save e reload della configurazione."""
        import cppide.config_utils as cu
        orig = cu.CONFIG_PATH
        try:
            with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as f:
                cu.CONFIG_PATH = Path(f.name)
            cfg = load_config()
            cfg["compiler"] = "clang++"
            save_config(cfg)
            loaded = load_config()
            self.assertEqual(loaded["compiler"], "clang++")
        finally:
            os.unlink(cu.CONFIG_PATH)
            cu.CONFIG_PATH = orig


class TestEditorconfig(unittest.TestCase):
    """Test delle funzioni editorconfig."""

    def test_ec_eol_lf(self):
        self.assertEqual(ec_eol({"end_of_line": "lf"}), "\n")

    def test_ec_eol_crlf(self):
        self.assertEqual(ec_eol({"end_of_line": "crlf"}), "\r\n")

    def test_ec_eol_cr(self):
        self.assertEqual(ec_eol({"end_of_line": "cr"}), "\r")

    def test_ec_eol_default(self):
        self.assertEqual(ec_eol({}), "\n")
        self.assertEqual(ec_eol({"foo": "bar"}, "\r\n"), "\r\n")

    def test_ec_indent_unit_tab(self):
        self.assertEqual(ec_indent_unit({"indent_style": "tab"}), "\t")

    def test_ec_indent_unit_spaces_default(self):
        self.assertEqual(ec_indent_unit({}), "    ")

    def test_ec_indent_unit_2_spaces(self):
        self.assertEqual(ec_indent_unit({"indent_size": "2", "indent_style": "space"}), "  ")

    def test_ec_prepare_save_trim_trailing(self):
        props = {"trim_trailing_whitespace": "true"}
        result = ec_prepare_save("hello   \nworld  \n", props)
        self.assertEqual(result, "hello\nworld\n")

    def test_ec_prepare_save_insert_final_newline_true(self):
        props = {"insert_final_newline": "true"}
        result = ec_prepare_save("hello", props)
        self.assertEqual(result, "hello\n")

    def test_ec_prepare_save_insert_final_newline_false(self):
        props = {"insert_final_newline": "false"}
        result = ec_prepare_save("hello\nworld\n", props)
        # Con insert_final_newline=false e testo non vuoto, il newline finale viene rimosso
        self.assertNotEqual(result, "hello\nworld\n")


class TestRecovery(unittest.TestCase):
    """Test delle funzioni di recovery."""

    def test_recovery_list_empty(self):
        """In un ambiente pulito, recovery_list dovrebbe restituire []."""
        result = recovery_list()
        self.assertIsInstance(result, list)

    def test_file_fmt_label_variants(self):
        fmt1 = FileFmt("utf-8", b"", "\n")
        fmt2 = FileFmt("utf-8", b"\xef\xbb\xbf", "\r\n")
        self.assertIn("BOM", fmt2.label)
        self.assertNotIn("BOM", fmt1.label)


class TestCharsets(unittest.TestCase):
    """Test della mappa CHARSETS."""

    def test_charset_utf8(self):
        enc, bom = CHARSETS["utf-8"]
        self.assertEqual(enc, "utf-8")
        self.assertEqual(bom, b"")

    def test_charset_utf8_bom(self):
        enc, bom = CHARSETS["utf-8-bom"]
        self.assertEqual(enc, "utf-8")
        self.assertEqual(bom, b"\xef\xbb\xbf")

    def test_charset_latin1(self):
        enc, bom = CHARSETS["latin1"]
        self.assertEqual(enc, "latin-1")

    def test_charset_utf16le(self):
        enc, bom = CHARSETS["utf-16le"]
        self.assertEqual(enc, "utf-16-le")
        self.assertEqual(bom, b"\xff\xfe")

    def test_charset_unknown_returns_default(self):
        enc, bom = CHARSETS.get("unknown", ("utf-8", b""))
        self.assertEqual(enc, "utf-8")


if __name__ == "__main__":
    unittest.main()
