"""Test per il modulo docs_parser."""

import sys
import unittest

sys.path.insert(0, __import__("pathlib").Path(__file__).parent.parent.as_posix())

from cppide.docs_parser import parse_docs, split_doc, _doc_kind


class TestSplitDoc(unittest.TestCase):
    """Test della funzione split_doc."""

    def test_simple_description(self):
        text = "This is a description."
        desc, tags = split_doc(text)
        self.assertEqual(desc, "This is a description.")
        self.assertEqual(tags, [])

    def test_with_param_tag(self):
        text = """Description here.
@param x The parameter value
@return True if successful"""
        desc, tags = split_doc(text)
        self.assertIn("Description here.", desc)
        tag_names = [t[0] for t in tags]
        self.assertIn("param", tag_names)
        self.assertIn("return", tag_names)

    def test_with_backslash_tag(self):
        text = """Description.
\\brief A brief description"""
        desc, tags = split_doc(text)
        self.assertEqual(len(tags), 1)
        self.assertEqual(tags[0][0], "brief")


class TestDocKind(unittest.TestCase):
    """Test della funzione _doc_kind."""

    def test_class(self):
        self.assertEqual(_doc_kind("class MyClass"), "class")

    def test_struct(self):
        self.assertEqual(_doc_kind("struct MyStruct"), "struct")

    def test_enum(self):
        self.assertEqual(_doc_kind("enum class Color"), "enum")

    def test_union(self):
        self.assertEqual(_doc_kind("union Data"), "union")

    def test_namespace(self):
        self.assertEqual(_doc_kind("namespace std"), "namespace")

    def test_function(self):
        self.assertEqual(_doc_kind("int foo(int x)"), "funzione")

    def test_member_variable(self):
        self.assertEqual(_doc_kind("int count"), "membro")

    def test_alias(self):
        self.assertEqual(_doc_kind("using String = std::string"), "alias")

    def test_typedef(self):
        self.assertEqual(_doc_kind("typedef int myint"), "alias")

    def test_empty(self):
        self.assertEqual(_doc_kind(""), "file")


class TestParseDocs(unittest.TestCase):
    """Test della funzione parse_docs."""

    def test_block_comment(self):
        src = """/** This is a doc comment. */
void foo();"""
        result = parse_docs(src)
        self.assertGreater(len(result), 0)
        self.assertEqual(result[0]["kind"], "funzione")
        self.assertIn("This is a doc comment", result[0]["desc"])

    def test_line_comment(self):
        src = """/// This is a line doc.
void bar();"""
        result = parse_docs(src)
        self.assertGreater(len(result), 0)
        self.assertEqual(result[0]["kind"], "funzione")

    def test_slash_star_doc(self):
        # /*! ... */ seguito da dichiarazione
        src = """/*! This is an exclamation doc. */
int baz;"""
        result = parse_docs(src)
        self.assertGreater(len(result), 0)
        self.assertIn("exclamation", result[0]["desc"])

    def test_no_comment_returns_empty(self):
        src = "void foo();"
        result = parse_docs(src)
        self.assertEqual(result, [])

    def test_doc_with_tags(self):
        # Il formato corretto: il blocco commentato inizia con /** e le righe successive hanno * @tag
        src = """/**
 * @param x The input value
 * @return The result
 */
int compute(int x);"""
        result = parse_docs(src)
        self.assertGreater(len(result), 0)
        tags = {t[0]: t[1] for t in result[0]["tags"]}
        self.assertIn("param", tags)
        self.assertIn("return", tags)

    def test_line_number(self):
        # La riga del commento /** e' la riga 2 (indice 1 + 1 = 2)
        src = """// comment line 1
/** Doc on line 3. */
void foo();"""
        result = parse_docs(src)
        self.assertGreater(len(result), 0)
        # Il commento inizia alla riga 2 (indice 1 + 1)
        self.assertEqual(result[0]["line"], 2)


class TestConstants(unittest.TestCase):
    """Test delle costanti."""

    def test_doc_labels_contains_expected(self):
        # Verifica che i tag comuni siano riconosciuti da split_doc
        _, tags = split_doc("@return something")
        self.assertGreater(len(tags), 0)
        self.assertEqual(tags[0][0], "return")


if __name__ == "__main__":
    unittest.main()
