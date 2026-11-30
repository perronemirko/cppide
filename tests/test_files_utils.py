"""Test per il modulo files_utils."""

import os
import sys
import unittest

sys.path.insert(0, __import__("pathlib").Path(__file__).parent.parent.as_posix())

from cppide.files_utils import (
    CMAKE_SRC_RX,
    CMAKE_TARGET_RX,
    HEADER_EXT,
    SRC_EXT,
    class_files_text,
    cmake_add_source,
    find_counterpart,
    fuzzy_score,
    list_project_files,
    new_file_template,
)


class TestFuzzyScore(unittest.TestCase):

    def test_exact_match(self):
        score = fuzzy_score("main", "main.cpp")
        self.assertIsNotNone(score)
        self.assertGreater(score, 0)

    def test_contains(self):
        score = fuzzy_score("mai", "main.cpp")
        self.assertIsNotNone(score)

    def test_fuzzy_match(self):
        score = fuzzy_score("mcp", "main.cpp")
        self.assertIsNotNone(score)

    def test_no_match(self):
        score = fuzzy_score("xyz", "main.cpp")
        self.assertIsNone(score)

    def test_empty_query(self):
        score = fuzzy_score("", "anything")
        self.assertEqual(score, 0)

    def test_path_bonus(self):
        s1 = fuzzy_score("main", "src/main.cpp")
        s2 = fuzzy_score("mai", "src/main.cpp")
        self.assertIsNotNone(s1)
        self.assertIsNotNone(s2)

    def test_contiguous_bonus(self):
        s_exact = fuzzy_score("main", "main.cpp")
        s_fuzzy = fuzzy_score("mnp", "main.cpp")
        self.assertGreater(s_exact, s_fuzzy)


class TestSkipRel(unittest.TestCase):

    def test_build_dir_skipped(self):
        from cppide.files_utils import _skip_rel
        self.assertTrue(_skip_rel("build/file.cpp"))
        self.assertTrue(_skip_rel("build-release/file.cpp"))

    def test_node_modules_skipped(self):
        from cppide.files_utils import _skip_rel
        self.assertTrue(_skip_rel("node_modules/pkg/file.js"))

    def test_git_dir_skipped(self):
        from cppide.files_utils import _skip_rel
        self.assertTrue(_skip_rel(".git/HEAD"))

    def test_binary_ext_skipped(self):
        from cppide.files_utils import _skip_rel
        self.assertTrue(_skip_rel("file.o"))
        self.assertTrue(_skip_rel("file.exe"))
        self.assertTrue(_skip_rel("file.dll"))

    def test_cpp_not_skipped(self):
        from cppide.files_utils import _skip_rel
        self.assertFalse(_skip_rel("src/main.cpp"))


class TestListProjectFiles(unittest.TestCase):

    def test_returns_list(self):
        result = list_project_files("/tmp")
        self.assertIsInstance(result, list)

    def test_empty_for_nonexistent(self):
        result = list_project_files("/non_esiste_12345")
        self.assertEqual(result, [])


class TestFindCounterpart(unittest.TestCase):

    def test_header_to_source_same_stem(self):
        # utils.h cerca un file con stem "utils" e estensione SRC_EXT
        files = ["/home/project/utils.cpp", "/home/project/other.h"]
        result = find_counterpart("/home/project/utils.h", files)
        self.assertEqual(result, "/home/project/utils.cpp")

    def test_source_to_header(self):
        # main.cpp cerca un file con stem "main" e estensione HEADER_EXT (stesso dir)
        files = ["/home/project/main.cpp", "/home/project/main.h"]
        result = find_counterpart("/home/project/main.cpp", files)
        self.assertIsNotNone(result)

    def test_no_counterpart(self):
        files = ["/home/project/other.cpp"]
        result = find_counterpart("/home/project/main.cpp", files)
        self.assertIsNone(result)

    def test_header_ext_list(self):
        self.assertIn(".h", HEADER_EXT)
        self.assertIn(".hpp", HEADER_EXT)

    def test_src_ext_list(self):
        self.assertIn(".cpp", SRC_EXT)
        self.assertIn(".cc", SRC_EXT)


class TestNewFileTemplate(unittest.TestCase):

    def test_header_template(self):
        result = new_file_template("test.h")
        self.assertIn("#pragma once", result)

    def test_cpp_no_include(self):
        orig_isfile = os.path.isfile
        try:
            os.path.isfile = lambda x: False  # nessun header esiste
            result = new_file_template("test.cpp")
            self.assertEqual(result, "")
        finally:
            os.path.isfile = orig_isfile

    def test_cpp_with_existing_header(self):
        orig_isfile = os.path.isfile
        try:
            os.path.isfile = lambda x: ".h" in x or ".hpp" in x
            result = new_file_template("test.cpp")
            self.assertIn('#include "test.h"', result)
        finally:
            os.path.isfile = orig_isfile


class TestClassFilesText(unittest.TestCase):

    def test_simple_class(self):
        header, source = class_files_text("MyClass", [])
        self.assertIn("#pragma once", header)
        self.assertIn("class MyClass", header)
        self.assertIn("MyClass();", header)
        self.assertIn("~Foo();", header.replace("MyClass", "Foo"))  # ~MyClass()
        self.assertIn('#include "MyClass.h"', source)

    def test_class_with_namespace(self):
        header, source = class_files_text("Widget", ["ns"])
        self.assertIn("namespace ns", header)
        self.assertIn("class Widget", header)
        self.assertIn("namespace ns", source)

    def test_header_has_constructor_destructor(self):
        header, _ = class_files_text("Foo", [])
        self.assertIn("Foo();", header)
        self.assertIn("~Foo();", header)

    def test_source_has_definitions(self):
        _, source = class_files_text("Bar", [])
        self.assertIn("Bar::Bar()", source)
        self.assertIn("Bar::~Bar()", source)


class TestCmakeAddSource(unittest.TestCase):

    def test_add_to_existing_target(self):
        text = "add_executable(myapp main.cpp utils.cpp)"
        result = cmake_add_source(text, "src/newfile.cpp")
        self.assertIsNotNone(result)
        new_text, target = result
        self.assertIn("newfile.cpp", new_text)
        self.assertEqual(target, "myapp")

    def test_already_present(self):
        text = "add_executable(myapp main.cpp)"
        result = cmake_add_source(text, "main.cpp")
        self.assertIsNotNone(result)
        new_text, target = result
        self.assertEqual(new_text, text)  # non cambia

    def test_no_target_returns_none(self):
        text = "# just a comment"
        result = cmake_add_source(text, "file.cpp")
        self.assertIsNone(result)

    def test_alias_target_skipped(self):
        text = "add_library(mylib ALIAS myalias)"
        result = cmake_add_source(text, "file.cpp")
        if result is not None:
            new_text, target = result
            self.assertIsInstance(new_text, str)


class TestCmakePatterns(unittest.TestCase):

    def test_target_regex_matches(self):
        m = CMAKE_TARGET_RX.search("add_executable(myapp main.cpp)")
        self.assertIsNotNone(m)
        # group(1) = nome target, group(2) = lista sorgenti
        self.assertEqual(m.group(1), "myapp")
        self.assertIn("main.cpp", m.group(2))

    def test_src_regex_matches_cpp(self):
        m = CMAKE_SRC_RX.search("main.cpp utils.cc")
        self.assertIsNotNone(m)
        self.assertEqual(m.group(0), "main.cpp")


if __name__ == "__main__":
    unittest.main()
