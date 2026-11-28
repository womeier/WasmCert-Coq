"""Profile provenance/oracle preservation; no external encoder dependency."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from binary_wast import convert, forms
from prepare_final_memory_const_binary import EXTENDED, root_projection, select_sources


class ProfileTests(unittest.TestCase):
    def test_inline_fields_are_one_existing_script_command(self):
        record = root_projection(b'(func) (memory 0) (func (export "f"))')
        self.assertEqual(record["source_forms"], 3)
        self.assertEqual(record["retained_commands"], 1)
        self.assertEqual([c["output_command"] for c in record["commands"]], [1, 1, 1])
        record = root_projection(b'(module) (assert_return (invoke "f"))')
        self.assertEqual(record["retained_commands"], 2)

    def test_nested_comments_do_not_have_line_comment_or_string_syntax(self):
        text = '(; " ;; (; nested ;) ;) (module) ;; ignored (\n(assert_return)'
        spans = [(a, b) for a, b, depth in forms(text) if depth == 0]
        self.assertEqual([text[a:b] for a, b in spans], ["(module)", "(assert_return)"])

    def test_strings_escape_delimiters(self):
        text = '(module binary "\\22(; ;; )")'
        self.assertEqual(forms(text)[-1], (0, len(text), 0))

    def test_unbalanced_is_rejected(self):
        for text in ['(', ')', '(; unterminated', '"unterminated', '"escape\\']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                forms(text)

    def test_explicit_final_file_precedence(self):
        with tempfile.TemporaryDirectory() as directory:
            suite = Path(directory)
            for family in ["multi-memory", "wasm-3.0"]:
                (suite / "proposals" / family).mkdir(parents=True)
            for name in EXTENDED | {"untouched.wast"}:
                (suite / name).write_text("(module)")
            for i in range(47):
                (suite / "proposals/multi-memory" / f"memory-{i}.wast").write_text("(module)")
            (suite / "proposals/multi-memory/data.wast").write_text("(module)")
            for name in EXTENDED:
                (suite / "proposals/wasm-3.0" / name).write_text("(module)")
            selected = select_sources(suite)
            self.assertEqual(selected["data.wast"]["family"], "wasm-3.0-initializers")
            self.assertEqual(len(selected["data.wast"]["superseded"]), 2)
            self.assertEqual(selected["untouched.wast"]["family"], "root")
            self.assertEqual(len(selected), 51)

    def test_incomplete_profile_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(ValueError):
            select_sources(Path(directory))

    def test_projection_preserves_oracles_and_maps_deferred_text(self):
        text = (
            '(module $m (func))\n'
            '(assert_return (invoke $m "r") (ref.null))\n'
            '(assert_malformed (module quote "invalid") "syntax")\n'
            '(assert_invalid (module (func)) "type mismatch")\n')
        with tempfile.TemporaryDirectory() as directory:
            source, target = Path(directory) / "source.wast", Path(directory) / "out.wast"
            source.write_text(text)

            def encoder(args, check):
                manifest = Path(args[args.index("-o") + 1])
                (manifest.parent / "module.wasm").write_bytes(b"\x00asm\x01\x00\x00\x00")
                commands = [
                    {"type": "module", "module_type": "binary", "filename": "module.wasm", "line": 1},
                    {"type": "assert_return", "line": 2},
                    {"type": "assert_malformed", "module_type": "text", "filename": "text.wat", "line": 3},
                    {"type": "assert_invalid", "module_type": "binary", "filename": "module.wasm", "line": 4},
                ]
                manifest.write_text(json.dumps({"commands": commands}))

            with patch("binary_wast.subprocess.run", side_effect=encoder):
                record = convert("fake-encoder", source, target)
            self.assertEqual(source.read_text(), text)
            self.assertEqual(record["retained_commands"], 3)
            self.assertEqual(record["deferred_text_commands"], 1)
            self.assertEqual([c["output_command"] for c in record["commands"]], [1, 2, None, 3])
            output = target.read_text()
            self.assertIn('(assert_return (invoke $m "r") (ref.null))', output)
            self.assertIn('"type mismatch"', output)
            self.assertIn("script_frontend_requirement", record["commands"][1])
            self.assertEqual(record["commands"][2]["source_line"], 3)
            self.assertIn("module quote", record["commands"][2]["source_text"])


if __name__ == "__main__":
    unittest.main()
