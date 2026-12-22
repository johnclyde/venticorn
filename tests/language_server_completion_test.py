"""Check completion candidates through the built server's actual stdio protocol."""

import os
from pathlib import Path
import tempfile
import unittest

from lsp_session import LspSession

ROOT = Path(__file__).resolve().parents[1]
BINARY = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "debug" / (
    "venticornserver.exe" if os.name == "nt" else "venticornserver"
)


class CompletionTest(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix="venticorn-completion-")
        self.addCleanup(self.directory.cleanup)
        self.library = Path(self.directory.name).resolve()
        (self.library / "nat.ac").write_text("inductive Nat {\n zero\n suc(Nat)\n}\nlet saved: Nat = axiom\n")
        self.uri = (self.library / "main.ac").as_uri()
        self.session = LspSession(BINARY, dict(os.environ, VENTICORN_LIBRARY=str(self.library)))
        self.addCleanup(self.session.close)
        response = self.session.request("initialize", {"processId": None, "rootUri": None, "capabilities": {}})
        self.assertTrue(response["result"]["capabilities"]["hoverProvider"])
        self.assertEqual(response["result"]["capabilities"]["completionProvider"]["triggerCharacters"], ["."])
        self.session.notify("initialized", {})

    def open(self, text="from nat import Nat\n", version=1):
        self.session.notify("textDocument/didOpen", {"textDocument": {
            "uri": self.uri, "languageId": "acorn", "version": version, "text": text,
        }})

    def hover(self, line, character, uri=None):
        response = self.session.request("textDocument/hover", {
            "textDocument": {"uri": uri or self.uri},
            "position": {"line": line, "character": character},
        })
        self.assertNotIn("error", response)
        return response["result"]

    def test_hover_distinguishes_types_and_scoped_parameters(self):
        self.open("from nat import Nat\ndefine identity(n: Nat) -> Nat { n }\n")
        for column in (19, 27):
            self.assertEqual(self.hover(1, column)["contents"], [
                {"language": "acorn", "value": "type Nat"},
                {"language": "acorn", "value": "inductive Nat {\n    zero\n    suc(Nat)\n}"},
                f"[Go to Nat]({(self.library / 'nat.ac').as_uri()}#1,11)",
            ])
        self.assertEqual(self.hover(1, 33)["contents"]["value"], "n: Nat")

    def test_hover_keeps_docs_separate_from_code_and_uses_source_names(self):
        self.open("/// Logical identity\n/// Takes one proposition\ndefine identity(p: Bool) -> Bool { p }\nlet answer = identity(true)\n")
        self.assertEqual(self.hover(2, 35)["contents"], {"language": "acorn", "value": "p: Bool"})
        self.assertEqual(self.hover(3, 14), {
            "contents": [
                {"language": "acorn", "value": "identity: Bool -> Bool"},
                {"language": "plaintext", "value": "Logical identity\nTakes one proposition"},
                {"language": "acorn", "value": "define identity(p: Bool) -> Bool {\n    p\n}"},
                f"[Go to identity]({self.uri}#3,8)",
            ],
            "range": {"start": {"line": 3, "character": 13},
                      "end": {"line": 3, "character": 21}},
        })
        self.assertIsNone(self.hover(0, 5))

    def test_hover_is_limited_to_saved_document_positions(self):
        self.open("from nat import Nat, saved\nlet alias: Nat = saved\n")
        self.assertEqual(self.hover(1, 19), {
            "contents": [
                {"language": "acorn", "value": "saved: Nat"},
                {"language": "acorn", "value": "let saved: Nat = axiom"},
                f"[Go to saved]({(self.library / 'nat.ac').as_uri()}#5,5)",
            ],
            "range": {"start": {"line": 1, "character": 17},
                      "end": {"line": 1, "character": 22}},
        })
        self.assertIsNone(self.hover(1, 16))
        self.assertIsNone(self.hover(1, 22))
        self.assertIsNone(self.hover(1, 17, "untitled:unknown"))
        self.change(2, (1, 17), (1, 22), "other")
        self.assertIsNone(self.hover(1, 19))

    def complete(self, line, character, uri=None):
        response = self.session.request("textDocument/completion", {
            "textDocument": {"uri": uri or self.uri}, "position": {"line": line, "character": character},
        })
        self.assertNotIn("error", response)
        result = response["result"]
        if result is None:
            return []
        return [item["label"] for item in (result["items"] if isinstance(result, dict) else result)]

    def change(self, version, start, end, text):
        self.session.notify("textDocument/didChange", {
            "textDocument": {"uri": self.uri, "version": version},
            "contentChanges": [{"range": {
                "start": {"line": start[0], "character": start[1]},
                "end": {"line": end[0], "character": end[1]},
            }, "text": text}],
        })

    def test_import_completion_uses_the_prefix_at_the_cursor(self):
        self.open()
        self.assertEqual(self.complete(0, len("from nat import N")), ["Nat"])
        self.assertEqual(self.complete(0, len("from nat import Nat")), ["Nat"])

    def test_unsaved_local_prefixes_use_the_saved_proof_scope(self):
        source = "from nat import Nat, saved\nlet bar: Nat = saved\ntheorem goal<T>(bop: T) {\n bop = bop\n} by {\n \n}\n"
        self.open(source)
        self.change(2, (5, 1), (5, 1), "bo")
        self.assertEqual(self.complete(5, 3), ["bop"])
        self.change(3, (5, 1), (5, 3), "ba")
        self.assertEqual(self.complete(5, 3), ["bar"])
        self.change(4, (5, 1), (5, 3), "T")
        self.assertEqual(self.complete(5, 2), ["T"])

    def test_full_replacement_without_a_scope_anchor_is_conservative(self):
        self.open("from nat import Nat\nlet old: Nat = axiom\n")
        self.session.notify("textDocument/didChange", {
            "textDocument": {"uri": self.uri, "version": 2}, "contentChanges": [{"text": "ol"}],
        })
        self.assertEqual(self.complete(0, 2), [])
        self.session.notify("textDocument/didChange", {
            "textDocument": {"uri": self.uri, "version": 3}, "contentChanges": [{"text": "from nat import N"}],
        })
        self.assertEqual(self.complete(0, len("from nat import N")), ["Nat"])

    def test_unsaved_prefix_after_a_block_uses_the_parent_scope(self):
        self.open("theorem goal(hidden: Bool) {\n hidden or not hidden\n} by {\n true\n}\n\nlet later: Bool = axiom\nlet alias: Bool = later\n")
        self.change(2, (5, 0), (5, 0), "hid")
        self.assertEqual(self.complete(5, 3), [])
        self.change(3, (5, 0), (5, 3), "lat")
        self.assertEqual(self.complete(5, 3), [])
        self.change(4, (5, 0), (5, 3), "ali")
        self.assertEqual(self.complete(5, 3), [])

    def test_unsaved_member_and_module_prefixes_use_canonical_bindings(self):
        self.open("from nat import Nat, saved\nlet alias: Nat = saved\n\n")
        self.change(2, (2, 0), (2, 0), "alias.s")
        self.assertEqual(self.complete(2, 7), ["suc"])
        self.change(3, (2, 0), (2, 7), "(nat.N")
        self.assertEqual(self.complete(2, 6), ["Nat"])
        self.change(4, (2, 0), (2, 6), "// nat.N")
        self.assertEqual(self.complete(2, 8), [])

    def test_utf16_cursor_after_non_bmp_identifier_reads_the_exact_prefix(self):
        self.open("let a𐐨value: Bool = axiom\nlet saved: Bool = axiom\n\n")
        prefix = "a𐐨value and sav"
        self.change(2, (2, 0), (2, 0), prefix + "ed")
        column = len(prefix.encode("utf-16-le")) // 2
        self.assertEqual(self.complete(2, column), ["saved"], self.session.notifications + self.session.errors)
        self.assertEqual(self.complete(2, 2), [])

    def test_external_files_and_malformed_import_prefixes_stay_bounded(self):
        self.uri = self.library.parent.joinpath(self.library.name + "-external.ac").as_uri()
        self.open("from nat import Nat\n\n")
        previous = ""
        version = 2
        for prefix in ["Nat.s", "from ../nat import N", "from nat import Nat.s", "from nat import (N", "Nat..s", "from nat import Nat,sav"]:
            self.change(version, (1, 0), (1, len(previous)), prefix)
            expected = ["suc"] if prefix == "Nat.s" else (["saved"] if prefix.endswith(",sav") else [])
            self.assertEqual(self.complete(1, len(prefix)), expected)
            previous = prefix
            version += 1

    def test_after_dot_uses_the_unsaved_utf16_prefix(self):
        self.open("from nat import Nat, saved\nlet alias: Nat = saved\n\n")
        previous = ""
        for version, (prefix, expected) in enumerate([
            ("😀 nat.", ["Nat", "saved"]),
            ("😀 Nat.", ["induction", "suc", "zero"]),
            ("😀 alias.", ["suc"]),
            ("😀 missing.", []),
            ("😀 Nat..", []),
        ], 2):
            self.change(version, (2, 0), (2, len(previous.encode("utf-16-le")) // 2), prefix)
            column = len(prefix.encode("utf-16-le")) // 2
            self.assertEqual(sorted(self.complete(2, column)), expected, prefix)
            self.assertEqual(self.complete(2, 1), [])  # Inside the surrogate pair.
            previous = prefix

    def test_untitled_import_completion_never_invents_local_scope(self):
        self.open()  # Load the imported module through an evaluated file.
        self.uri = "untitled:Draft"
        self.open("from nat import N")
        self.assertEqual(self.complete(0, len("from nat import N")), ["Nat"])
        self.session.notify("textDocument/didChange", {
            "textDocument": {"uri": self.uri, "version": 2},
            "contentChanges": [{"text": "from nat import sav"}],
        })
        self.assertEqual(self.complete(0, len("from nat import sav")), ["saved"])
        self.session.notify("textDocument/didChange", {
            "textDocument": {"uri": self.uri, "version": 3},
            "contentChanges": [{"text": "Nat."}],
        })
        self.assertEqual(self.complete(0, 4), [])
        self.session.notify("textDocument/didClose", {"textDocument": {"uri": self.uri}})
        self.assertEqual(self.complete(0, 4), [])

    def test_unknown_documents_and_invalid_positions_have_no_candidates(self):
        self.open("from nat import Nat\n// a😀b\n")
        self.assertEqual(self.complete(1, 5), [])  # Inside the surrogate pair.
        self.assertEqual(self.complete(1, 100), [])
        self.assertEqual(self.complete(999, 0), [])
        self.assertEqual(self.complete(0, 1, "untitled:missing"), [])
        self.assertEqual(self.complete(0, 1, (self.library / "unopened.ac").as_uri()), [])


if __name__ == "__main__":
    unittest.main()
