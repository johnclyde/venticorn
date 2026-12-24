"""Check the local release entry points without building or uploading assets."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ReleaseEntrypoints(unittest.TestCase):
    def test_compatibility_paths_forward_from_outside_the_checkout(self):
        cases = [
            ("crossbuild.sh", "scripts/crossbuild.sh", ["--plan", "x86_64-unknown-linux-gnu"]),
            ("publish.sh", "scripts/upload.sh", ["--help"]),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for old, new, args in cases:
                with self.subTest(command=old):
                    outputs = [
                        subprocess.check_output([ROOT / script, *args], cwd=directory, text=True)
                        for script in (old, new)
                    ]
                    self.assertTrue(outputs[0].strip())
                    self.assertEqual(*outputs)


    def test_marketplace_requires_explicit_publish_and_a_valid_archive(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for sub in ["scripts", "python", "tests", "files/release"]:
                (root / sub).mkdir(parents=True)
            entry = root / "scripts/publish.sh"
            entry.write_bytes((ROOT / "scripts/publish.sh").read_bytes())
            (root / "python/version.py").write_text("print('1.2.3')\n")
            (root / "python/publish.py").write_text(
                'def extension_asset(root, version):\n'
                '    return root / "files/release" / f"venticorn-extension-{version}.vsix", None\n'
            )
            check = root / "tests/vsix_test.py"
            check.write_text("import sys, pathlib\nassert pathlib.Path(sys.argv[1]).is_file()\n")
            archive = root / "files/release/venticorn-extension-1.2.3.vsix"
            fake = root / "mock vsce"
            fake.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > invocation\n')
            fake.chmod(0o755)
            record = root / "invocation"

            gh = root / "gh"
            gh.write_text('#!/bin/sh\n'
                          'echo "$@" >> queries\n'
                          'test -f latest || exit 1\n'
                          'cat latest\n')
            gh.chmod(0o755)

            def run(*args):
                return subprocess.run(["bash", entry, *args], cwd=root, capture_output=True,
                                      env=dict(os.environ, VSCE=str(fake), PATH=str(root) + os.pathsep + os.environ["PATH"])).returncode

            self.assertNotEqual(run("--publish"), 0)
            archive.write_bytes(b"fixture")
            self.assertEqual(run(), 0)
            self.assertEqual(run("--dry-run"), 0)
            self.assertNotEqual(run("--upload"), 0)
            self.assertFalse(record.exists())
            queries = root / "queries"
            self.assertFalse(queries.exists())
            self.assertNotEqual(run("--publish"), 0)
            (root / "latest").write_text("v1.2.30\n")
            self.assertNotEqual(run("--publish"), 0)
            self.assertFalse(record.exists())
            self.assertEqual(queries.read_text().splitlines(),
                             ["release view --repo johnclyde/venticorn --json tagName --jq .tagName"] * 2)
            (root / "latest").write_text("v1.2.3\n")
            self.assertEqual(run("--publish"), 0)
            command, option, path = record.read_text().splitlines()
            self.assertEqual((command, option), ("publish", "--packagePath"))
            self.assertTrue(archive.samefile(path))


    def test_release_version_commands_only_edit_the_fixture_on_request(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "release fixture"
            for path in ("scripts/release.sh", "python/version.py", "VERSION", "Cargo.toml",
                         "Cargo.lock", "vscode/extension/package.json", "vscode/extension/package-lock.json"):
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / path, root / path)

            def run(*args):
                return subprocess.run([root / "scripts/release.sh", *args], cwd=directory,
                                      text=True, capture_output=True)

            original = (root / "VERSION").read_text()
            self.assertEqual(run().stdout.strip(), "Release version " + original.strip())
            for args in ([""], ["--help"], ["01.2.3"], ["bump", "1.0.0"]):
                self.assertNotEqual(run(*args).returncode, 0)
            self.assertEqual((root / "VERSION").read_text(), original)
            self.assertEqual(run("1.2.9").stdout.strip(), "Release version 1.2.9")
            self.assertEqual(run("bump").stdout.strip(), "Release version 1.2.10")
            self.assertEqual((root / "VERSION").read_text(), "1.2.10\n")


    def test_release_build_and_draft_are_separate_and_stop_on_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "python").mkdir()
            (root / "python/version.py").write_text("print('1.2.3')\n")
            entry = root / "scripts/release.sh"
            shutil.copy2(ROOT / "scripts/release.sh", entry)
            for script in ("scripts/check-bundled-proofs.sh", "scripts/crossbuild.sh", "package.sh", "scripts/upload.sh"):
                path = root / script
                path.write_text('#!/bin/sh\necho "$(basename "$0") $*" >> steps\nexit "$RESULT"\n')
                path.chmod(0o755)

            def run(*args, result=0):
                return subprocess.run([entry, *args], cwd=directory, capture_output=True,
                                      env=dict(os.environ, RESULT=str(result))).returncode

            log = root / "steps"
            self.assertNotEqual(run("--prepare", "--create-draft"), 0)
            self.assertFalse(log.exists())
            self.assertEqual(run("--prepare", result=4), 4)
            self.assertEqual(run("--prepare"), 0)
            self.assertEqual(run("--create-draft", result=5), 5)
            self.assertEqual(log.read_text().splitlines(), [
                "check-bundled-proofs.sh ", "check-bundled-proofs.sh ", "crossbuild.sh ", "package.sh ",
                "upload.sh --create-draft",
            ])


if __name__ == "__main__":
    unittest.main()
