"""Check the local release entry points without building or uploading assets."""
from pathlib import Path
import os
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


if __name__ == "__main__":
    unittest.main()
