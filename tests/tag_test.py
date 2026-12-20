#!/usr/bin/env python3
"""Release-tag controls with disposable manifests and every Git call mocked."""
import importlib.util
import io
from contextlib import redirect_stdout
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
spec = importlib.util.spec_from_file_location("release_tag", ROOT / "python/tag.py")
tag = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tag)


class TagTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        for path in tag.read_release(ROOT)[1]:
            target = self.root / path.relative_to(ROOT)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
        self.head = "1" * 40
        self.url = "https://github.com/johnclyde/venticorn.git"
        self.commands = []
        self.overrides = {}
        self.run = patch.object(tag.subprocess, "run", side_effect=self.fake_git).start()
        self.addCleanup(patch.stopall)
        self.output = redirect_stdout(io.StringIO())
        self.output.__enter__()
        self.addCleanup(self.output.__exit__, None, None, None)

    def fake_git(self, command, **kwargs):
        self.assertEqual(command[0], "git")
        self.assertEqual(kwargs["cwd"], self.root)
        args = tuple(command[1:])
        self.commands.append(args)
        answers = {
            ("rev-parse", "--show-toplevel"): (0, str(self.root) + "\n"),
            ("branch", "--show-current"): (0, "main\n"),
            ("status", "--porcelain"): (0, ""),
            ("rev-parse", "--verify", "HEAD"): (0, self.head + "\n"),
            ("rev-parse", "--verify", "refs/remotes/origin/main"): (0, self.head + "\n"),
            ("remote", "get-url", "--push", "--all", "origin"): (0, self.url + "\n"),
        }
        if args in self.overrides:
            code, text = self.overrides[args]
        elif args in answers:
            code, text = answers[args]
        elif args[:3] == ("show-ref", "--verify", "--quiet"):
            code, text = 1, ""
        elif args == ("ls-remote", self.url, "refs/heads/main"):
            code, text = 0, self.head + "\trefs/heads/main\n"
        elif args[:2] == ("ls-remote", "--tags") or args[0] in ("tag", "push"):
            code, text = 0, ""
        else:
            self.fail(f"unexpected Git command: {args}")
        return subprocess.CompletedProcess(command, code, text, "mock failure" if code else "")

    def no_writes(self):
        self.assertFalse(any(c[0] in ("tag", "push", "fetch", "pull") for c in self.commands))

    def test_default_plan_never_contacts_remote_or_writes(self):
        before = {p: p.read_bytes() for p in tag.read_release(self.root)[1]}
        plan = tag.tag_release(self.root)
        self.assertEqual(plan["head"], self.head)
        self.no_writes()
        self.assertFalse(any(c[0] == "ls-remote" for c in self.commands))
        self.assertEqual(before, {p: p.read_bytes() for p in before})

    def test_publish_requires_exact_explicit_head(self):
        for head in [None, "short", "2" * 40]:
            with self.subTest(head=head), self.assertRaises(ValueError):
                tag.tag_release(self.root, publish=True, expected_head=head)
            self.no_writes()

    def test_preflight_rejects_branch_dirty_tracking_and_remote_changes(self):
        cases = {
            ("branch", "--show-current"): (0, "feature\n"),
            ("status", "--porcelain"): (0, " M VERSION\n"),
            ("rev-parse", "--verify", "refs/remotes/origin/main"): (0, "2" * 40 + "\n"),
            ("remote", "get-url", "--push", "--all", "origin"): (0, "https://github.com/other/repo.git\n"),
        }
        for command, answer in cases.items():
            with self.subTest(command=command):
                self.overrides = {command: answer}
                with self.assertRaises(ValueError):
                    tag.tag_release(self.root, publish=True, expected_head=self.head)
                self.no_writes()

    def test_missing_remote_or_tracking_ref_is_rejected(self):
        for command in [("remote", "get-url", "--push", "--all", "origin"), ("rev-parse", "--verify", "refs/remotes/origin/main")]:
            with self.subTest(command=command):
                self.overrides = {command: (2, "")}
                with self.assertRaisesRegex(ValueError, "failed"):
                    tag.tag_release(self.root, publish=True, expected_head=self.head)
                self.no_writes()

    def test_state_changed_after_remote_reads_is_rejected(self):
        original = self.fake_git
        counts = {"head": 0}

        def changed(command, **kwargs):
            if command[1:] == ["rev-parse", "--verify", "HEAD"]:
                counts["head"] += 1
                if counts["head"] == 2:
                    self.overrides[tuple(command[1:])] = (0, "2" * 40 + "\n")
            return original(command, **kwargs)

        self.run.side_effect = changed
        with self.assertRaisesRegex(ValueError, "reviewed commit"):
            tag.tag_release(self.root, publish=True, expected_head=self.head)
        self.no_writes()

    def test_multiple_push_urls_are_rejected(self):
        self.overrides[("remote", "get-url", "--push", "--all", "origin")] = (0, self.url + "\n" + self.url + "\n")
        with self.assertRaisesRegex(ValueError, "one push URL"):
            tag.tag_release(self.root)
        self.no_writes()

    def test_local_and_remote_existing_tags_are_rejected(self):
        version = tag.read_release(self.root)[0]
        ref = "refs/tags/v" + version
        for command in [("show-ref", "--verify", "--quiet", ref), ("ls-remote", "--tags", self.url, ref, ref + "^{}")]:
            with self.subTest(command=command):
                self.overrides = {command: (0, self.head + "\t" + ref + "\n")}
                with self.assertRaisesRegex(ValueError, "already exists"):
                    tag.tag_release(self.root, publish=True, expected_head=self.head)
                self.no_writes()

    def test_remote_main_must_match_reviewed_head(self):
        self.overrides[("ls-remote", self.url, "refs/heads/main")] = (0, "2" * 40 + "\trefs/heads/main\n")
        with self.assertRaisesRegex(ValueError, "remote main"):
            tag.tag_release(self.root, publish=True, expected_head=self.head)
        self.no_writes()

    def test_version_mismatch_stops_before_git(self):
        (self.root / "VERSION").write_text("99.88.77\n")
        with self.assertRaisesRegex(ValueError, "disagree"):
            tag.tag_release(self.root)
        self.assertEqual(self.commands, [])

    def test_publish_sends_only_exact_nonforce_tag_ref(self):
        plan = tag.tag_release(self.root, publish=True, expected_head=self.head)
        ref = "refs/tags/" + plan["tag"]
        writes = [c for c in self.commands if c[0] in ("tag", "push")]
        self.assertEqual(writes, [("tag", "--no-sign", plan["tag"], self.head), ("push", "--no-follow-tags", self.url, f"{ref}:{ref}")])
        self.assertFalse(any(c[0] in ("fetch", "pull") for c in self.commands))
        self.assertEqual(self.commands.count(("status", "--porcelain")), 2)

    def test_push_failure_preserves_local_tag_for_inspection(self):
        ref = "refs/tags/v" + tag.read_release(self.root)[0]
        self.overrides[("push", "--no-follow-tags", self.url, f"{ref}:{ref}")] = (1, "")
        with self.assertRaisesRegex(ValueError, "local tag .* remains for inspection"):
            tag.tag_release(self.root, publish=True, expected_head=self.head)
        self.assertFalse(any("--delete" in c or "-d" in c for c in self.commands))


if __name__ == "__main__":
    unittest.main()
