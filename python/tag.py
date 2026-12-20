#!/usr/bin/env python3
"""Plan a release tag, or explicitly create and publish it from reviewed main."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from version import read_release

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "johnclyde/venticorn"
REMOTE_PATTERN = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")
HEAD_PATTERN = re.compile(r"[0-9a-f]{40}\Z")


def git(root, *args, allowed=(0,)):
    result = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)
    if result.returncode not in allowed:
        raise ValueError(f"git {args[0]} failed: {result.stderr.strip()}")
    return result


def intended_remote(url):
    return url in {
        f"https://github.com/{REPOSITORY}",
        f"https://github.com/{REPOSITORY}.git",
        f"git@github.com:{REPOSITORY}.git",
        f"ssh://git@github.com/{REPOSITORY}.git",
    }


def tag_plan(root, remote="origin", expected_head=None):
    """Inspect local state only. This neither contacts a remote nor changes Git."""
    version, _, _ = read_release(root)
    if not REMOTE_PATTERN.fullmatch(remote):
        raise ValueError("remote must be a configured Git remote name")
    if expected_head is not None and not HEAD_PATTERN.fullmatch(expected_head):
        raise ValueError("expected head must be a full lowercase commit SHA")
    if Path(git(root, "rev-parse", "--show-toplevel").stdout.strip()).resolve() != root.resolve():
        raise ValueError("run the tool from its own repository checkout")
    if git(root, "branch", "--show-current").stdout.strip() != "main":
        raise ValueError("release tags require the main branch")
    if git(root, "status", "--porcelain").stdout.strip():
        raise ValueError("release tags require a clean checkout")
    head = git(root, "rev-parse", "--verify", "HEAD").stdout.strip()
    if not HEAD_PATTERN.fullmatch(head) or expected_head is not None and head != expected_head:
        raise ValueError("checkout head differs from the reviewed commit")
    tracking = git(root, "rev-parse", "--verify", f"refs/remotes/{remote}/main").stdout.strip()
    if tracking != head:
        raise ValueError("local remote-main tracking ref differs from the reviewed commit")
    urls = git(root, "remote", "get-url", "--push", "--all", remote).stdout.splitlines()
    if len(urls) != 1 or not intended_remote(urls[0]):
        raise ValueError(f"remote must have one push URL for {REPOSITORY}")
    tag = f"v{version}"
    if git(root, "show-ref", "--verify", "--quiet", f"refs/tags/{tag}", allowed=(0, 1)).returncode == 0:
        raise ValueError(f"tag {tag} already exists locally")
    return dict(version=version, tag=tag, head=head, remote=remote, push_url=urls[0], repository=REPOSITORY)


def tag_release(root, remote="origin", publish=False, expected_head=None):
    if publish and expected_head is None:
        raise ValueError("--publish requires --expected-head with the reviewed commit")
    plan = tag_plan(root, remote, expected_head)
    print(json.dumps(plan, indent=2))
    if not publish:
        print("Plan only. After review, use --publish --expected-head with this exact commit.")
        return plan
    # The push URL is checked directly: fetch and push URLs may differ.
    main_ref = git(root, "ls-remote", plan["push_url"], "refs/heads/main").stdout.splitlines()
    if main_ref != [f'{plan["head"]}\trefs/heads/main']:
        raise ValueError("remote main differs from the reviewed commit")
    tag_ref = f'refs/tags/{plan["tag"]}'
    if git(root, "ls-remote", "--tags", plan["push_url"], tag_ref, tag_ref + "^{}").stdout.strip():
        raise ValueError(f'tag {plan["tag"]} already exists on the remote')
    # Check local state again after the remote reads. Never substitute a new HEAD.
    if tag_plan(root, remote, expected_head) != plan:
        raise ValueError("local release state changed during preflight")
    git(root, "tag", "--no-sign", plan["tag"], plan["head"])
    try:
        git(root, "push", "--no-follow-tags", plan["push_url"], f"{tag_ref}:{tag_ref}")
    except ValueError as error:
        raise ValueError(f'{error}; local tag {plan["tag"]} remains for inspection') from error
    print(f'Published {plan["tag"]} at {plan["head"]}.')
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", default="origin", help="configured remote for johnclyde/venticorn")
    parser.add_argument("--expected-head", help="full reviewed main commit SHA")
    parser.add_argument("--publish", action="store_true", help="create the local tag and push only that tag")
    args = parser.parse_args()
    try:
        tag_release(ROOT, args.remote, args.publish, args.expected_head)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"tag: {error}\n")


if __name__ == "__main__":
    main()
