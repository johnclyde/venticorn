#!/bin/sh
# Compare all tracked working files with a local revision, including staged edits.
set -eu
cd "$(git rev-parse --show-toplevel)"
exec python3 - "$@" <<'PYTHON'
import os
import stat
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args])


def sizes(base):
    for entry in git("ls-tree", "-rlz", base).split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            _, kind, _, size = meta.split()
            if kind == b"blob":
                yield path, int(size)


def working_size(path):
    try:
        info = os.lstat(path)
    except FileNotFoundError:
        return 0
    return info.st_size if stat.S_ISREG(info.st_mode) or stat.S_ISLNK(info.st_mode) else 0


if len(sys.argv) > 2:
    sys.exit("Usage: byte_change.sh [revision]")
base = sys.argv[1] if len(sys.argv) == 2 else "main"
tree = git("rev-parse", "--verify", "--end-of-options", base + "^{tree}").strip()
before = dict(sizes(tree))
after = {p: working_size(p) for p in git("ls-files", "-z").split(b"\0") if p}
changes = [after.get(p, 0) - before.get(p, 0) for p in before.keys() | after.keys()]
total, current = sum(before.values()), sum(after.values())
delta = current - total
percent = f"{delta / total:+.2%}" if total else "n/a"
print(f"Tracked bytes at {base}  {total}")
print(f"Tracked bytes now  {current}")
print(f"Bytes added  {sum(max(n, 0) for n in changes)}")
print(f"Bytes removed  {-sum(min(n, 0) for n in changes)}")
print(f"Net change  {delta:+d} bytes ({percent})")
PYTHON
