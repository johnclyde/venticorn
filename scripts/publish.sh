#!/usr/bin/env bash
set -euo pipefail
# Publish only the inspected, version-matched Marketplace archive.
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--publish" && "$1" != "--dry-run" ) ]]; then
  echo "Usage: scripts/publish.sh [--dry-run | --publish]" >&2
  exit 2
fi
version="$(python3 python/version.py)"
archive="$(python3 - "$version" <<'PY'
import sys
from pathlib import Path

sys.path.insert(0, str(Path.cwd() / "python"))
from publish import extension_asset

print(extension_asset(Path.cwd(), sys.argv[1])[0])
PY
)"
python3 tests/vsix_test.py "$archive"
if [[ "${1:---dry-run}" == "--publish" ]]; then
  latest="$(gh release view --repo johnclyde/venticorn --json tagName --jq .tagName)"
  if [[ "$latest" != "v$version" ]]; then
    printf 'Expected release v%s, found %s. Check the published servers.\n' "$version" "$latest" >&2
    exit 1
  fi
  exec "${VSCE:-vsce}" publish --packagePath "$archive"
fi
printf 'Verified %s for Marketplace publication.\n' "$archive"
