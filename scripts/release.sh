#!/usr/bin/env bash
# Keep the default invocation read-only. Version edits are local to the checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != bump && ! "$1" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ) ]]; then
  echo "Usage: scripts/release.sh [bump | VERSION]" >&2
  exit 2
fi
version="$(python3 python/version.py "$@")"
printf 'Release version %s\n' "$version"
