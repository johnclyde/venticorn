#!/usr/bin/env bash
# Keep the default invocation read-only. Version edits are local to the checkout.
set +x
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -eq 1 ]]; then
  case "$1" in
    --prepare)
      python3 python/version.py
      ./scripts/check-bundled-proofs.sh
      ./scripts/crossbuild.sh
      exec ./package.sh
      ;;
    --create-draft)
      exec ./scripts/upload.sh --create-draft
      ;;
  esac
fi
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != bump && ! "$1" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ) ]]; then
  echo "Usage: scripts/release.sh [bump | VERSION | --prepare | --create-draft]" >&2
  exit 2
fi
version="$(python3 python/version.py "$@")"
printf 'Release version %s\n' "$version"
