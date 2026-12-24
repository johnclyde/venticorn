#!/usr/bin/env bash
# Build and replay in a private directory. Never use a developer's cache.
set -euo pipefail
cd "$(dirname "$0")/.."
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cp vscode/extension/acornlib/*.ac "$work/"
export VENTICORN_LIBRARY="$work"
cargo run --locked --release --bin verify -- --certs
cargo run --locked --release --bin verify -- --reverify
