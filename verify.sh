#!/bin/sh
# Rebuild in a new directory, with no reuse of the working tree's artifacts.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/csl-osl-verify.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp CSL.lean Audit.lean lakefile.toml lean-toolchain lake-manifest.json "$work/"
find CSL -name '*.lean' -type f -print | while IFS= read -r src; do
  mkdir -p "$work/$(dirname "$src")"
  cp "$src" "$work/$src"
done
(
  cd "$work"
  version=$(lean --version)
  printf '%s\n' "$version"
  pin=$(sed -n 's|^leanprover/lean4:v||p' lean-toolchain)
  case "$version" in
    "Lean (version $pin,"*) ;;
    *) echo "Toolchain mismatch, expected Lean $pin" >&2; exit 1 ;;
  esac
  lake --wfail build
  lake env leanchecker --verbose CSL
  lake env lean Audit.lean > audit.txt || { cat audit.txt; exit 1; }
  cat audit.txt
  find CSL -name '*.lean' -type f | sed 's/\.lean$//;s,/,.,g' | LC_ALL=C sort > sources.txt
  sed -n 's/^checked-module //p' audit.txt | grep '^CSL\.' | LC_ALL=C sort > imported.txt
  diff -u sources.txt imported.txt
  printf 'Full source coverage and kernel replay passed.\n'
)
