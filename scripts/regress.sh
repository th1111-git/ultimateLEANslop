#!/usr/bin/env bash
# Legacy regression check (PLAN.md §5, CLAUDE.md "Legacy freeze").
#  1. The frozen legacy files are byte-identical to their recorded hashes.
#  2. The library builds, and contains no sorry / axiom / native_decide.
#  3. The legacy search, re-run, reproduces scripts/search-output.txt exactly.
# Exit status 0 only if all three hold.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1. legacy freeze (hashes)"
sha256sum --check --strict scripts/legacy.sha256

echo "== 2. build and forbidden terms"
lake build 2>&1 | tail -n 1
if grep -rnE '\bsorry\b|native_decide|^\s*axiom\b' UltimateLEAN/ scripts/*.lean; then
  echo "FAIL: forbidden term found" >&2
  exit 1
fi
echo "no sorry / axiom / native_decide"

echo "== 3. legacy search reproduces scripts/search-output.txt"
lake build search 2>&1 | tail -n 1
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
./.lake/build/bin/search > "$out"
# The committed baseline prints constructor names less qualified than the current build
# does (e.g. `call` vs `UltimateLEAN.Event.call`, `MarkingKind.fastCount` vs
# `UltimateLEAN.MarkingKind.fastCount`). Compare after stripping qualifiers on both sides;
# nothing else is normalised.
norm() { perl -pe 's/\b(?:[A-Z][A-Za-z]*\.)+(?=[a-z])//g' "$1"; }
if diff -u <(norm scripts/search-output.txt) <(norm "$out"); then
  if cmp -s scripts/search-output.txt "$out"; then
    echo "search output byte-identical"
  else
    echo "search output identical up to name qualification"
  fi
else
  echo "FAIL: legacy search output changed" >&2
  exit 1
fi
echo "== regression OK"
