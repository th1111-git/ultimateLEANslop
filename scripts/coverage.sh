#!/usr/bin/env bash
# Whole-rulebook coverage check (DECISION_POLICY.md S1, CLAUDE.md "Whole-rulebook coverage").
#
#  1. Extract every numbered clause (N.M., N.M.K., ...) from the PDF with `pdftotext -layout`.
#  2. Parse the table rows of COVERAGE.md:   | <rule> | <CATEGORY> | <target> | <note> |
#  3. Fail (exit 1) on:
#       - a PDF clause with no row                         (missing)
#       - a clause with more than one row                  (duplicate)
#       - a numbered row that is not a clause of the PDF   (dangling rule)
#       - an invalid category
#       - a TRANSITION / TYPE/CONST / INPUT / META row whose target is empty or names a Lean
#         declaration that does not exist in the built library (dangling name)
#       - an EXCLUDED row with no justification
#       - a .lean file under UltimateLEAN/ that the root module does not import (its names
#         would be invisible to the check)
#     With --strict, also fail on any UNMAPPED row.
#  4. Print counts per category and per section.
#
# Rows whose first cell is not a rule number (e.g. `Intro`, `Def:Foul`, `Appendices`) are
# optional extras: they are validated the same way but are not required.
# Targets: one or more fully-qualified Lean names separated by commas, in backticks or not.
set -euo pipefail
cd "$(dirname "$0")/.."

STRICT=0
[[ "${1:-}" == "--strict" ]] && STRICT=1

PDF=refs/WFDF-Rules-of-Ultimate-2025-2028.pdf
COV=COVERAGE.md
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fail=0
err() { echo "FAIL: $*" >&2; fail=1; }

echo "== 1. clauses in the PDF"
pdftotext -layout "$PDF" "$tmp/rules.txt"
grep -oE '^\s*[0-9]+(\.[0-9]+)+\.(\s|$)' "$tmp/rules.txt" | tr -d ' \t\f' | sed 's/\.$//' \
  > "$tmp/pdf.txt"
echo "$(wc -l < "$tmp/pdf.txt") numbered clauses"
if [[ -n "$(sort "$tmp/pdf.txt" | uniq -d)" ]]; then
  err "PDF extraction produced duplicate numbers: $(sort "$tmp/pdf.txt" | uniq -d | tr '\n' ' ')"
fi

echo "== 2. rows in $COV"
[[ -f "$COV" ]] || { echo "FAIL: $COV missing" >&2; exit 1; }
# Table rows only, skipping the header and separator. Fields are trimmed.
awk -F'|' '
  /^\|/ {
    r=$2; c=$3; t=$4; n=$5
    gsub(/^[ \t]+|[ \t]+$/, "", r); gsub(/^[ \t]+|[ \t]+$/, "", c)
    gsub(/^[ \t]+|[ \t]+$/, "", t); gsub(/^[ \t]+|[ \t]+$/, "", n)
    if (r == "Rule" || r ~ /^-+$/ || r ~ /^:?-+:?$/) next
    printf "%s\t%s\t%s\t%s\n", r, c, t, n
  }' "$COV" > "$tmp/rows.tsv"
echo "$(wc -l < "$tmp/rows.tsv") rows"

cut -f1 "$tmp/rows.tsv" | sort | uniq -d > "$tmp/dups.txt"
while read -r d; do [[ -n "$d" ]] && err "duplicate entry for $d"; done < "$tmp/dups.txt"

cut -f1 "$tmp/rows.tsv" | grep -E '^[0-9]+(\.[0-9]+)+$' | sort -u > "$tmp/numbered.txt" || true
sort -u "$tmp/pdf.txt" > "$tmp/pdf.sorted"
comm -23 "$tmp/pdf.sorted" "$tmp/numbered.txt" > "$tmp/missing.txt"
comm -13 "$tmp/pdf.sorted" "$tmp/numbered.txt" > "$tmp/extra.txt"
while read -r m; do [[ -n "$m" ]] && err "missing entry for $m"; done < "$tmp/missing.txt"
while read -r x; do [[ -n "$x" ]] && err "entry $x is not a numbered clause of the PDF"; done < "$tmp/extra.txt"

echo "== 3. categories and targets"
: > "$tmp/names.txt"
while IFS=$'\t' read -r rule cat target note; do
  case "$cat" in
    TRANSITION|TYPE/CONST|INPUT|META)
      names="$(echo "$target" | tr -d '`' | tr ',' '\n' | sed 's/^[ \t]*//;s/[ \t]*$//' | grep -v '^$' || true)"
      if [[ -z "$names" ]]; then err "$rule: $cat entry has no Lean name"; continue; fi
      while read -r nm; do
        if [[ ! "$nm" =~ ^[A-Za-z_][A-Za-z0-9_.\'!?]*$ ]]; then
          err "$rule: '$nm' is not a Lean identifier"
        else
          printf '%s\t%s\n' "$rule" "$nm" >> "$tmp/names.txt"
        fi
      done <<< "$names" ;;
    EXCLUDED)
      [[ -z "$note$target" ]] && err "$rule: EXCLUDED without justification" ;;
    UNMAPPED)
      [[ $STRICT -eq 1 ]] && err "$rule: UNMAPPED (strict mode)" ;;
    *) err "$rule: invalid category '$cat'" ;;
  esac
done < "$tmp/rows.tsv"

echo "== 4. every library file is imported by the root module"
while read -r f; do
  mod="$(echo "${f%.lean}" | tr '/' '.')"
  grep -qE "^import ${mod//./\\.}\$" UltimateLEAN.lean || err "$f is not imported by UltimateLEAN.lean"
done < <(find UltimateLEAN -name '*.lean' | sort)

echo "== 5. Lean names exist in the build"
nnames=$(wc -l < "$tmp/names.txt")
if [[ $nnames -gt 0 ]]; then
  lake build UltimateLEAN 2>&1 | tail -n 1
  {
    echo "import UltimateLEAN"
    cut -f2 "$tmp/names.txt" | while read -r nm; do echo "#check @$nm"; done
  } > "$tmp/Names.lean"
  # Line k+1 of Names.lean checks row k of names.txt.
  lake env lean "$tmp/Names.lean" > "$tmp/lean.out" 2>&1 || true
  grep -oE 'Names\.lean:[0-9]+:[0-9]+: error' "$tmp/lean.out" | cut -d: -f2 | sort -un \
    > "$tmp/badlines.txt" || true
  while read -r ln; do
    [[ -z "$ln" ]] && continue
    row=$((ln - 1))
    if [[ $row -lt 1 ]]; then err "import UltimateLEAN failed"; continue; fi
    IFS=$'\t' read -r rule nm <<< "$(sed -n "${row}p" "$tmp/names.txt")"
    err "$rule: Lean name '$nm' does not exist (dangling)"
  done < "$tmp/badlines.txt"
  echo "$nnames name references checked"
else
  echo "no Lean names referenced yet"
fi

echo "== 6. counts"
echo "-- per category (numbered clauses)"
awk -F'\t' '$1 ~ /^[0-9]+(\.[0-9]+)+$/ {c[$2]++} END {for (k in c) printf "  %-11s %d\n", k, c[k]}' \
  "$tmp/rows.tsv" | sort
echo "-- per section: TRANSITION TYPE/CONST INPUT META EXCLUDED UNMAPPED"
awk -F'\t' '$1 ~ /^[0-9]+(\.[0-9]+)+$/ {
    split($1, p, "."); s=p[1]+0; sec[s]=1; c[s, $2]++ }
  END { for (s = 1; s <= 20; s++) if (s in sec)
    printf "  %2d  %3d %3d %3d %3d %3d %3d\n", s, c[s,"TRANSITION"], c[s,"TYPE/CONST"],
      c[s,"INPUT"], c[s,"META"], c[s,"EXCLUDED"], c[s,"UNMAPPED"] }' "$tmp/rows.tsv"
unm=$(awk -F'\t' '$2=="UNMAPPED"' "$tmp/rows.tsv" | wc -l)
echo "UNMAPPED: $unm"

if [[ $fail -ne 0 ]]; then echo "== coverage FAILED" >&2; exit 1; fi
echo "== coverage OK"
