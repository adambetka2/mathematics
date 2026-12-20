#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lib=${1:?expected a Lean module}
dir=${2:?expected the audit directory}
case "$dir" in
  */lean|*/lean/*) root="${dir%%/lean*}/lean" ;;
  *) root="${dir%%/*}" ;;
esac
case "${3:-here}" in
  here) statement="$dir/statement_audit.lean" ;;
  root) statement="$root/statement_audit.lean" ;;
  none) statement= ;;
  *) exit 2 ;;
esac
test -f "$dir/audit.lean"
lake build "+$lib"
mkdir -p .scratch
work=$(mktemp -d .scratch/result-audit.XXXXXX)
trap 'rm -rf "$work"' EXIT
[ -z "$statement" ] || lake env lean --root="$root" -DwarningAsError=true "$statement"
lake env lean --root="$root" -DwarningAsError=true "$dir/audit.lean" > "$work/axioms"
cat "$work/axioms"
uv run python checks/audit.py axioms "$dir/audit.lean" "$work/axioms"
roots=$(awk '/^#print axioms / { print $3 }' "$dir/audit.lean")
lake env "$(lean --print-prefix)/bin/leanexport" "$lib" -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
