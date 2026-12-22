#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
modules=${1:?expected Lean modules}
dir=${2:?expected the checked folder}
case "$dir" in
  */lean|*/lean/*) root="${dir%%/lean*}/lean" ;;
  *) root="$dir" ;;
esac
case "${3:-here}" in
  here) statement="$dir/StatementAudit.lean" ;;
  root) statement="$root/StatementAudit.lean" ;;
  none) statement= ;;
  *) exit 2 ;;
esac
mkdir -p .scratch
work=$(mktemp -d .scratch/result-audit.XXXXXX)
trap 'rm -rf "$work"' EXIT
audit="$dir/Audit.lean"
audit_root=$root
if [ ! -f "$audit" ]; then
  audit="$work/Audit.lean"
  audit_root=$work
  uv run --with pyarrow python -B scripts/targets.py audit "$dir" > "$audit"
fi
lake build $(printf '+%s ' $modules)
[ -z "$statement" ] || lake env lean --root="$root" -DwarningAsError=true "$statement"
lake env lean --root="$audit_root" -DwarningAsError=true "$audit" > "$work/axioms"
cat "$work/axioms"
uv run python scripts/audit.py axioms "$audit" "$work/axioms"
roots=$(awk '/^#print axioms / { print $3 }' "$audit")
lake env "$(lean --print-prefix)/bin/leanexport" $modules -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
