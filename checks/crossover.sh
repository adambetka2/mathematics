#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lib=Crossover
dir=ym/lean/Crossover
mkdir -p .scratch
work=$(mktemp -d .scratch/crossover.XXXXXX)
trap 'rm -rf "$work"' EXIT
bin="$(lean --print-prefix)/bin"
if [ -n "${YM_LEAN_PATH:-}" ]; then
  root="$YM_LEAN_PATH"
else
  lake build +MassGap.Lattice.MassGapTransfer
  root="$PWD/.lake/build/lib/lean"
fi
test -f "$root/MassGap/Lattice/MassGapTransfer.olean"
export LEAN_PATH="$PWD/$work:$root:$(lake env printenv LEAN_PATH)"
"$bin/lean" --root="$dir" -DwarningAsError=true -o "$work/Crossover.olean" "$dir/Crossover.lean"
"$bin/lean" --root="$dir" -DwarningAsError=true "$dir/StatementAudit.lean"
"$bin/lean" --root="$dir" -DwarningAsError=true "$dir/Audit.lean" > "$work/axioms"
cat "$work/axioms"
uv run python checks/audit.py axioms "$dir/Audit.lean" "$work/axioms"
roots=$(awk '/^#print axioms / { print $3 }' "$dir/Audit.lean")
"$bin/leanexport" "$lib" -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
