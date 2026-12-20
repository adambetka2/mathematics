#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lib=crossover
dir=ym/lean/crossover
mkdir -p .scratch
work=$(mktemp -d .scratch/crossover.XXXXXX)
trap 'rm -rf "$work"' EXIT
bin="$(lean --print-prefix)/bin"
if [ -n "${YM_LEAN_PATH:-}" ]; then
  root="$YM_LEAN_PATH"
else
  lake build +ym_mass_gap.lattice.mass_gap_transfer
  root="$PWD/.lake/build/lib/lean"
fi
test -f "$root/ym_mass_gap/lattice/mass_gap_transfer.olean"
export LEAN_PATH="$PWD/$work:$root:$(lake env printenv LEAN_PATH)"
"$bin/lean" --root="$dir" -DwarningAsError=true -o "$work/crossover.olean" "$dir/crossover.lean"
"$bin/lean" --root="$dir" -DwarningAsError=true "$dir/statement_audit.lean"
"$bin/lean" --root="$dir" -DwarningAsError=true "$dir/audit.lean" > "$work/axioms"
cat "$work/axioms"
uv run python checks/audit.py axioms "$dir/audit.lean" "$work/axioms"
roots=$(awk '/^#print axioms / { print $3 }' "$dir/audit.lean")
"$bin/leanexport" "$lib" -- $roots > "$work/export"
test -s "$work/export"
lake check --from-export "$work/export" --paranoid
