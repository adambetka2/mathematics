#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/gtg-star-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp yang-mills/lean/MassGap/Shift/GTGStar.lean "$work/GTGStar.lean"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/GTGStar.olean" \
  "$work/GTGStar.lean" > "$work/log" || { cat "$work/log"; exit 1; }
cat "$work/log"
set --
for name in gaussSum star face collective; do
  root="YMMassGap.Shift.GTGStar.$name"
  grep -Fxq "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
  set -- "$@" "$root"
done
"$("$lean_cmd" --print-prefix)/bin/leanexport" GTGStar -- "$@" > "$work/export"
uv run python scripts/audit.py export "$work/export" "$@"
lake check --from-export "$work/export" --paranoid
