#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/gtg-energy-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp ym/lean/ym_mass_gap/shift/gtg_energy.lean "$work/GTGEnergy.lean"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/GTGEnergy.olean" \
  "$work/GTGEnergy.lean" > "$work/log" || { cat "$work/log"; exit 1; }
cat "$work/log"
set --
for name in squareIdentity vacuumIdentity energyBound fourthMoment chargeBound; do
  root="YMMassGap.Shift.GTGEnergy.$name"
  expected='[propext, Classical.choice, Quot.sound]'
  if [ "$name" = squareIdentity ]; then expected='[propext]'; fi
  grep -Fxq "'$root' depends on axioms: $expected" "$work/log"
  set -- "$@" "$root"
done
"$("$lean_cmd" --print-prefix)/bin/leanexport" GTGEnergy -- "$@" > "$work/export"
uv run python checks/audit.py export "$work/export" "$@"
lake check --from-export "$work/export" --paranoid
