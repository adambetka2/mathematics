#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/gtg-direct-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=2 LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
root=MassGap/QuantumRigidity
core="GTGWilsonInteraction GTGSignedResponse GTGProjectedScale GTGStressPacking GTGTemporalPlaquettes GTGCurlCompetition"
case ${1-all} in
  core) modules="$core" ;;
  heat) modules=GTGHeatKernel ;;
  budget) modules=GTGCrossingBudget ;;
  action) modules="GTGMixedAction GTGMarkedSlab GTGWeightedPrice CommutatorFloor" ;;
  all) modules="$core GTGHeatKernel GTGCrossingBudget GTGMixedAction GTGMarkedSlab GTGWeightedPrice CommutatorFloor" ;;
  *) echo "Use sh scripts/gtg_direct.sh [core|heat|budget|action|all]" >&2; exit 2 ;;
esac
case ${1-all} in
  all|action)
    lake build +MassGap.QuantumRigidity.GTGMarkedSlab \
      +MassGap.QuantumRigidity.GTGWeightedPrice \
      +MassGap.QuantumRigidity.LoopEquations \
      +MassGap.VolumeGap.RectWilson > "$work/build.log" 2>&1 || { tail -60 "$work/build.log"; exit 1; } ;;
esac
for file in $modules; do
  echo "Checking $file"
  "$lean_cmd" --root="yang-mills/lean/$root" -DwarningAsError=true -o "$work/$file.olean" "yang-mills/lean/$root/$file.lean"
  case "${1-all}/$file" in
    all/GTGWilsonInteraction|*/GTGMixedAction|*/GTGMarkedSlab|*/GTGWeightedPrice) ;;
    *) echo "import $file" >> "$work/DirectChecks.lean" ;;
  esac
  uv run python scripts/audit.py roots "yang-mills/lean/$root/$file.lean" >> "$work/roots"
done
echo "set_option format.width 100000" >> "$work/DirectChecks.lean"
set --
while read -r name; do
  echo "#print axioms $name" >> "$work/DirectChecks.lean"
  set -- "$@" "$name"
done < "$work/roots"
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/DirectChecks.olean" \
  "$work/DirectChecks.lean" > "$work/log" || { cat "$work/log"; exit 1; }
uv run python scripts/audit.py list "$work/log" "$@"
"$("$lean_cmd" --print-prefix)/bin/leanexport" DirectChecks -- "$@" > "$work/export"
uv run python scripts/audit.py export "$work/export" "$@"
lake check --from-export "$work/export" --paranoid
