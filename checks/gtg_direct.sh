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
  action) modules="GTGMixedAction GTGMarkedSlab GTGWeightedPrice" ;;
  all) modules="$core GTGHeatKernel GTGCrossingBudget GTGMixedAction GTGMarkedSlab GTGWeightedPrice" ;;
  *) echo "Use sh checks/gtg_direct.sh [core|heat|budget|action|all]" >&2; exit 2 ;;
esac
case ${1-all} in
  all|action)
    lake build +MassGap.QuantumRigidity.GTGMarkedSlab \
      +MassGap.QuantumRigidity.LoopPolchinski \
      +MassGap.VolumeGap.RectWilson > "$work/build.log" 2>&1 || { tail -60 "$work/build.log"; exit 1; } ;;
esac
for file in $modules; do
  echo "Checking $file"
  "$lean_cmd" --root="ym/lean/$root" -DwarningAsError=true -o "$work/$file.olean" "ym/lean/$root/$file.lean"
  case "${1-all}/$file" in
    all/GTGWilsonInteraction|*/GTGMixedAction|*/GTGMarkedSlab) ;;
    *) echo "import $file" >> "$work/DirectChecks.lean" ;;
  esac
  uv run python checks/audit.py roots "ym/lean/$root/$file.lean" >> "$work/roots"
done
echo "set_option pp.width 100000" >> "$work/DirectChecks.lean"
set --
while read -r name; do
  echo "#print axioms $name" >> "$work/DirectChecks.lean"
  set -- "$@" "$name"
done < "$work/roots"
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/DirectChecks.olean" \
  "$work/DirectChecks.lean" > "$work/log" || { cat "$work/log"; exit 1; }
uv run python checks/audit.py list "$work/log" "$@"
"$("$lean_cmd" --print-prefix)/bin/leanexport" DirectChecks -- "$@" > "$work/export"
uv run python checks/audit.py export "$work/export" "$@"
lake check --from-export "$work/export" --paranoid
