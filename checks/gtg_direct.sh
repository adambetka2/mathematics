#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/gtg-direct-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=2 LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
root=ym_mass_gap/quantum_rigidity
core="gtg_wilson_interaction gtg_signed_response gtg_projected_scale gtg_stress_packing gtg_temporal_plaquettes gtg_curl_competition"
case ${1-all} in
  core) modules="$core" ;;
  heat) modules=gtg_heat_kernel ;;
  budget) modules=gtg_crossing_budget ;;
  action) modules="gtg_mixed_action gtg_marked_slab gtg_weighted_price" ;;
  all) modules="$core gtg_heat_kernel gtg_crossing_budget gtg_mixed_action gtg_marked_slab gtg_weighted_price" ;;
  *) echo "Use sh checks/gtg_direct.sh [core|heat|budget|action|all]" >&2; exit 2 ;;
esac
case ${1-all} in
  all|action)
    lake build +ym_mass_gap.quantum_rigidity.gtg_marked_slab \
      +ym_mass_gap.quantum_rigidity.master_loop_polchinski_push \
      +ym_mass_gap.volume_gap.rect_wilson > "$work/build.log" 2>&1 || { tail -60 "$work/build.log"; exit 1; } ;;
esac
for file in $modules; do
  echo "Checking $file"
  "$lean_cmd" --root="ym/lean/$root" -DwarningAsError=true -o "$work/$file.olean" "ym/lean/$root/$file.lean"
  case "${1-all}/$file" in
    all/gtg_wilson_interaction|*/gtg_mixed_action|*/gtg_marked_slab) ;;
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
