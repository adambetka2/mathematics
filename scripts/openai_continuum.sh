#!/bin/sh
set -eu
if [ "${CHECK_WORD_DROPS:-0}" = 1 ] && {
  [ "${CHECK_OPPOSITE:-0}" != 0 ] || { [ "${CHECK_SHIFT:-0}" != 0 ] && [ "${CHECK_SHIFT:-0}" != full ]; }
}; then
  echo "Run CHECK_WORD_DROPS=1 alone or with CHECK_SHIFT=full." >&2; exit 2
fi
[ "$#" -le 1 ] || { echo "usage: $0 [path/to/OpenAI-YM-20261104/lean]" >&2; exit 2; }
src=; if [ "$#" -eq 1 ]; then src=$(cd "$1" && pwd); fi
modes=" "
has() { case "$modes" in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
cur=${CHECK_SHIFT:-0}
while :; do
  case "$cur" in
    falsify) modes="${modes}falsify "; cur=joint ;;
    joint|shell|closure|block|radial|packing|innovation|register) modes="$modes$cur "; cur=stress ;;
    transverse) modes="${modes}transverse "; cur=block ;;
    single) modes="${modes}single "; cur=packing ;;
    gtg|response) modes="$modes$cur "; cur=innovation ;;
    window|odd) modes="$modes$cur "; cur=register ;;
    pressure|bits) modes="$modes$cur "; cur=edge ;;
    stress) modes="${modes}stress charge "; cur=edge ;;
    collar|edge) modes="$modes$cur "; cur=mean ;;
    charge|mean) modes="$modes$cur "; cur=wave ;;
    decay|wave|tube|simple) modes="$modes$cur "; cur=full ;;
    *) break ;;
  esac
done
CHECK_SHIFT=$cur
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/openai-continuum-check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/YangMills"
rev=c1bb5a5566b2bad9d593980d470439f815895317
source_file() {
  file=YangMills/"$1".lean
  if [ -n "$src" ]; then cp "$src/$file" "$work/$file"
  else curl -fsSL --proto '=https' --proto-redir '=https' \
    "https://raw.githubusercontent.com/yang-mills-group/OpenAI-YM-20261104/$rev/lean/$file" -o "$work/$file"
  fi
  [ "$(git hash-object --no-filters "$work/$file")" = "$2" ] || { echo "Unexpected source for $file at $rev" >&2; exit 1; }
}
source_file Geometry a0df1b6f50f915ac09918664d84fb6887de57d1f
source_file Wightman 8d9b0211bd08a476c6df0be1ec1643deec585883
source_file WilsonLattice 2d9a78acf031b016d25840e5e9a28a001f7e010f
builds="+MassGap.QuantumRigidity.ContinuumSpectrum +MassGap.QuantumRigidity.ChordalDecay +MassGap.Final Mathlib.Analysis.Distribution.TestFunction Mathlib.Topology.Algebra.Star.Unitary Mathlib.Data.ZMod.ValMinAbs"
add_build() { if has "$1"; then shift; builds="$builds $*"; fi; }
if [ "${CHECK_WORD_DROPS:-0}" = 1 ]; then builds="$builds +MassGap.SparsePressure"; fi
if [ "${CHECK_WILSON_SU2:-0}" = 1 ]; then builds="$builds +MassGap.Lattice.SU2MatrixIso +CubeGap"; fi
if [ "${CHECK_OPPOSITE:-0}" = 1 ]; then builds="$builds +MassGap.Opposite.Presentation"; fi
case "$CHECK_SHIFT" in 1|full) builds="$builds +MassGap.Shift.Run Mathlib.Order.Filter.Curry" ;; esac
add_build wave +MassGap.Shift.Ordered
add_build charge +MassGap.Shift.Angular +MassGap.Shift.Plateau +MassGap.Shift.Translate Mathlib.Analysis.SpecialFunctions.SmoothTransition
add_build closure +MassGap.ContinuumTarget.Assembly.SU2Gauge
add_build bits Mathlib.MeasureTheory.Integral.Pi
add_build radial Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.Calculus.ParametricIntegral
if has edge; then builds="$builds +MassGap.Shift"
elif has mean; then builds="$builds +MassGap.Shift.Rhythm"; fi
add_build pressure +MassGap.Torus.Entropy +MassGap.ScaleAnomaly.ContinuumLogTwo Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
add_build tube +MassGap.Shift.Tube
add_build packing +MassGap.QuantumRigidity.StressPackingEdge
add_build shell +MassGap.QuantumRigidity.StressDilationShell
add_build transverse +MassGap.QuantumRigidity.StressBoost
add_build single +MassGap.QuantumRigidity.StressSingle
add_build gtg +MassGap.QuantumRigidity.GTGDynamics
add_build innovation +MassGap.QuantumRigidity.StressBox
add_build window +MassGap.QuantumRigidity.WilsonWindow
LEAN_NUM_THREADS=1 lake build $builds
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
for f in Geometry Wightman WilsonLattice; do
  "$lean_cmd" --root="$work" -o "$work/YangMills/$f.olean" "$work/YangMills/$f.lean"
done
compile() {
  module=$1
  "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
  cat "$work/log"
}
stage() { cp "$1" "$work/$2.lean"; extra="$extra $2"; }
stage_shifts() {
  for part in "$@"; do
    stage "yang-mills/lean/Wightman/Shift$part.lean" "Shift$part"
  done
}
cp yang-mills/lean/Wightman/OpenAIContinuumAdapter.lean "$work/OpenAIContinuumAdapter.lean"
compile OpenAIContinuumAdapter
if [ "${CHECK_WILSON_SU2:-0}" = 1 ]; then cp yang-mills/lean/Wightman/OpenAIWilsonSU2Adapter.lean "$work/OpenAIWilsonSU2Adapter.lean"; compile OpenAIWilsonSU2Adapter; fi
if [ "${CHECK_WORD_DROPS:-0}" = 1 ]; then cp yang-mills/lean/Wightman/WordDrops.lean "$work/WordDrops.lean"; compile WordDrops; fi
if [ "${CHECK_OPPOSITE:-0}" = 1 ]; then cp yang-mills/lean/Wightman/OppositeTransfer.lean "$work/OppositeTransfer.lean"; compile OppositeTransfer; fi
case "$CHECK_SHIFT" in
  1|full)
    cp yang-mills/lean/Wightman/ShiftBoost.lean "$work/ShiftBoost.lean"
    cp yang-mills/lean/Wightman/ShiftWilson.lean "$work/ShiftWilson.lean"
    cp yang-mills/lean/Wightman/OpenAIShift.lean "$work/OpenAIShift.lean"
    for m in ShiftBoost ShiftWilson OpenAIShift; do compile "$m"; done ;;
esac
if [ "$CHECK_SHIFT" = full ]; then
  mkdir "$work/YangMills/PhysicalOPE"
  while read -r name blob; do source_file "$name" "$blob"; done < scripts/shift_hierarchy.tsv
  uv run python scripts/audit.py patch "$work/YangMills"
  while read -r name blob; do
    "$lean_cmd" --root="$work" -o "$work/YangMills/$name.olean" "$work/YangMills/$name.lean"
  done < scripts/shift_hierarchy.tsv
  extra=
  for p in Hierarchy Local Realizes; do
    cp "yang-mills/lean/Wightman/Shift$p.lean" "$work/Shift$p.lean"
  done
  if has decay || has joint; then
    stage yang-mills/lean/Wightman/PhysicalDecay.lean PhysicalDecay
    stage yang-mills/lean/Wightman/PhysicalDecayCheck.lean PhysicalDecayCheck
    stage yang-mills/lean/Wightman/PhysicalDecayObstruction.lean PhysicalDecayObstruction
    grep '^#print axioms ' "$work/PhysicalDecayCheck.lean" >> "$work/PhysicalDecayObstruction.lean"
    { echo 'import PhysicalDecayObstruction'; cat yang-mills/lean/Wightman/PhysicalDecayScale.lean; grep '^#print axioms ' "$work/PhysicalDecayObstruction.lean"; } > "$work/PhysicalDecayScale.lean"
    extra="$extra PhysicalDecayScale"
  fi
  if [ "${CHECK_WORD_DROPS:-0}" = 1 ]; then stage yang-mills/lean/Wightman/RealizedDrops.lean RealizedDrops; fi
  if has wave; then stage_shifts Wave Surface Tensor; fi
  if has charge; then stage_shifts Energy Direction Words Rates Total Box Locality Implements Sensor Products Plateau Charge; fi
  if has mean; then stage_shifts Profiles Bump Common Padded Diagonal Mixture Cut Mean; fi
  if has collar; then stage_shifts Resolvent; fi
  if has edge; then stage_shifts Decode Track Frame Signal Account Copies Read Glue Complex Edge; fi
  if has stress; then
    stage_shifts Point Stress
    stage yang-mills/lean/MassGap/QuantumRigidity/DetectorCoupling.lean DetectorCoupling
    stage yang-mills/lean/Wightman/ShiftDetectorCoupling.lean ShiftDetectorCoupling
    grep '^#print axioms ' "$work/ShiftStress.lean" >> "$work/ShiftDetectorCoupling.lean"
  fi
  if has packing; then stage_shifts Packing; fi
  if has single; then stage_shifts Single; fi
  if has innovation; then
    stage_shifts Innovation
    if has response; then stage_shifts Response; fi
    if has gtg; then stage yang-mills/lean/Wightman/ShiftGTG.lean ShiftGTG; fi
  fi
  if has joint; then
    { echo 'import PhysicalDecayScale'; cat yang-mills/lean/Wightman/PhysicalDecayJoint.lean; grep '^#print axioms ' "$work/PhysicalDecayScale.lean"; } > "$work/PhysicalDecayJoint.lean"
    extra="$extra PhysicalDecayJoint"
  fi
  if has falsify; then
    stage yang-mills/lean/MassGap/MomentTwins.lean MomentTwins
    stage yang-mills/lean/MassGap/SliceSwap.lean SliceSwap
    stage yang-mills/lean/Wightman/StressThree.lean StressThree
    {
      printf 'import %s\n' MomentTwins SliceSwap StressThree PhysicalDecayJoint
      grep -h '^#print axioms ' "$work/PhysicalDecayJoint.lean" "$work/StressThree.lean"
      printf '#print axioms YMMassGap.%s\n' SliceSwap.ceiling SliceSwap.gain_le \
        MomentTwins.separation MomentTwins.finite_moment MomentTwins.finite_corr
    } > "$work/Falsification.lean"
    extra="$extra Falsification"
  fi
  if has shell; then stage_shifts Shell; fi
  if has block; then stage_shifts Block; fi
  if has transverse; then stage_shifts Transverse; fi
  if has closure; then stage yang-mills/lean/Wightman/WightmanGap.lean WightmanGap; stage_shifts Closure; fi
  if has bits; then stage_shifts Bits; fi
  if has register; then stage_shifts Register; fi
  if has window; then stage_shifts Window Eighth; grep '^#print axioms ' "$work/ShiftWindow.lean" >> "$work/ShiftEighth.lean"; fi
  if has odd; then stage_shifts Odd; fi
  if has radial; then
    stage_shifts Radial
    stage yang-mills/lean/Wightman/ShiftRadialTransfer.lean ShiftRadialTransfer
    grep '^#print axioms ' "$work/ShiftRadial.lean" >> "$work/ShiftRadialTransfer.lean"
  fi
  if has pressure; then
    stage yang-mills/lean/Wightman/PhysicalDecay.lean PhysicalDecay
    stage yang-mills/lean/Wightman/PhysicalDecayCheck.lean PhysicalDecayCheck
    stage yang-mills/lean/Wightman/PressureDescent.lean PressureDescent
    stage yang-mills/lean/Wightman/PressureGrid.lean PressureGrid
    stage yang-mills/lean/Wightman/PressurePlateau.lean PressurePlateau
    { echo 'import PressurePlateau'; cat yang-mills/lean/Wightman/PressureCertificate.lean
      grep -h '^#print axioms ' "$work/PressureDescent.lean" "$work/PressureGrid.lean" "$work/PressurePlateau.lean"
    } > "$work/PressureCertificate.lean"
    extra="$extra PressureCertificate"
  fi
  for m in ShiftHierarchy ShiftLocal ShiftRealizes $extra; do compile "$m"; done
  if has tube; then cp yang-mills/lean/Wightman/ShiftComplex.lean "$work/ShiftComplex.lean"; compile ShiftComplex
  elif has simple; then cp yang-mills/lean/Wightman/ShiftSimple.lean "$work/ShiftSimple.lean"; compile ShiftSimple
  elif [ "${CHECK_OPPOSITE:-0}" = 1 ]; then cp yang-mills/lean/Wightman/OppositeRealizes.lean "$work/OppositeRealizes.lean"; compile OppositeRealizes; fi
fi
uv run python scripts/audit.py axioms "$work/$module.lean" "$work/log"
set -- $(awk '/^#print axioms / { print $3 }' "$work/$module.lean")
"$("$lean_cmd" --print-prefix)/bin/leanexport" "$module" -- "$@" > "$work/export"
uv run python scripts/audit.py export "$work/export" "$@"
lake check --from-export "$work/export" --paranoid
echo "PARANOID KERNEL ACCEPTED $module!"
