#!/bin/sh
# CHECK_SHIFT=1 checks the shifted criterion with the three untouched files.
# CHECK_SHIFT=full also imports the public Realizes interface via the explicit
# Mathlib spelling update below. It does not import the existence proof.
# CHECK_SHIFT=decay audits PositivePhysicalDecay on that same interface.
# CHECK_SHIFT=collar checks the prediction and approximation criterion on Realizes.
# CHECK_SHIFT=closure checks both Wilson routes through the local all-groups target.
# CHECK_SHIFT=bits checks the hidden translation experiment and its sharp edge implication.
# CHECK_SHIFT=register checks correlation persistence for matched stress readouts.
# CHECK_SHIFT=odd checks the two orientations and the finite time-odd error.
# CHECK_SHIFT=radial checks the angular inequality and stress power bound.
# CHECK_SHIFT=stress audits the single unselected Wilson stress pair.
# CHECK_SHIFT=block checks the spatial stress trial and its conditional edge bound.
# CHECK_SHIFT=charge audits the single energy-density theorem on Realizes.
# CHECK_SHIFT=edge checks the gap implication from a single shifted seam.
# CHECK_SHIFT=mean checks the unselected sparse diagonal theorem on Realizes.
# CHECK_SHIFT=wave checks the Euclidean mixed-word theorem on Realizes.
# CHECK_SHIFT=tube checks the complex-coupling bound on Realizes.
# CHECK_SHIFT=simple audits the two- and four-copy criterion on Realizes.
# CHECK_WORD_DROPS=1 checks the direct three-time Wightman equivalence alone.
# Add CHECK_SHIFT=full to check the sharp edge on the run's own refinement.
# CHECK_OPPOSITE=1 checks the conditional Wilson-slice bridge.
# Combine it with CHECK_SHIFT=full to check this bridge on Construction.Realizes.
# Verifies ym/lean/wightman/openai_continuum_adapter.lean against the three pinned,
# unmodified public interface files of OpenAI-YM-20261104 (Geometry, Wightman, WilsonLattice),
# with -DwarningAsError=true, standard-axiom audit, and Lean paranoid kernel export replay.
set -eu
if [ "${CHECK_WORD_DROPS:-0}" = 1 ] && {
  [ "${CHECK_OPPOSITE:-0}" != 0 ] || { [ "${CHECK_SHIFT:-0}" != 0 ] && [ "${CHECK_SHIFT:-0}" != full ]; }
}; then
  echo "Run CHECK_WORD_DROPS=1 alone or with CHECK_SHIFT=full." >&2
  exit 2
fi
simple_shift=0
decay_shift=0
if [ "${CHECK_SHIFT:-0}" = decay ]; then
  decay_shift=1
  CHECK_SHIFT=full
fi
tube_shift=0
wave_shift=0
mean_shift=0
edge_shift=0
charge_shift=0
collar_shift=0
stress_shift=0
block_shift=0
if [ "${CHECK_SHIFT:-0}" = block ]; then
  block_shift=1
  CHECK_SHIFT=stress
fi
radial_shift=0
if [ "${CHECK_SHIFT:-0}" = radial ]; then
  radial_shift=1
  CHECK_SHIFT=stress
fi
odd_shift=0
if [ "${CHECK_SHIFT:-0}" = odd ]; then
  odd_shift=1
  CHECK_SHIFT=register
fi
register_shift=0
if [ "${CHECK_SHIFT:-0}" = register ]; then
  register_shift=1
  CHECK_SHIFT=stress
fi
bits_shift=0
if [ "${CHECK_SHIFT:-0}" = bits ]; then
  bits_shift=1
  CHECK_SHIFT=edge
fi
closure_shift=0
if [ "${CHECK_SHIFT:-0}" = closure ]; then
  closure_shift=1
  CHECK_SHIFT=stress
fi
if [ "${CHECK_SHIFT:-0}" = stress ]; then
  stress_shift=1
  charge_shift=1
  CHECK_SHIFT=edge
fi
if [ "${CHECK_SHIFT:-0}" = collar ]; then
  collar_shift=1
  CHECK_SHIFT=mean
fi
if [ "${CHECK_SHIFT:-0}" = charge ]; then
  charge_shift=1
  CHECK_SHIFT=wave
fi
if [ "${CHECK_SHIFT:-0}" = edge ]; then
  edge_shift=1
  CHECK_SHIFT=mean
fi
if [ "${CHECK_SHIFT:-0}" = mean ]; then
  mean_shift=1
  CHECK_SHIFT=wave
fi
if [ "${CHECK_SHIFT:-0}" = wave ]; then
  wave_shift=1
  CHECK_SHIFT=full
fi
if [ "${CHECK_SHIFT:-0}" = tube ]; then
  tube_shift=1
  CHECK_SHIFT=full
fi
if [ "${CHECK_SHIFT:-0}" = simple ]; then
  simple_shift=1
  CHECK_SHIFT=full
fi
if [ "$#" -gt 1 ]; then
  echo "usage: $0 [path/to/OpenAI-YM-20261104/lean]" >&2
  exit 2
fi
src=
if [ "$#" -eq 1 ]; then src=$(cd "$1" && pwd); fi
cd "$(dirname "$0")/.."
mkdir -p .scratch
work=$(mktemp -d "$PWD/.scratch/openai-continuum-check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/YangMills"
rev=c1bb5a5566b2bad9d593980d470439f815895317
source_file() {
  file=YangMills/"$1".lean
  if [ -n "$src" ]; then
    cp "$src/$file" "$work/$file"
  else
    curl -fsSL --proto '=https' --proto-redir '=https' \
      "https://raw.githubusercontent.com/yang-mills-group/OpenAI-YM-20261104/$rev/lean/$file" \
      -o "$work/$file"
  fi
  if [ "$(git hash-object --no-filters "$work/$file")" != "$2" ]; then
    echo "Unexpected source for $file at $rev" >&2
    exit 1
  fi
}
source_file Geometry a0df1b6f50f915ac09918664d84fb6887de57d1f
source_file Wightman 8d9b0211bd08a476c6df0be1ec1643deec585883
source_file WilsonLattice 2d9a78acf031b016d25840e5e9a28a001f7e010f
LEAN_NUM_THREADS=1 lake build +ym_mass_gap.quantum_rigidity.continuum_spectrum_bridge +ym_mass_gap.quantum_rigidity.gtg_crossover_simplification +ym_mass_gap.final \
  Mathlib.Analysis.Distribution.TestFunction \
  Mathlib.Topology.Algebra.Star.Unitary \
  Mathlib.Data.ZMod.ValMinAbs
if [ "${CHECK_WORD_DROPS:-0}" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.sparse_pressure
fi
if [ "${CHECK_OPPOSITE:-0}" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.opposite.presentation
fi
if [ "${CHECK_SHIFT:-0}" = 1 ] || [ "${CHECK_SHIFT:-0}" = full ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.shift.run Mathlib.Order.Filter.Curry
fi
if [ "$wave_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.shift.ordered
fi
if [ "$charge_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.shift.angular +ym_mass_gap.shift.plateau \
    +ym_mass_gap.shift.translate Mathlib.Analysis.SpecialFunctions.SmoothTransition
fi
if [ "$closure_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.continuum_target.assembly.su2_gauge
fi
if [ "$bits_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build Mathlib.MeasureTheory.Integral.Pi
fi
if [ "$radial_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
fi
if [ "$edge_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.shift
elif [ "$mean_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.shift.rhythm
fi
if [ "$tube_shift" = 1 ]; then
  LEAN_NUM_THREADS=1 lake build +ym_mass_gap.shift.tube
fi
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean_cmd=$(lake env which lean)
for f in Geometry Wightman WilsonLattice; do
  "$lean_cmd" --root="$work" -o "$work/YangMills/$f.olean" "$work/YangMills/$f.lean"
done
cp ym/lean/wightman/openai_continuum_adapter.lean "$work/OpenAIContinuumAdapter.lean"
"$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/OpenAIContinuumAdapter.olean" \
  "$work/OpenAIContinuumAdapter.lean" > "$work/log" || { cat "$work/log"; exit 1; }
cat "$work/log"
module=OpenAIContinuumAdapter
if [ "${CHECK_WORD_DROPS:-0}" = 1 ]; then
  module=WordDrops
  cp ym/lean/wightman/word_drops.lean "$work/$module.lean"
  "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
    "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
  cat "$work/log"
fi
if [ "${CHECK_OPPOSITE:-0}" = 1 ]; then
  module=OppositeTransfer
  cp ym/lean/wightman/opposite_transfer.lean "$work/$module.lean"
  "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
    "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
  cat "$work/log"
fi
if [ "${CHECK_SHIFT:-0}" = 1 ] || [ "${CHECK_SHIFT:-0}" = full ]; then
  cp ym/lean/wightman/shift_boost.lean "$work/ShiftBoost.lean"
  cp ym/lean/wightman/shift_wilson.lean "$work/ShiftWilson.lean"
  cp ym/lean/wightman/openai_shift.lean "$work/OpenAIShift.lean"
  for module in ShiftBoost ShiftWilson OpenAIShift; do
    "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
      "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
    cat "$work/log"
  done
fi
if [ "${CHECK_SHIFT:-0}" = full ]; then
  mkdir "$work/YangMills/PhysicalOPE"
  while read -r name blob; do
    source_file "$name" "$blob"
  done < checks/shift-hierarchy.tsv
  # The upstream project used Lean 4.32. The local Mathlib requires the
  # scalar homomorphism in a MultilinearMap. Edit only verified scratch copies.
  python3 - "$work/YangMills" <<'PY'
from pathlib import Path
import sys
for name, count in (("FreeFields", 1), ("OPECoefficientLaws", 1), ("VacuumReconstruction", 3)):
    f = Path(sys.argv[1]) / (name + ".lean")
    s = f.read_text()
    if s.count("MultilinearMap ℂ ") != count:
        raise SystemExit(f"Unexpected multilinear interface in {name}")
    f.write_text(s.replace("MultilinearMap ℂ ", "MultilinearMap (RingHom.id ℂ) "))
print("Five multilinear scalar arguments made explicit on verified temporary copies.")
PY
  while read -r name blob; do
    "$lean_cmd" --root="$work" -o "$work/YangMills/$name.olean" "$work/YangMills/$name.lean"
  done < checks/shift-hierarchy.tsv
  cp ym/lean/wightman/shift_hierarchy.lean "$work/ShiftHierarchy.lean"
  cp ym/lean/wightman/shift_local.lean "$work/ShiftLocal.lean"
  cp ym/lean/wightman/shift_realizes.lean "$work/ShiftRealizes.lean"
  extra=
  if [ "$decay_shift" = 1 ]; then
    cp ym/lean/wightman/physical_decay.lean "$work/PhysicalDecay.lean"
    cp ym/lean/wightman/physical_decay_check.lean "$work/PhysicalDecayCheck.lean"
    extra="PhysicalDecay PhysicalDecayCheck"
  fi
  if [ "${CHECK_WORD_DROPS:-0}" = 1 ]; then
    cp ym/lean/wightman/realized_drops.lean "$work/RealizedDrops.lean"
    extra=RealizedDrops
  fi
  if [ "$wave_shift" = 1 ]; then
    cp ym/lean/wightman/shift_wave.lean "$work/ShiftWave.lean"
    cp ym/lean/wightman/shift_surface.lean "$work/ShiftSurface.lean"
    cp ym/lean/wightman/shift_tensor.lean "$work/ShiftTensor.lean"
    extra="ShiftWave ShiftSurface ShiftTensor"
  fi
  if [ "$charge_shift" = 1 ]; then
    for part in Energy Direction Words Rates Total Box Locality Implements Sensor Products Plateau Charge; do
      file=$(printf '%s' "$part" | tr '[:upper:]' '[:lower:]')
      cp "ym/lean/wightman/shift_$file.lean" "$work/Shift$part.lean"
      extra="$extra Shift$part"
    done
  fi
  if [ "$mean_shift" = 1 ]; then
    for part in Profiles Bump Common Padded Diagonal Mixture Cut Mean; do
      file=$(printf '%s' "$part" | tr '[:upper:]' '[:lower:]')
      cp "ym/lean/wightman/shift_$file.lean" "$work/Shift$part.lean"
      extra="$extra Shift$part"
    done
  fi
  if [ "$collar_shift" = 1 ]; then
    cp ym/lean/wightman/shift_resolvent.lean "$work/ShiftResolvent.lean"
    extra="$extra ShiftResolvent"
  fi
  if [ "$edge_shift" = 1 ]; then
    for part in Decode Track Frame Signal Account Copies Read Glue Complex Edge; do
      file=$(printf '%s' "$part" | tr '[:upper:]' '[:lower:]')
      cp "ym/lean/wightman/shift_$file.lean" "$work/Shift$part.lean"
      extra="$extra Shift$part"
    done
  fi
  if [ "$stress_shift" = 1 ]; then
    cp ym/lean/wightman/shift_point.lean "$work/ShiftPoint.lean"
    cp ym/lean/wightman/shift_stress.lean "$work/ShiftStress.lean"
    extra="$extra ShiftPoint ShiftStress"
  fi
  if [ "$block_shift" = 1 ]; then
    cp ym/lean/wightman/shift_block.lean "$work/ShiftBlock.lean"
    extra="$extra ShiftBlock"
  fi
  if [ "$closure_shift" = 1 ]; then
    cp ym/lean/wightman/wightman_gap.lean "$work/WightmanGap.lean"
    cp ym/lean/wightman/shift_closure.lean "$work/ShiftClosure.lean"
    extra="$extra WightmanGap ShiftClosure"
  fi
  if [ "$bits_shift" = 1 ]; then
    cp ym/lean/wightman/shift_bits.lean "$work/ShiftBits.lean"
    extra="$extra ShiftBits"
  fi
  if [ "$register_shift" = 1 ]; then
    cp ym/lean/wightman/shift_register.lean "$work/ShiftRegister.lean"
    extra="$extra ShiftRegister"
  fi
  if [ "$odd_shift" = 1 ]; then
    cp ym/lean/wightman/shift_odd.lean "$work/ShiftOdd.lean"
    extra="$extra ShiftOdd"
  fi
  if [ "$radial_shift" = 1 ]; then
    cp ym/lean/wightman/shift_radial.lean "$work/ShiftRadial.lean"
    extra="$extra ShiftRadial"
  fi
  for module in ShiftHierarchy ShiftLocal ShiftRealizes $extra; do
    "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
      "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
    cat "$work/log"
  done
  if [ "$tube_shift" = 1 ]; then
    module=ShiftComplex
    cp ym/lean/wightman/shift_complex.lean "$work/$module.lean"
    "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
      "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
    cat "$work/log"
  elif [ "$simple_shift" = 1 ]; then
    module=ShiftSimple
    cp ym/lean/wightman/shift_simple.lean "$work/$module.lean"
    "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
      "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
    cat "$work/log"
  elif [ "${CHECK_OPPOSITE:-0}" = 1 ]; then
    module=OppositeRealizes
    cp ym/lean/wightman/opposite_realizes.lean "$work/$module.lean"
    "$lean_cmd" --root="$work" -DwarningAsError=true -o "$work/$module.olean" \
      "$work/$module.lean" > "$work/log" || { cat "$work/log"; exit 1; }
    cat "$work/log"
  fi
fi
python3 - "$work" "$module" <<'PY'
from pathlib import Path
import re, sys
p = Path(sys.argv[1])
roots = re.findall(r"^#print axioms (\S+)", (p / (sys.argv[2] + ".lean")).read_text(), re.M)
observed = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", (p / "log").read_text())
if not roots or sorted(roots) != sorted(name for name, _ in observed):
    raise SystemExit(f"Missing axiom audit: expected {roots}, observed {observed}")
for name, raw in observed:
    bad = {a.strip() for a in raw.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
    if bad:
        raise SystemExit(f"{name} uses unexpected axioms {bad}")
print(f"Verified {len(roots)} OpenAI continuum adapter roots (standard axioms only).")
PY
set --
while read -r directive kind name; do
  if [ "$directive" = '#print' ] && [ "$kind" = axioms ]; then
    set -- "$@" "$name"
  fi
done < "$work/$module.lean"
"$("$lean_cmd" --print-prefix)/bin/leanexport" "$module" -- "$@" > "$work/export"
# A header-only export is nonempty and can pass kernel replay vacuously.
python3 - "$work/export" "$@" <<'PY'
import json, sys
missing = set(sys.argv[2:])
if not missing:
    raise SystemExit("No requested theorem roots")
prefixes = {0: ""}
with open(sys.argv[1], "rb") as stream:
    for line in stream:
        if line.startswith(b'{"in":'):
            obj = json.loads(line)
            part = obj.get("str")
            if part and part["pre"] in prefixes:
                parent = prefixes[part["pre"]]
                prefixes[obj["in"]] = (parent + "." if parent else "") + part["str"]
        elif line.startswith(b'{"thm":'):
            missing.discard(prefixes.get(json.loads(line)["thm"]["name"]))
if missing:
    raise SystemExit(f"Missing exported theorem roots {sorted(missing)}")
print(f"Confirmed {len(sys.argv)-2} theorem roots in the kernel export.")
PY
lake check --from-export "$work/export" --paranoid
echo "PARANOID KERNEL ACCEPTED $module!"
