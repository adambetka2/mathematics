#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$ROOT_DIR"

export LEAN_NUM_THREADS=2

echo "=== 1. Checking zero sorry/admit/native_decide/custom axioms ==="
LEAN_DIR="conjectures/partial/vertex-transitive-expander-cutoff/lean"
if grep -rnE '\b(sorry|admit|native_decide)\b|^axiom ' "$LEAN_DIR"; then
  echo "ERROR: Forbidden tactic or custom axiom found!"
  exit 1
fi
echo "  [OK] Zero sorry / admit / native_decide / custom axiom."

echo "=== 2. Running repo paranoid kernel audit (scripts/run.sh) ==="
sh scripts/run.sh ExpanderCutoff "$LEAN_DIR" none

echo "=== 3. Strict -DwarningAsError=true check on every Lean source module ==="
LEAN_FILES=(
  "$LEAN_DIR/ExpanderCutoff/Basic.lean"
  "$LEAN_DIR/ExpanderCutoff/FisherHarnack.lean"
  "$LEAN_DIR/ExpanderCutoff/LeftRight.lean"
  "$LEAN_DIR/ExpanderCutoff/Subadditive.lean"
  "$LEAN_DIR/ExpanderCutoff/Teleportation.lean"
  "$LEAN_DIR/ExpanderCutoff/Advanced.lean"
  "$LEAN_DIR/ExpanderCutoff/Parabolic.lean"
  "$LEAN_DIR/ExpanderCutoff.lean"
)
for f in "${LEAN_FILES[@]}"; do
  echo "  Checking $f ..."
  lake env lean --root="$LEAN_DIR" -DwarningAsError=true "$f"
done

echo "=== 4. Running Reproducible Python Numerical Verification Suite ==="
uv run --with numpy --with scipy --with networkx python -B \
  conjectures/partial/vertex-transitive-expander-cutoff/experiments/verify_cutoff.py

echo "=== ALL LEAN 4 PARANOID KERNEL AND NUMERICAL CHECKS PASSED ==="
