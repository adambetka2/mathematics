#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$ROOT_DIR"

export LEAN_NUM_THREADS=2

echo "=== 1. Checking zero sorry/admit/native_decide/custom axioms ==="
LEAN_DIR="results/partial/vertex-transitive-expander-cutoff/lean"
if grep -rnE '\b(sorry|admit|native_decide)\b|^axiom ' "$LEAN_DIR"; then
  echo "ERROR: Forbidden tactic or custom axiom found!"
  exit 1
fi
echo "  [OK] Zero sorry / admit / native_decide / custom axiom."

echo "=== 2. Running repo paranoid kernel audit (checks/run.sh) ==="
sh checks/run.sh expander_cutoff "$LEAN_DIR" none

echo "=== 3. Strict -DwarningAsError=true check on every Lean source module ==="
LEAN_FILES=(
  "$LEAN_DIR/expander_cutoff/basic.lean"
  "$LEAN_DIR/expander_cutoff/fisher_harnack.lean"
  "$LEAN_DIR/expander_cutoff/left_right.lean"
  "$LEAN_DIR/expander_cutoff/subadditive.lean"
  "$LEAN_DIR/expander_cutoff/teleportation.lean"
  "$LEAN_DIR/expander_cutoff/advanced.lean"
  "$LEAN_DIR/expander_cutoff/parabolic.lean"
  "$LEAN_DIR/expander_cutoff.lean"
)
for f in "${LEAN_FILES[@]}"; do
  echo "  Checking $f ..."
  lake env lean --root="$LEAN_DIR" -DwarningAsError=true "$f"
done

echo "=== 4. Running Reproducible Python Numerical Verification Suite ==="
uv run --with numpy --with scipy --with networkx python -B \
  results/partial/vertex-transitive-expander-cutoff/experiments/verify_cutoff_theorems.py

echo "=== ALL LEAN 4 PARANOID KERNEL AND NUMERICAL CHECKS PASSED ==="
