#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
RES_DIR="$ROOT_DIR/results/su2-u1-separation-102"
YMCORE_DIR="$ROOT_DIR/ymcore"
MODE="fast"
if [[ "${1:-}" == "--full" ]]; then
  MODE="full"
elif [[ "${1:-}" == "--legacy" ]]; then
  MODE="legacy"
fi

cd "$ROOT_DIR"

echo "=== [1/5] Lean 4 build and axiom audit (Res_su2_separation, 15 modules) ==="
BUILD_OUT="$(LEAN_NUM_THREADS=4 lake build Res_su2_separation 2>&1)"
echo "$BUILD_OUT"
AXIOM_OUT="$(lake env lean "$RES_DIR/lean/su2_separation/audit.lean" 2>&1)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|error:" >/dev/null; then
  echo "FAIL: Lean audit reported forbidden axiom or error."
  exit 1
fi
THEOREM_COUNT="$(echo "$AXIOM_OUT" | grep -cE "depends on axioms:|does not depend on any axioms" || true)"
if [[ "$THEOREM_COUNT" -lt 182 ]]; then
  echo "FAIL: Expected at least 182 audited Lean theorems, found $THEOREM_COUNT."
  exit 1
fi
echo "OK: $THEOREM_COUNT Lean 4 theorems verified with zero sorry and standard axioms only."

echo "=== [2/5] Validate certified JSON certificates (beta = 1.020, 1.022, 1.026, and 1.045) ==="
python3 - "$RES_DIR" <<'PY'
import json, os, sys
res_dir = sys.argv[1]
for fname, exp_beta in [
    ("certificate_102.json", 1.02),
    ("certificate_1022.json", 1.022),
    ("certificate_1026.json", 1.026),
    ("certificate_1045.json", 1.045),
]:
    path = os.path.join(res_dir, fname)
    with open(path) as f:
        d = json.load(f)
    assert abs(d["beta"] - exp_beta) < 1e-9, f"{fname}: beta mismatch"
    assert d["a_kp"] > 0.0, f"{fname}: a_kp <= 0"
    assert d["p_act"] <= d["p_act_cap"], f"{fname}: p_act > p_act_cap"
    assert d["max_vis"] < 1.0, f"{fname}: max_vis >= 1"
    assert d["rho_rig"] < 1.0 and d["rho_tail"] < 1.0, f"{fname}: spectral radius >= 1"
    assert d["max_rat"] <= 1.0, f"{fname}: max_rat > 1"
    assert d["core_max"] < 1.0, f"{fname}: core_max >= 1"
    assert d["audit_37_max"] < 1.0, f"{fname}: audit_37_max >= 1"
    assert d["dmax"] >= 11, f"{fname}: dmax < 11"
    assert all(r <= u for r, u in zip(d["M_req"], d["M_used"])), f"{fname}: M_req > M_used"
    for b_u1, info in d["controls"]["u1"].items():
        assert info["diverged"] is True, f"{fname}: U(1) control at {b_u1} did not diverge"
    assert d["controls"]["global_inf_ab43"] > 1.0, f"{fname}: Abelianized global inf <= 1"
    print(f"OK: {fname} (beta={d['beta']}, rho_tail={d['rho_tail']:.5f}, max_rat={d['max_rat']:.5f}, "
          f"core_max={d['core_max']:.5f}, audit_37_max={d['audit_37_max']:.5f})")
PY

echo "=== [3/5] Verify Section 0 exact algebra/combinatorics and Section 4 Gate-1 controls (ymcore) ==="
make -C "$YMCORE_DIR" -j8 all >/dev/null
python3 - "$YMCORE_DIR" "$RES_DIR" <<'PY'
import sys, os
sys.path.insert(0, os.path.join(sys.argv[1], "python"))
sys.path.insert(0, sys.argv[2])
import ymcore
from ymcore.beta_cert import verify_section_0
from certify_1026 import verify_sharp_com_rational
ymcore.init(0)
ymcore.self_test()
verify_section_0()
n_sharp, _ = verify_sharp_com_rational()
assert n_sharp == 945
c102 = ymcore.section4_controls(1.02, (1.128, 1.075, 0.395))
assert c102["global_inf_ab43"] > 1.04
c1022 = ymcore.section4_controls(1.022, (1.122, 1.073, 0.391))
assert c1022["global_inf_ab43"] > 1.04
c1026 = ymcore.section4_controls(1.026, (1.124, 1.071, 0.388))
assert c1026["global_inf_ab43"] > 1.05
c1045 = ymcore.section4_controls(1.045, (1.1316, 1.0714, 0.3852))
assert c1045["global_inf_ab43"] > 1.11
print(f"OK: ymcore Section 0, universal sharp C_om (945 rational splits), and Section 4 Gate-1 controls verified "
      f"(ab43_102={c102['global_inf_ab43']:.5f}, ab43_1022={c1022['global_inf_ab43']:.5f}, "
      f"ab43_1026={c1026['global_inf_ab43']:.5f}, ab43_1045={c1045['global_inf_ab43']:.5f}).")
PY

echo "=== [4/5] Standalone outward-rounded hardware interval verifier (Section 1 u3_r + Section 3 DMAX=11) ==="
cc -O2 -ffp-contract=off -frounding-math -fno-fast-math -fno-associative-math -shared -fPIC \
  -o "$RES_DIR/cert_verifier/libiv_kernel.so" "$RES_DIR/cert_verifier/iv_kernel.c" -lm
python3 -u "$RES_DIR/cert_verifier/verify_certificate_rigorous.py" \
  --witness "$RES_DIR/cert_verifier/witness_102.json"

if [[ "$MODE" == "full" ]]; then
  echo "=== [5/5] Full end-to-end certified recomputation via ymcore (beta = 1.020, 1.022, 1.026, and 1.045) ==="
  python3 -u "$YMCORE_DIR/python/ymcore/beta_cert.py" --beta 1.020 --mode cert-gpu \
    --json-out "$RES_DIR/certificate_102.json"
  python3 -u "$YMCORE_DIR/python/ymcore/beta_cert.py" --beta 1.022 --mode cert-gpu \
    --json-out "$RES_DIR/certificate_1022.json"
  python3 -u "$RES_DIR/certify_1026.py" --mode cert-gpu \
    --json-out "$RES_DIR/certificate_1026.json"
  python3 -u "$RES_DIR/certify_frontier.py" --beta 1.045 --mode cert-cpu \
    --credits 1.1316,1.0714,0.3852 --M-used 1.0095,1.0095,1.0463,1.0152 \
    --th-mc 0.372 --p-act-cap 0.2320 --bfs-mode 2 --exact-indep-max 10 \
    --json-out "$RES_DIR/certificate_1045.json"
elif [[ "$MODE" == "legacy" ]]; then
  echo "=== [5/5] Legacy reference recomputation (archive/audit_certificate.py & archive/push_l4.py) ==="
  python3 -u "$RES_DIR/archive/audit_certificate.py" --json-out "$RES_DIR/certificate_102.json"
  python3 -u "$RES_DIR/archive/push_l4.py" --beta 1.022 --use-iv --n-sub-iv 2400 --dmax 11 \
    --json-out "$RES_DIR/certificate_1022.json"
else
  echo "=== [5/5] Default verification complete (pass --full for ~2m ymcore certified recomputation, or --legacy for archived scripts) ==="
fi
