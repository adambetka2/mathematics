#!/usr/bin/env python3
"""
zeus_true_theta_power.py — 100% Gauge-Invariant Worst-Case Nonlinear theta_NL^{TRUE}(U, V)
===========================================================================================
Uses exact adjoint F^* + power iteration on M = F^* H^{-2} F to find the TRUE gauge-covariant
worst-case nonlinear soft-blocking constant theta_NL^{TRUE}(U, V) = sup_{||xi||=1} ||H^{-1} F xi||^2
on real thermal 4D SU(2) configs (beta = 7.0 -> 50.0 -> inf), separating:
  - Ric = 0     (pure non-Abelian action Hessian -> isolates [A_mu, u_0] commutator lift!)
  - Ric = 2/beta (full Bakry-Emery Hessian -> adds S^3 Ricci lift!)
Compare directly against 4D U(1) where theta_NL = 4.000000 identically!
Writes archived report to ym/data/zeus-true-theta-power.txt.
"""

import ctypes
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_NLH = ROOT / "ym" / "experiments" / "libym_nlhess.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "zeus-true-theta-power.txt"

lib_h = ctypes.CDLL(str(LIB_NLH))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)

lib_h.su2_adjoint_selftest_c.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_uint64]
lib_h.su2_adjoint_selftest_c.restype = ctypes.c_double
lib_h.su2_true_theta_power_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, _dp, ctypes.c_uint64
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def main():
    t0 = time.time()
    lines = []
    seed = 88000
    rng = np.random.default_rng(888)

    log(lines, "=" * 110)
    log(lines, "EXACT 100% GAUGE-INVARIANT WORST-CASE NONLINEAR theta_NL^{TRUE}(U, V) VIA POWER ITERATION (4D SU(2))")
    log(lines, "=" * 110)

    log(lines, "\n--- SELF-TEST 1: EXACT ADJOINT |<F xi, u> - <xi, F^* u>| / |<F xi, u>| ---")
    for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
        err = lib_h.su2_adjoint_selftest_c(4, n_ape, alp, 12.0, seed); seed += 1
        log(lines, f"  {lbl:>10s} : adjoint rel err = {err:.3e}  ({'PASS' if err < 1e-7 else 'FAIL!'})")
        assert err < 1e-7, f"Adjoint mismatch for {lbl}: {err}"

    log(lines, "\n--- SELF-TEST 2: FLAT VACUUM U = 1 (MUST HIT 4.000000 VIA POWER ITERATION!) ---")
    Uflat = np.zeros((4, 4, 4, 4, 4, 4), dtype=np.float64); Uflat[..., 0] = 1.0
    Uflat = np.ascontiguousarray(Uflat)
    for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE2(0.30)", 2, 0.30)]:
        out4 = np.zeros(4, dtype=np.float64)
        lib_h.su2_true_theta_power_c(Uflat.ctypes.data_as(_dp), 4, 1e9, n_ape, alp, 12.0, 0, 14, out4.ctypes.data_as(_dp), seed)
        seed += 1
        log(lines, f"  flat {lbl:>10s} : theta_TRUE(Ric=0) = {out4[0]:.6f} | lam_min = {out4[2]:+.5f}")

    log(lines, "\n--- REAL THERMAL 4D SU(2) TRUE WORST-CASE theta_NL (L = 4, APE2(0.30), lam = 12.0 & 25.0, n_pow = 14) ---")
    log(lines, "  Isolates BOTH pure non-Abelian [A, u_0] (Ric=0) AND full S^3 Ricci + [A, u_0] (Ric=2/beta)!")
    log(lines, f"  {'beta':>6s} {'lam':>5s} {'softV':>5s} | {'lam_act':>8s} {'lam_BE':>8s} | "
               f"{'th(Ric=0)':>10s} {'max(Ric0)':>10s} | {'th(BE)':>10s} {'max(BE)':>10s} | {'4-th(BE)':>9s}")
    log(lines, "  " + "-" * 102)

    for beta in [7.00, 10.00, 15.00, 25.00, 50.00]:
        U = rng.standard_normal((4, 4, 4, 4, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 90, 3, seed); seed += 1
        cfgs = []
        for _ in range(8):
            lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 8, 3, seed); seed += 1
            cfgs.append(U.copy())
        for lv, sv in [(12.0, 0), (12.0, 1), (25.0, 1)]:
            res = []
            for Ucfg in cfgs:
                out4 = np.zeros(4, dtype=np.float64)
                lib_h.su2_true_theta_power_c(
                    Ucfg.ctypes.data_as(_dp), 4, beta, 2, 0.30, lv, sv, 14, out4.ctypes.data_as(_dp), seed
                )
                seed += 1
                res.append(out4)
            res = np.asarray(res)
            v0 = res[:, 0] > 0; v1 = res[:, 1] > 0
            m0 = float(np.mean(res[v0, 0])) if np.any(v0) else float("nan")
            x0 = float(np.max(res[v0, 0])) if np.any(v0) else float("nan")
            m1 = float(np.mean(res[v1, 1])) if np.any(v1) else float("nan")
            x1 = float(np.max(res[v1, 1])) if np.any(v1) else float("nan")
            log(lines, f"  {beta:6.2f} {lv:5.1f} {('yes' if sv else 'no'):>5s} | {res[:,2].mean():+8.4f} {res[:,3].mean():+8.4f} | "
                       f"{m0:10.5f} {x0:10.5f} | {m1:10.5f} {x1:10.5f} | {4.0 - m1:+9.5f}")
        log(lines, "  " + "-" * 102)

    log(lines, f"\nCompleted True Gauge-Invariant Power-Iteration theta_NL Probe in {time.time() - t0:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
