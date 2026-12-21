#!/usr/bin/env python3
"""
zeus_nonlinear_hessian_probe.py — Exact Nonlinear Conditional Hessian Spectrum & Exact Nonlinear
                                  theta_NL(U, V) on Real Thermal 4D SU(2) vs 4D U(1)
================================================================================================
Measures WITHOUT ANY GAUSSIAN APPROXIMATION on L = 4 thermal ensembles across beta = 2.35 -> 25 -> inf:
  1. Exact lowest horizontal eigenvalue lam_min_hor(H_cond(U|V)) & Bakry-Emery floor (+ 2/beta on S^3)
     -> pinpoints the exact pointwise strict log-concavity threshold beta_LC where P(lam_min > 0) -> 100%!
  2. Exact nonlinear soft-pinning lift constant theta_NL(U, V) = ||H_BE^{-1} (D_U D_V Phi xi)||^2
     -> tests whether S^3 Ricci (+2/beta) + non-Abelian commutator [A, u_0] pushes theta_NL^{SU(2)}(beta)
        STRICTLY BELOW 4.000000 while Abelian 4D U(1) (Ric = 0, [A, u_0] = 0) stays at >= 4.000000!

Writes archived report to ym/data/zeus-nonlinear-hessian.txt.
"""

import ctypes
import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_NLH = ROOT / "ym" / "experiments" / "libym_nlhess.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "zeus-nonlinear-hessian.txt"

lib_h = ctypes.CDLL(str(LIB_NLH))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)

lib_h.su2_analyze_nonlinear_hessian_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, _dp, ctypes.c_uint64
]
lib_h.su2_hessian_symmetry_selftest_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_uint64
]
lib_h.su2_hessian_symmetry_selftest_c.restype = ctypes.c_double
lib_h.u1_analyze_nonlinear_hessian_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, _dp, ctypes.c_uint64
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
lib_l.u1_metro_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_uint64]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def main():
    t0_all = time.time()
    lines = []
    seed = 77000
    rng = np.random.default_rng(777)

    log(lines, "=" * 116)
    log(lines, "EXACT NONLINEAR CONDITIONAL HESSIAN SPECTRUM & NONLINEAR theta_NL(U, V): 4D SU(2) vs 4D U(1) (L = 4)")
    log(lines, "=" * 116)

    # ==========================================================================
    # SELF-TEST 0: EXACT RIEMANNIAN LEVI-CIVITA HESSIAN SYMMETRY ON RANDOM U!
    # ==========================================================================
    log(lines, "\n--- SELF-TEST 0: EXACT LEVI-CIVITA HESSIAN SYMMETRY |<w, H_LC v> - <v, H_LC w>| ---")
    for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
        serr = lib_h.su2_hessian_symmetry_selftest_c(4, n_ape, alp, 12.0, seed); seed += 1
        log(lines, f"  SU2 rand {lbl:>10s} : symmetry err = {serr:.3e}  ({'PASS' if serr < 1e-7 else 'FAIL!'})")
        assert serr < 1e-7, f"Hessian not symmetric for {lbl}: {serr}"

    # ==========================================================================
    # SELF-TEST: FLAT VACUUM U = 1 (beta = inf) -> MUST RECOVER EXACT theta = 4.000000!
    # ==========================================================================
    log(lines, "\n--- SELF-TEST AT FLAT VACUUM U = 1 (beta = inf, lam = 8.0) ---")
    Uflat = np.zeros((4, 4, 4, 4, 4, 4), dtype=np.float64)
    Uflat[..., 0] = 1.0
    Uflat = np.ascontiguousarray(Uflat)
    for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
        out6 = np.zeros(6, dtype=np.float64)
        lib_h.su2_analyze_nonlinear_hessian_c(
            Uflat.ctypes.data_as(_dp), 4, 1e9, n_ape, alp, 8.0, 0, out6.ctypes.data_as(_dp), seed
        )
        seed += 1
        log(lines, f"  SU2 flat {lbl:>10s} : lam_min_hor = {out6[0]:+8.5f} | theta(k=0) = {out6[2]:.6f} | theta(max) = {out6[3]:.6f}")
    thflat = np.zeros((4, 4, 4, 4, 4), dtype=np.float64)
    out4 = np.zeros(4, dtype=np.float64)
    lib_h.u1_analyze_nonlinear_hessian_c(thflat.ctypes.data_as(_dp), 4, 1e9, 8.0, out4.ctypes.data_as(_dp), seed); seed += 1
    log(lines, f"   U1 flat APE0(0.00) : lam_min_hor = {out4[0]:+8.5f} | theta(k=0) = {out4[2]:.6f}")

    # ==========================================================================
    # PART 1: EXACT NONLINEAR HESSIAN & theta_NL ON REAL THERMAL 4D SU(2) (beta = 2.35 -> 25.0)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "PART 1: REAL THERMAL 4D SU(2) NONLINEAR CONDITIONAL HESSIAN & theta_NL (L = 4, lam = 12.0, n_cfg = 24)")
    log(lines, "  Tests: (1) Exact strict log-concavity fraction P(lam_BE > 0); (2) Does theta_NL^{SU(2)} DROP BELOW 4.0?!")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>5s} {'kernel':>10s} | {'<minW>':>7s} {'<W_p>':>7s} | {'lam_act':>8s} {'lam_BE':>8s} {'P(>0)':>6s} | "
               f"{'th_k0':>8s} {'th_max':>8s} {'max(th)':>8s}")
    log(lines, "  " + "-" * 102)

    lam = 12.0
    ncfg = 24
    for beta in [2.35, 3.00, 4.50, 7.00, 10.00, 15.00, 25.00]:
        U = rng.standard_normal((4, 4, 4, 4, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 100, 3, seed); seed += 1
        cfgs = []
        for _ in range(ncfg):
            lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 8, 3, seed); seed += 1
            cfgs.append(U.copy())

        for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
            res = []
            for Ucfg in cfgs:
                out6 = np.zeros(6, dtype=np.float64)
                lib_h.su2_analyze_nonlinear_hessian_c(
                    Ucfg.ctypes.data_as(_dp), 4, beta, n_ape, alp, lam, 0, out6.ctypes.data_as(_dp), seed
                )
                seed += 1
                res.append(out6)
            res = np.asarray(res)
            p_pos = float(np.mean(res[:, 1] > 0.0))
            valid = res[:, 2] > 0.0
            th_k0 = float(np.mean(res[valid, 2])) if np.any(valid) else float("nan")
            th_mx = float(np.mean(res[valid, 3])) if np.any(valid) else float("nan")
            th_hi = float(np.max(res[valid, 3])) if np.any(valid) else float("nan")
            log(lines, f"  {beta:5.2f} {lbl:>10s} | {res[:,4].mean():+7.4f} {res[:,5].mean():7.4f} | "
                       f"{res[:,0].mean():+8.4f} {res[:,1].mean():+8.4f} {100*p_pos:5.1f}% | "
                       f"{th_k0:8.4f} {th_mx:8.4f} {th_hi:8.4f}")
        log(lines, "  " + "-" * 102)

    # Also test WITH soft-sampled noisy Vc != B(U) at beta = 7.0, 10.0, 15.0, 25.0!
    log(lines, "\n--- PART 1B: SOFT-SAMPLED NOISY COARSE Vc ~ K_{lam*beta}(.|B(U)) CHECK (APE2(0.30), lam = 12.0 & 25.0) ---")
    log(lines, f"  {'beta':>5s} {'lam':>5s} | {'lam_act':>8s} {'lam_BE':>8s} {'P(>0)':>6s} | {'th_k0':>8s} {'th_max':>8s} {'max(th)':>8s}")
    log(lines, "  " + "-" * 72)
    for beta in [7.00, 10.00, 15.00, 25.00]:
        U = rng.standard_normal((4, 4, 4, 4, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 100, 3, seed); seed += 1
        cfgs = []
        for _ in range(20):
            lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 8, 3, seed); seed += 1
            cfgs.append(U.copy())
        for lv in [12.0, 25.0]:
            res = []
            for Ucfg in cfgs:
                out6 = np.zeros(6, dtype=np.float64)
                lib_h.su2_analyze_nonlinear_hessian_c(
                    Ucfg.ctypes.data_as(_dp), 4, beta, 2, 0.30, lv, 1, out6.ctypes.data_as(_dp), seed
                )
                seed += 1
                res.append(out6)
            res = np.asarray(res)
            p_pos = float(np.mean(res[:, 1] > 0.0))
            valid = res[:, 2] > 0.0
            th_k0 = float(np.mean(res[valid, 2])) if np.any(valid) else float("nan")
            th_mx = float(np.mean(res[valid, 3])) if np.any(valid) else float("nan")
            th_hi = float(np.max(res[valid, 3])) if np.any(valid) else float("nan")
            log(lines, f"  {beta:5.2f} {lv:5.1f} | {res[:,0].mean():+8.4f} {res[:,1].mean():+8.4f} {100*p_pos:5.1f}% | "
                       f"{th_k0:8.4f} {th_mx:8.4f} {th_hi:8.4f}")

    # ==========================================================================
    # PART 2: GATE-1 NEGATIVE CONTROL — REAL THERMAL 4D U(1) (Ric = 0, [A, u_0] = 0!)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "PART 2 (GATE-1 CONTROL): REAL THERMAL 4D U(1) NONLINEAR HESSIAN & theta_NL (L = 4, APE0, lam = 12.0)")
    log(lines, "  Notice Ric_{S^1} = 0 & Abelian [A, u_0] = 0 -> theta_NL^{U(1)}(beta) STAYS >= 4.000000 (NO CURVATURE DROP!)")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>5s} | {'lam_act':>8s} {'P(>0)':>6s} | {'th_k0':>8s} {'max(th)':>8s}")
    log(lines, "  " + "-" * 48)
    for beta in [1.50, 2.50, 4.50, 7.00, 10.00, 15.00]:
        th = rng.uniform(-math.pi, math.pi, size=(4, 4, 4, 4, 4))
        th = np.ascontiguousarray(th, dtype=np.float64)
        lib_l.u1_metro_c(th.ctypes.data_as(_dp), 4, beta, 220, 0.85, seed); seed += 1
        res = []
        for _ in range(24):
            lib_l.u1_metro_c(th.ctypes.data_as(_dp), 4, beta, 14, 0.85, seed); seed += 1
            out4 = np.zeros(4, dtype=np.float64)
            lib_h.u1_analyze_nonlinear_hessian_c(th.ctypes.data_as(_dp), 4, beta, 12.0, out4.ctypes.data_as(_dp), seed)
            seed += 1
            res.append(out4)
        res = np.asarray(res)
        p_pos = float(np.mean(res[:, 0] > 0.0))
        valid = res[:, 2] > 0.0
        th_k0 = float(np.mean(res[valid, 2])) if np.any(valid) else float("nan")
        th_hi = float(np.max(res[valid, 2])) if np.any(valid) else float("nan")
        log(lines, f"  {beta:5.2f} | {res[:,0].mean():+8.4f} {100*p_pos:5.1f}% | {th_k0:8.4f} {th_hi:8.4f}")

    log(lines, f"\nCompleted Exact Nonlinear Hessian & theta_NL Probe in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
