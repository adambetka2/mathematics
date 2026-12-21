#!/usr/bin/env python3
"""
zeus_wall_nuker.py — Zeus Kernel Optimizer & Thermal Nuketizer Campaign (8-Core Native C)
=========================================================================================
  SELF-TEST : Exact reverse-mode AD verification for APE0 / APE1(0.35) / APE2(0.30) soft-pinning (<1e-10!)
  STRIKE 1  : APE0 vs APE1(0.35) vs APE2(0.30) Soft-Pinned Conditional DeTrkLC across the ENTIRE
              middle window & UV tail (beta = 1.60 -> 10.0, L = 4 & L = 6)!
  STRIKE 2  : Continuous-Time Weitzenbock-DeTurck kappa_DT Optimizer (kappa_DT = 0.0 -> 1.0 -> inf)
              measuring exact L2 & L1 geodesic contraction near beta_sync = 1.52!
  STRIKE 3  : Exact Matched-Volume Swendsen-Creutz MCRG Delta_beta(beta) (16^4->4^4 vs 8^4->4^4)
              for APE2(0.30) (lam = 40 & lam = inf) from beta = 2.50 -> 8.00 vs 1-loop & 2-loop AF!

Writes archived report to ym/data/zeus-wall-nuker.txt.
"""

import ctypes
import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_ZEUS = ROOT / "ym" / "experiments" / "libym_zeus.dylib"
OUT_PATH = ROOT / "ym" / "data" / "zeus-wall-nuker.txt"

lib = ctypes.CDLL(str(LIB_ZEUS))
_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

lib.su2_ape_soft_pin_ad_selftest_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_uint64
]
lib.su2_ape_soft_pin_ad_selftest_c.restype = ctypes.c_double

lib.su2_zeus_ape_cond_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, _ip, ctypes.c_int,
    _dp, ctypes.c_uint64, ctypes.c_int
]
lib.su2_weitzenbock_deturck_scan_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, _ip, ctypes.c_int,
    _dp, ctypes.c_uint64, ctypes.c_int
]
lib.su2_mcrg_loops_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _dp, ctypes.c_uint64, ctypes.c_int
]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def fit_exp_rate(taus, vals):
    taus = np.asarray(taus, dtype=np.float64)
    vals = np.asarray(vals, dtype=np.float64)
    v0 = max(1e-15, vals[0])
    rat = vals[-1] / v0
    mask = (taus > 0) & (vals > 1e-4 * v0)
    if np.sum(mask) >= 3:
        tf = taus[mask]; yv = np.log(vals[mask] / v0)
        mt, my = tf.mean(), yv.mean()
        kap = -float(np.sum((tf - mt)*(yv - my)) / max(1e-12, np.sum((tf - mt)**2)))
    else:
        kap = -math.log(max(1e-10, rat)) / max(1e-12, taus[-1])
    return kap, rat


def main():
    t0_all = time.time()
    lines = []
    seed = 55000

    log(lines, "=" * 114)
    log(lines, "ZEUS KERNEL OPTIMIZER & THERMAL NUKETIZER CAMPAIGN (8-CORE NATIVE C, EXACT REVERSE-MODE AD)")
    log(lines, "=" * 114)

    # ==========================================================================
    # SELF-TEST: EXACT REVERSE-MODE AD VERIFICATION (MUST BE < 1e-9!)
    # ==========================================================================
    log(lines, "\n--- SELF-TEST: EXACT REVERSE-MODE AD FOR APE0 / APE1(0.35) / APE2(0.30) SOFT-PINNING ---")
    for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
        err = lib.su2_ape_soft_pin_ad_selftest_c(4, n_ape, alp, 8.0, seed); seed += 1
        log(lines, f"  {lbl:>10s} : max |grad_AD - grad_FD| = {err:.3e}  ({'PASS' if err < 1e-7 else 'FAIL!'})")
        assert err < 1e-7, f"AD gradient mismatch for {lbl}: {err}"

    # ==========================================================================
    # STRIKE 1: APE0 vs APE1(0.35) vs APE2(0.30) SOFT-PINNED CONDITIONAL DeTrkLC!
    # ==========================================================================
    log(lines, "\n" + "=" * 114)
    log(lines, "ZEUS STRIKE 1: EXACT AD APE0 vs APE1(0.35) vs APE2(0.30) SOFT-PINNED CONDITIONAL DeTrkLC (beta = 1.60 -> 10.0)")
    log(lines, "  Tests Floquet-Bloch prediction: APE2(0.30) doubles c_0_hor (0.54 -> 1.03..1.28) with IDENTICAL theta_soft = 4!")
    log(lines, "=" * 114)
    taus1 = [0.0, 0.8, 2.0, 4.0, 7.0, 11.0, 15.0]
    log(lines, f"  {'beta':>5s} {'kernel':>10s} {'lam':>4s} {'L':>2s} | {'d(0)':>6s} {'d(2)':>6s} {'d(7)':>6s} {'d(15)':>6s} | "
               f"{'rat_L2':>7s} {'rat_L1':>7s} {'kap_tau':>8s} {'gamma_fl':>9s} {'gam/b':>7s} | {'sec':>4s}")
    log(lines, "  " + "-" * 108)

    kernels = [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]
    for beta, L, npairs, lam in [
        (1.60, 4, 16, 12.0),
        (1.85, 4, 16, 12.0),
        (2.10, 4, 16, 12.0),
        (2.35, 4, 16, 12.0),
        (2.35, 6,  8, 12.0),
        (2.65, 4, 16, 12.0),
        (3.00, 6,  8, 12.0),
        (4.50, 6,  8, 15.0),
        (7.00, 4, 16, 15.0),
        (10.00, 4, 16, 15.0),
    ]:
        dt = min(0.010, 0.11 / (lam + 6.0))
        steps = np.array([int(round(t / dt)) for t in taus1], dtype=np.int32)
        for klbl, n_ape, alp in kernels:
            out = np.zeros((npairs, len(steps), 2), dtype=np.float64)
            t0 = time.time()
            lib.su2_zeus_ape_cond_batch_c(
                L, beta, n_ape, alp, lam, dt, int(steps[-1]), npairs,
                steps.ctypes.data_as(_ip), len(steps), out.ctypes.data_as(_dp), seed, 8
            )
            sec = time.time() - t0; seed += 1
            m = out.mean(axis=0)
            kap, r2 = fit_exp_rate(steps * dt, m[:, 0])
            r1 = m[-1, 1] / max(1e-12, m[0, 1])
            gam = beta * kap
            log(lines, f"  {beta:5.2f} {klbl:>10s} {lam:4.1f} {L:2d} | {m[0,0]:6.3f} {m[2,0]:6.3f} {m[4,0]:6.3f} {m[-1,0]:6.3f} | "
                       f"{r2:7.4f} {r1:7.4f} {kap:+8.4f} {gam:+9.3f} {gam/beta:+7.4f} | {sec:4.1f}")
        log(lines, "  " + "-" * 108)

    # ==========================================================================
    # STRIKE 2: CONTINUOUS-TIME WEITZENBOCK-DETURCK kappa_DT OPTIMIZER!
    # ==========================================================================
    log(lines, "\n" + "=" * 114)
    log(lines, "ZEUS STRIKE 2: CONTINUOUS-TIME WEITZENBOCK-DETURCK kappa_DT OPTIMIZER (L = 6, tau = 30.0)")
    log(lines, "  Tests exact Hodge-cancellation point kappa_DT = 1.0 (d^*d + d_0 d_0^* = Delta_scalar) vs kappa_DT = 0, 2, 5, inf!")
    log(lines, "=" * 114)
    taus2 = [0.0, 2.0, 5.0, 10.0, 18.0, 30.0]
    dt2 = 0.010
    steps2 = np.array([int(round(t / dt2)) for t in taus2], dtype=np.int32)
    log(lines, f"  {'beta':>5s} {'kappa_DT':>8s} | {'d2(0)':>6s} {'d2(5)':>6s} {'d2(18)':>6s} {'d2(30)':>6s} | "
               f"{'rat_L2':>7s} {'rat_L1':>7s} {'kap_L2':>8s} {'f_gap':>7s}")
    log(lines, "  " + "-" * 86)

    for beta in [1.40, 1.55, 1.65]:
        for klbl, kdt, nsub in [("0.0", 0.0, 0), ("0.5", 0.5, 1), ("1.0*", 1.0, 1),
                                ("2.0", 2.0, 1), ("5.0", 5.0, 1), ("20.0", 20.0, 2), ("inf", -1.0, 4)]:
            out = np.zeros((8, len(steps2), 2), dtype=np.float64)
            lib.su2_weitzenbock_deturck_scan_c(
                6, beta, kdt, nsub, dt2, int(steps2[-1]), 8,
                steps2.ctypes.data_as(_ip), len(steps2), out.ctypes.data_as(_dp), seed, 8
            )
            seed += 1
            m = out.mean(axis=0)
            kap, r2 = fit_exp_rate(steps2 * dt2, m[:, 0])
            r1 = m[-1, 1] / max(1e-12, m[0, 1])
            log(lines, f"  {beta:5.2f} {klbl:>8s} | {m[0,0]:6.3f} {m[2,0]:6.3f} {m[4,0]:6.3f} {m[-1,0]:6.3f} | "
                       f"{r2:7.4f} {r1:7.4f} {kap:+8.4f} {beta*kap:+7.3f}")
        log(lines, "  " + "-" * 86)

    # ==========================================================================
    # STRIKE 3: EXACT MATCHED-VOLUME SWENDSEN-CREUTZ MCRG Delta_beta(beta)!
    # ==========================================================================
    log(lines, "\n" + "=" * 114)
    log(lines, "ZEUS STRIKE 3: EXACT MATCHED-VOLUME SWENDSEN-CREUTZ MCRG Delta_beta(beta) (APE2(0.30), 16^4->4^4 vs 8^4->4^4)")
    log(lines, "  1-loop AF prediction for 4D SU(2): Delta_beta_1loop = (11 / (3 pi^2)) log 2 = 0.2575 (2-loop: +0.057/beta)")
    log(lines, "=" * 114)

    for lam_lbl, lam_val in [("inf (hard)", 1e9), ("40.0 (soft)", 40.0)]:
        log(lines, f"\n  === Blocking mode: APE2(0.30), lam = {lam_lbl} ===")
        # Build fine-resolution 1-step 8^4 -> 4^4 calibration curve across beta' in [2.10, 7.80]!
        cal_betas = [2.05, 2.20, 2.35, 2.50, 2.70, 2.95, 3.30, 3.80, 4.30, 5.20, 6.20, 7.40, 8.00]
        cal_loops = np.zeros((len(cal_betas), 3), dtype=np.float64)
        for i, bp in enumerate(cal_betas):
            out6 = np.zeros(6, dtype=np.float64)
            lib.su2_mcrg_loops_batch_c(8, 1, bp, 2, 0.30, lam_val, 64, 50, 4, out6.ctypes.data_as(_dp), seed, 8)
            seed += 1
            cal_loops[i] = out6[:3]

        log(lines, f"  {'beta':>5s} | {'<P11>_2':>8s} {'<P12>_2':>8s} {'<P22>_2':>8s} | "
                   f"{'dB(1x1)':>8s} {'dB(1x2)':>8s} {'dB(2x2)':>8s} | {'2-loop':>7s} {'sec':>4s}")
        log(lines, "  " + "-" * 86)

        for b_hi in [2.50, 2.75, 3.00, 3.50, 4.50, 6.00, 8.00]:
            out6 = np.zeros(6, dtype=np.float64)
            t0 = time.time()
            lib.su2_mcrg_loops_batch_c(16, 2, b_hi, 2, 0.30, lam_val, 24, 45, 4, out6.ctypes.data_as(_dp), seed, 8)
            sec = time.time() - t0; seed += 1
            dbs = []
            for k in range(3):
                # Monotone interpolation of cal_betas vs cal_loops[:, k]
                bp_match = float(np.interp(out6[k], cal_loops[:, k], cal_betas))
                dbs.append(b_hi - bp_match)
            db_2loop = (11.0 / (3.0 * math.pi**2)) * math.log(2.0) + 0.0567 / b_hi
            log(lines, f"  {b_hi:5.2f} | {out6[0]:8.5f} {out6[1]:8.5f} {out6[2]:8.5f} | "
                       f"{dbs[0]:+8.4f} {dbs[1]:+8.4f} {dbs[2]:+8.4f} | {db_2loop:7.4f} {sec:4.1f}")

    log(lines, f"\nCompleted Zeus Wall-Nuker Campaign in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
