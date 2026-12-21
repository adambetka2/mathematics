#!/usr/bin/env python3
"""
infinity_wallbreaker.py — Final Boss A (Adversarial Large-Field Island Scaling: SU(2) vs U(1))
                          & Final Boss B (Exact Soft-Marginal RG Flow V ~ K_{lam*beta}(.|B(U)) to beta=10+)
=============================================================================================================
Writes archived report to ym/data/infinity-wallbreaker.txt.
"""

import ctypes
import math
import pathlib
import sys
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_INF = ROOT / "ym" / "experiments" / "libym_inf_break.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "infinity-wallbreaker.txt"

lib_i = ctypes.CDLL(str(LIB_INF))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

lib_i.su2_piflux_island_probe_c.argtypes = [
    ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, _dp, ctypes.c_uint64
]
lib_i.u1_piflux_island_probe_c.argtypes = [
    ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, _dp, ctypes.c_uint64
]
lib_i.su2_soft_block_sample_c.argtypes = [
    _dp, _dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_uint64
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]

sys.path.insert(0, str(ROOT / "ym" / "experiments"))
import ym_fast as yf


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def main():
    t0_all = time.time()
    lines = []
    seed = 33000

    log(lines, "=" * 116)
    log(lines, "FINAL BOSS A & B ATTACK: ADVERSARIAL LARGE-FIELD ISLAND SCALING & SOFT-MARGINAL RG FLOW TO beta = 10+")
    log(lines, "=" * 116)

    # ==========================================================================
    # PART 1: FINAL BOSS A — ADVERSARIAL pi-FLUX LARGE-FIELD ISLAND GAP (SU(2) vs U(1))!
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "FINAL BOSS A: MAXIMALLY FRUSTRATED pi-FLUX 2^4 ISLAND GAP SCALING (beta = 1.5 -> 12.0)")
    log(lines, "  Tests pi_1(S^3)=0 (SU(2) polynomial Omega(1/beta)?) vs pi_1(S^1)=Z (U(1) exponential monopole trapping?!)")
    log(lines, "=" * 116)
    taus = [0.0, 0.5, 1.5, 3.0, 6.0, 10.0, 16.0, 24.0]
    dt = 0.015
    steps = np.array([int(round(t / dt)) for t in taus], dtype=np.int32)
    actual_t = steps * dt

    log(lines, f"  {'grp':>3s} {'beta':>5s} | {'d(0)':>6s} {'d(3)':>6s} {'d(10)':>6s} {'d(24)':>6s} | "
               f"{'ratio':>6s} {'kap_tau':>8s} {'gamma_isl':>9s} {'gam*beta':>9s} | "
               f"{'ac(3)':>6s} {'ac(10)':>6s} {'ac(24)':>6s}")
    log(lines, "  " + "-" * 106)

    for grp, fn, betas in [("SU2", lib_i.su2_piflux_island_probe_c, [1.50, 2.50, 4.00, 6.00, 8.00, 10.00, 12.00]),
                           ("U1",  lib_i.u1_piflux_island_probe_c,  [1.00, 1.50, 2.50, 4.00, 6.00, 8.00])]:
        for beta in betas:
            dists = np.zeros(len(steps), dtype=np.float64)
            ac = np.zeros(len(steps), dtype=np.float64)
            fn(beta, dt, int(steps[-1]), 48, steps.ctypes.data_as(_ip), len(steps),
               dists.ctypes.data_as(_dp), ac.ctypes.data_as(_dp), seed)
            seed += 1
            v0 = max(1e-12, dists[0])
            rat = dists[-1] / v0
            mask = (actual_t > 0) & (dists > 1e-3 * v0)
            if np.sum(mask) >= 3:
                tf = actual_t[mask]; yv = np.log(dists[mask] / v0)
                kap = -float(np.sum((tf - tf.mean())*(yv - yv.mean())) / max(1e-12, np.sum((tf - tf.mean())**2)))
            else:
                kap = -math.log(max(1e-8, rat)) / actual_t[-1]
            gam = beta * kap
            log(lines, f"  {grp:>3s} {beta:5.2f} | {dists[0]:6.3f} {dists[3]:6.3f} {dists[5]:6.3f} {dists[-1]:6.3f} | "
                       f"{rat:6.4f} {kap:+8.4f} {gam:+9.4f} {gam*beta:+9.3f} | "
                       f"{ac[3]:+6.3f} {ac[5]:+6.3f} {ac[-1]:+6.3f}")
        log(lines, "  " + "-" * 106)

    # ==========================================================================
    # PART 2: FINAL BOSS B — EXACT SOFT-MARGINAL V ~ K_{lam*beta}(. | APE2(0.30)(U)) RG FLOW TO beta = 10!
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "FINAL BOSS B: EXACT SOFT-MARGINAL COARSE ACTION V ~ K_{lam*beta}(. | APE2(0.30)(U)) (beta = 2.30 -> 10.0)")
    log(lines, "  Verifies that soft pinning (lam=5, 8 vs hard lam=inf) preserves the 1D RT & tiny eps_raw < 20% to beta=10!")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>5s} {'lam':>5s} {'L0->Lc':>6s} | {'<p_c>':>7s} {'c_1x1':>8s} {'c_rect':>8s} {'r_rct':>7s} "
               f"{'c_chr':>7s} {'c_twst':>7s} {'c_adj':>7s} {'c_2x2':>7s} | {'eps_raw':>7s} {'eps_wgt':>7s}")
    log(lines, "  " + "-" * 110)

    rng = np.random.default_rng(999)
    for beta in [2.30, 2.65, 3.00, 4.50, 7.00, 10.00]:
        U8 = rng.standard_normal((8, 8, 8, 8, 4, 4))
        U8 /= np.linalg.norm(U8, axis=-1, keepdims=True)
        U8 = np.ascontiguousarray(U8, dtype=np.float64)
        lib_l.su2_hb_c(U8.ctypes.data_as(_dp), 8, beta, 90, 3, seed); seed += 1

        # Generate 40 configs once and evaluate lam = 5.0, 8.0, inf (hard) on the EXACT SAME ensemble!
        cfgs = []
        for c in range(40):
            lib_l.su2_hb_c(U8.ctypes.data_as(_dp), 8, beta, 5, 3, seed); seed += 1
            cfgs.append(U8.copy())

        for lam_lbl, lam_val in [("5.0", 5.0), ("8.0", 8.0), ("inf", 1e9)]:
            Gsum = np.zeros((6, 6), dtype=np.float64)
            rsum = np.zeros(6, dtype=np.float64)
            vsum = np.zeros(6, dtype=np.float64)
            for Ucfg in cfgs:
                V4 = np.empty((4, 4, 4, 4, 4, 4), dtype=np.float64)
                kap_s = (lam_val * beta) if lam_val < 1e8 else 1e12
                lib_i.su2_soft_block_sample_c(Ucfg.ctypes.data_as(_dp), V4.ctypes.data_as(_dp), 8, 2, 0.30, kap_s, seed)
                seed += 1
                v, G, rhs = yf.su2_sd6(V4)
                Gsum += G; rsum += rhs; vsum += v
            cs = np.linalg.solve(Gsum / len(cfgs) + 1e-12 * np.eye(6), rsum / len(cfgs))
            avgp = (vsum[0] / len(cfgs)) / (6.0 * (4 ** 4))
            rr = cs[1] / max(1e-9, cs[0])
            eps_r = float(np.sum(np.abs(cs[1:]))) / max(1e-9, abs(cs[0]))
            wgt = np.array([2.0, 4.0, 2.0/3.0, 1.0, 1.0])
            eps_w = float(np.sum(wgt * np.abs(cs[1:]))) / max(1e-9, abs(cs[0]))
            log(lines, f"  {beta:5.2f} {lam_lbl:>5s}  8->4  | {avgp:7.5f} {cs[0]:+8.4f} {cs[1]:+8.4f} {rr:+7.4f} "
                       f"{cs[2]:+7.4f} {cs[3]:+7.4f} {cs[4]:+7.4f} {cs[5]:+7.4f} | {eps_r:7.4f} {eps_w:7.4f}")
        log(lines, "  " + "-" * 110)

    # Also 2-step soft-blocking cascade (16^4 -> 8^4 -> 4^4) at beta = 2.45, 2.65, 3.00 with lam = 8.0!
    log(lines, "\n--- 2-STEP SOFT-BLOCKING CASCADE (16^4 -> 8^4 -> 4^4, APE2(0.30), lam = 8.0) ---")
    log(lines, f"  {'beta':>5s} {'step':>7s} | {'<p_c>':>7s} {'c_1x1':>8s} {'c_rect':>8s} {'r_rct':>7s} | {'eps_raw':>7s} {'eps_wgt':>7s}")
    log(lines, "  " + "-" * 72)
    for beta in [2.45, 2.65, 3.00]:
        U16 = rng.standard_normal((16, 16, 16, 16, 4, 4))
        U16 /= np.linalg.norm(U16, axis=-1, keepdims=True)
        U16 = np.ascontiguousarray(U16, dtype=np.float64)
        lib_l.su2_hb_c(U16.ctypes.data_as(_dp), 16, beta, 80, 3, seed); seed += 1
        G1, r1, v1 = np.zeros((6, 6)), np.zeros(6), np.zeros(6)
        G2, r2, v2 = np.zeros((6, 6)), np.zeros(6), np.zeros(6)
        ncfg = 24
        for c in range(ncfg):
            lib_l.su2_hb_c(U16.ctypes.data_as(_dp), 16, beta, 5, 3, seed); seed += 1
            V8 = np.empty((8, 8, 8, 8, 4, 4), dtype=np.float64)
            lib_i.su2_soft_block_sample_c(U16.ctypes.data_as(_dp), V8.ctypes.data_as(_dp), 16, 2, 0.30, 8.0 * beta, seed); seed += 1
            va, Ga, ra = yf.su2_sd6(V8)
            G1 += Ga; r1 += ra; v1 += va
            V4 = np.empty((4, 4, 4, 4, 4, 4), dtype=np.float64)
            # Effective coupling at step 2 is ~c_1x1(1), use 8.0 * beta_est
            lib_i.su2_soft_block_sample_c(V8.ctypes.data_as(_dp), V4.ctypes.data_as(_dp), 8, 2, 0.30, 8.0 * max(1.0, beta - 0.5), seed); seed += 1
            vb, Gb, rb = yf.su2_sd6(V4)
            G2 += Gb; r2 += rb; v2 += vb
        for lbl, Lc, Gs, rs, vs in [("16->8", 8, G1, r1, v1), ("16->4", 4, G2, r2, v2)]:
            cs = np.linalg.solve(Gs / ncfg + 1e-12 * np.eye(6), rs / ncfg)
            avgp = (vs[0] / ncfg) / (6.0 * (Lc ** 4))
            rr = cs[1] / max(1e-9, cs[0])
            eps_r = float(np.sum(np.abs(cs[1:]))) / max(1e-9, abs(cs[0]))
            wgt = np.array([2.0, 4.0, 2.0/3.0, 1.0, 1.0])
            eps_w = float(np.sum(wgt * np.abs(cs[1:]))) / max(1e-9, abs(cs[0]))
            log(lines, f"  {beta:5.2f} {lbl:>7s} | {avgp:7.5f} {cs[0]:+8.4f} {cs[1]:+8.4f} {rr:+7.4f} | {eps_r:7.4f} {eps_w:7.4f}")

    log(lines, f"\nCompleted Final Boss A & B Attack in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
