#!/usr/bin/env python3
"""
hb_chaos_killer_attack.py — Bottleneck Assault #1: Can Chaos-Proof Exact Maximal & Toponogov
                            Heat-Bath Coupling Shatter the beta = 1.52 Wall?!
=============================================================================================
Tests 5 ZERO-TIMESTEP-ERROR, ZERO-CHAOS coupled Heat-Bath algorithms on 4D SU(2) vs 4D U(1):
  Mode 0: BareMaxHB    (Exact Thorisson Maximal Heat-Bath WITHOUT gauge alignment — Dobrushin baseline)
  Mode 1: DeTrkHB_Max  (Exact Thorisson Maximal Heat-Bath + continuous O(E) DeTurck alignment!)
  Mode 2: DeTrkHB_Topo (Exact Spherical Toponogov S^3 Parallel-Transport HB + O(E) DeTurck!)
  Mode 3: LandHB_Topo  (Exact Toponogov S^3 HB + full over-relaxed Landau alignment per direction!)
  Mode 4: LandHB_Max   (Exact Maximal HB + full over-relaxed Landau alignment per direction!)

Phase 1: Mode showdown at L=4 across beta = 1.00, 1.40, 1.60, 1.80, 2.00, 2.20, 2.35, 2.60!
Phase 2: Multi-volume finite-size scaling (L = 4, 6, 8) of the winning mode(s) across the highest
         beta where coalescence occurs, vs 4D U(1) negative controls (0.60, 1.02, 1.25)!

Writes archived report to ym/data/hb-chaos-killer-attack.txt.
"""

import ctypes
import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_PATH = ROOT / "ym" / "experiments" / "libym_hb_couple.dylib"
OUT_PATH = ROOT / "ym" / "data" / "hb-chaos-killer-attack.txt"

lib = ctypes.CDLL(str(LIB_PATH))
_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

lib.su2_hb_couple_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, ctypes.c_uint64, ctypes.c_int
]
lib.u1_hb_couple_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, ctypes.c_uint64, ctypes.c_int
]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def fit_sweep_rate(sweeps, vals):
    sweeps = np.asarray(sweeps, dtype=np.float64)
    vals = np.asarray(vals, dtype=np.float64)
    v0 = max(1e-15, vals[0])
    rat = vals[-1] / v0
    mask = (sweeps > 0) & (vals > 1e-4 * v0)
    if np.sum(mask) >= 3:
        tf = sweeps[mask]; yf = np.log(vals[mask] / v0)
        mt, my = tf.mean(), yf.mean()
        kap = -float(np.sum((tf - mt)*(yf - my)) / max(1e-12, np.sum((tf - mt)**2)))
    else:
        kap = -math.log(max(1e-10, rat)) / max(1.0, sweeps[-1])
    return kap, rat


def main():
    t0_all = time.time()
    lines = []
    seed = 9000
    mode_names = {
        0: "BareMaxHB",
        1: "DeTrk_Max",
        2: "DeTrk_Top",
        3: "Land_Top",
        4: "Land_Max",
    }

    log(lines, "=" * 112)
    log(lines, "BOTTLENECK ASSAULT #1: CHAOS-PROOF MAXIMAL & TOPONOGOV HEAT-BATH COUPLING (4D SU(2) vs 4D U(1))")
    log(lines, "=" * 112)

    # PHASE 1: Showdown on L=4 (120 sweeps, 16 pairs, 8-core native pthreads!)
    chk1 = np.array([0, 5, 15, 30, 60, 120], dtype=np.int32)
    log(lines, "\n--- PHASE 1: 5-MODE HEAT-BATH SHOWDOWN ON 4D SU(2) (L=4, 120 sweeps, 16 pairs) ---")
    log(lines, f"  {'beta':>5s} {'mode':>10s} | {'d(0)':>6s} {'d(15)':>6s} {'d(60)':>6s} {'d(120)':>6s} | "
               f"{'ratio':>7s} {'plq_r':>7s} {'%eq120':>6s} {'kap_sw':>8s} | {'ms':>5s}")
    log(lines, "  " + "-" * 96)

    for beta in [1.00, 1.40, 1.60, 1.80, 2.00, 2.20, 2.35, 2.60]:
        for mode in [0, 1, 2, 3, 4]:
            out = np.zeros((16, len(chk1), 3), dtype=np.float64)
            t0 = time.time()
            lib.su2_hb_couple_batch_c(
                4, beta, mode, int(chk1[-1]), 16,
                chk1.ctypes.data_as(_ip), len(chk1), out.ctypes.data_as(_dp), seed, 8
            )
            ms = (time.time() - t0) * 1000.0
            seed += 1
            m = out.mean(axis=0)
            kap, rat = fit_sweep_rate(chk1, m[:, 0])
            pr = m[-1, 1] / max(1e-12, m[0, 1])
            log(lines, f"  {beta:5.2f} {mode_names[mode]:>10s} | {m[0,0]:6.3f} {m[2,0]:6.3f} {m[4,0]:6.3f} {m[-1,0]:6.3f} | "
                       f"{rat:7.4f} {pr:7.4f} {m[-1,2]*100:6.1f} {kap:+8.4f} | {ms:5.0f}")
        log(lines, "  " + "-" * 96)

    # PHASE 2: Finite-Size Scaling (L=4, 6, 8) of BOTH DeTrk_Top (mode=2) & Land_Top (mode=3) & Land_Max (mode=4)
    # on 4D SU(2) vs 4D U(1) negative controls!
    chk2 = np.array([0, 10, 30, 60, 120, 200], dtype=np.int32)
    log(lines, "\n--- PHASE 2: FINITE-SIZE SCALING (L = 4, 6, 8; 200 sweeps) — 4D SU(2) vs 4D U(1) ---")
    log(lines, f"  {'grp':>3s} {'beta':>5s} {'mode':>10s} {'L':>2s} | {'d(0)':>6s} {'d(30)':>6s} {'d(120)':>6s} {'d(200)':>6s} | "
               f"{'ratio':>7s} {'plq_r':>7s} {'%eq200':>6s} {'kap_sw':>8s} | {'sec':>5s}")
    log(lines, "  " + "-" * 104)

    for beta in [1.40, 1.60, 1.80, 2.00, 2.20, 2.35]:
        for mode in [2, 3, 4]:
            for L, npairs in [(4, 16), (6, 8), (8, 8)]:
                if mode == 4 and L == 8 and beta > 2.00:
                    continue
                out = np.zeros((npairs, len(chk2), 3), dtype=np.float64)
                t0 = time.time()
                lib.su2_hb_couple_batch_c(
                    L, beta, mode, int(chk2[-1]), npairs,
                    chk2.ctypes.data_as(_ip), len(chk2), out.ctypes.data_as(_dp), seed, 8
                )
                sec = time.time() - t0
                seed += 1
                m = out.mean(axis=0)
                kap, rat = fit_sweep_rate(chk2, m[:, 0])
                pr = m[-1, 1] / max(1e-12, m[0, 1])
                log(lines, f"  SU2 {beta:5.2f} {mode_names[mode]:>10s} {L:2d} | {m[0,0]:6.3f} {m[2,0]:6.3f} {m[4,0]:6.3f} {m[-1,0]:6.3f} | "
                           f"{rat:7.4f} {pr:7.4f} {m[-1,2]*100:6.1f} {kap:+8.4f} | {sec:5.1f}")
        log(lines, "  " + "-" * 104)

    for beta in [0.60, 1.02, 1.25]:
        for mode in [2, 3, 4]:
            for L, npairs in [(4, 16), (6, 8), (8, 8)]:
                out = np.zeros((npairs, len(chk2), 3), dtype=np.float64)
                t0 = time.time()
                lib.u1_hb_couple_batch_c(
                    L, beta, mode, int(chk2[-1]), npairs,
                    chk2.ctypes.data_as(_ip), len(chk2), out.ctypes.data_as(_dp), seed, 8
                )
                sec = time.time() - t0
                seed += 1
                m = out.mean(axis=0)
                kap, rat = fit_sweep_rate(chk2, m[:, 0])
                pr = m[-1, 1] / max(1e-12, m[0, 1])
                log(lines, f"   U1 {beta:5.2f} {mode_names[mode]:>10s} {L:2d} | {m[0,0]:6.3f} {m[2,0]:6.3f} {m[4,0]:6.3f} {m[-1,0]:6.3f} | "
                           f"{rat:7.4f} {pr:7.4f} {m[-1,2]*100:6.1f} {kap:+8.4f} | {sec:5.1f}")
        log(lines, "  " + "-" * 104)

    log(lines, f"\nCompleted Bottleneck Assault #1 in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
