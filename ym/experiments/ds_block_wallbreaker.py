#!/usr/bin/env python3
"""
ds_block_wallbreaker.py — Bottleneck Assault #2: Gauge-Orbit Dobrushin-Shlosman (alpha_b(beta) < 1)
                          & Full-Torus Overlapping b^4-Block SchwarzLC Coupling!
====================================================================================================
Tests whether finite b^4-block Dobrushin-Shlosman contraction (b = 2, 3, 4) + overlapping SchwarzLC
shatters the single-link DeTrkLC chaos wall (beta = 1.52) and pushes the rigorous mass-gap threshold
beta_low(b) straight into the 4D SU(2) scaling window (beta = 2.0 .. 2.8+), while failing cleanly on
4D U(1) Coulomb photons!

Writes archived report to ym/data/ds-block-wallbreaker.txt.
"""

import ctypes
import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_PATH = ROOT / "ym" / "experiments" / "libym_ds_block.dylib"
OUT_PATH = ROOT / "ym" / "data" / "ds-block-wallbreaker.txt"

lib = ctypes.CDLL(str(LIB_PATH))
_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

lib.su2_ds_block_alpha_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, _dp, ctypes.c_uint64, ctypes.c_int
]
lib.u1_ds_block_alpha_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, _dp, ctypes.c_uint64, ctypes.c_int
]
lib.su2_schwarz_lc_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, _ip, ctypes.c_int,
    _dp, ctypes.c_uint64, ctypes.c_int
]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def main():
    t0_all = time.time()
    lines = []
    seed = 12000

    log(lines, "=" * 116)
    log(lines, "BOTTLENECK ASSAULT #2: GAUGE-ORBIT DOBRUSHIN-SHLOSMAN (alpha_b < 1) & OVERLAPPING b^4-BLOCK SchwarzLC")
    log(lines, "=" * 116)

    # ==========================================================================
    # EXPERIMENT DS-1A: FULL NONLINEAR DOBRUSHIN-SHLOSMAN BLOCK CONTRACTION alpha_b(beta)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE DS-1A: NONLINEAR GAUGE-ORBIT DOBRUSHIN-SHLOSMAN CONTRACTION alpha_b(beta) = d_center / d_bdry")
    log(lines, "  Condition alpha_b(beta) < 1 on a finite b^4 block => UNCONDITIONAL infinite-volume mass gap at beta!")
    log(lines, "=" * 116)
    log(lines, f"  {'grp':>3s} {'beta':>5s} {'b':>2s} {'L':>2s} | {'a_lnk_all':>9s} {'a_lnk_ctr':>9s} {'+/-':>5s} | "
               f"{'a_plq_all':>9s} {'a_plq_ctr':>9s} {'+/-':>5s} | {'d_bdry':>6s} {'d_ctr':>6s} | {'sec':>4s}")
    log(lines, "  " + "-" * 104)

    for beta in [1.40, 1.75, 2.00, 2.30, 2.50, 2.80]:
        for b, L, ns in [(2, 4, 24), (3, 6, 16), (4, 6, 16)]:
            out = np.zeros((ns, 6), dtype=np.float64)
            t0 = time.time()
            lib.su2_ds_block_alpha_c(L, b, beta, 0, 0.02, 450, ns, out.ctypes.data_as(_dp), seed, 8)
            sec = time.time() - t0
            seed += 1
            m = out.mean(axis=0)
            se = out.std(axis=0, ddof=1) / math.sqrt(ns)
            log(lines, f"  SU2 {beta:5.2f} {b:2d} {L:2d} | {m[0]:9.4f} {m[1]:9.4f} {se[1]:5.3f} | "
                       f"{m[2]:9.4f} {m[3]:9.4f} {se[3]:5.3f} | {m[4]:6.3f} {m[5]:6.3f} | {sec:4.1f}")
        log(lines, "  " + "-" * 104)

    for beta in [0.60, 1.02, 1.15, 1.35]:
        for b, L, ns in [(2, 4, 24), (3, 6, 16), (4, 6, 16)]:
            out = np.zeros((ns, 6), dtype=np.float64)
            t0 = time.time()
            lib.u1_ds_block_alpha_c(L, b, beta, 0, 0.02, 450, ns, out.ctypes.data_as(_dp), seed, 8)
            sec = time.time() - t0
            seed += 1
            m = out.mean(axis=0)
            se = out.std(axis=0, ddof=1) / math.sqrt(ns)
            log(lines, f"   U1 {beta:5.2f} {b:2d} {L:2d} | {m[0]:9.4f} {m[1]:9.4f} {se[1]:5.3f} | "
                       f"{m[2]:9.4f} {m[3]:9.4f} {se[3]:5.3f} | {m[4]:6.3f} {m[5]:6.3f} | {sec:4.1f}")
        log(lines, "  " + "-" * 104)

    # ==========================================================================
    # EXPERIMENT DS-1B: LINEARIZED BOUNDARY-PERTURBATION SENSITIVITY (mode_pert=1)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE DS-1B: LINEARIZED BOUNDARY-TO-CENTER SENSITIVITY (Start V=U inside, perturb ONLY boundary!)")
    log(lines, "  Measures exact boundary influence propagation to center of b=2,3,4 cube (SU(2) vs U(1))!")
    log(lines, "=" * 116)
    log(lines, f"  {'grp':>3s} {'beta':>5s} {'b':>2s} {'L':>2s} | {'a_lnk_all':>9s} {'a_lnk_ctr':>9s} {'+/-':>5s} | "
               f"{'a_plq_all':>9s} {'a_plq_ctr':>9s} {'+/-':>5s} | {'d_bdry':>6s} {'d_ctr':>6s}")
    log(lines, "  " + "-" * 98)

    for grp, fn, b_list in [("SU2", lib.su2_ds_block_alpha_c, [1.40, 1.75, 2.00, 2.30, 2.50, 2.80]),
                            ("U1",  lib.u1_ds_block_alpha_c,  [0.60, 1.02, 1.15, 1.35])]:
        for beta in b_list:
            for b, L, ns in [(2, 4, 24), (3, 6, 16), (4, 6, 16)]:
                out = np.zeros((ns, 6), dtype=np.float64)
                fn(L, b, beta, 1, 0.02, 450, ns, out.ctypes.data_as(_dp), seed, 8)
                seed += 1
                m = out.mean(axis=0)
                se = out.std(axis=0, ddof=1) / math.sqrt(ns)
                log(lines, f"  {grp:>3s} {beta:5.2f} {b:2d} {L:2d} | {m[0]:9.4f} {m[1]:9.4f} {se[1]:5.3f} | "
                           f"{m[2]:9.4f} {m[3]:9.4f} {se[3]:5.3f} | {m[4]:6.3f} {m[5]:6.3f}")
        log(lines, "  " + "-" * 98)

    # ==========================================================================
    # EXPERIMENT DS-2: FULL-TORUS OVERLAPPING b^4-BLOCK SchwarzLC COUPLING!
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE DS-2: FULL-TORUS OVERLAPPING b^4-BLOCK SchwarzLC COUPLING ON 4D SU(2) (L=6, 8)!")
    log(lines, "  Compare directly against single-link DeTrkLC wall (which stalled at d*=0.11 at 1.60, 0.26 at 1.75, 0.36 at 2.05)!")
    log(lines, "  Can SchwarzLC (b=2, 3, 4) QUENCH LOCAL CHAOS and drive d(U, V) -> 0.0000 PAST beta = 1.60, 1.80, 2.00, 2.30?!")
    log(lines, "=" * 116)
    chk_rd = np.array([0, 5, 15, 30, 50, 80], dtype=np.int32)
    log(lines, f"  {'beta':>5s} {'b':>2s} {'L':>2s} {'spr':>3s} | {'d(0)':>6s} {'d(15)':>6s} {'d(30)':>6s} {'d(50)':>6s} {'d(80)':>6s} | "
               f"{'ratio':>7s} {'flw_r':>7s} {'plq_r':>7s} | {'sec':>5s}")
    log(lines, "  " + "-" * 96)

    for beta in [1.60, 1.75, 1.90, 2.05, 2.20, 2.35, 2.50]:
        for b, L, spr, npairs in [(2, 6, 60, 8), (3, 6, 80, 8), (4, 8, 90, 8)]:
            if b == 4 and beta in (1.90, 2.20):
                continue
            out = np.zeros((npairs, len(chk_rd), 3), dtype=np.float64)
            t0 = time.time()
            lib.su2_schwarz_lc_batch_c(
                L, b, beta, 0.02, int(chk_rd[-1]), spr, npairs,
                chk_rd.ctypes.data_as(_ip), len(chk_rd), out.ctypes.data_as(_dp), seed, 8
            )
            sec = time.time() - t0
            seed += 1
            m = out.mean(axis=0)
            rat = m[-1, 0] / max(1e-12, m[0, 0])
            flw = m[-1, 1] / max(1e-12, m[0, 1])
            plq = m[-1, 2] / max(1e-12, m[0, 2])
            log(lines, f"  {beta:5.2f} {b:2d} {L:2d} {spr:3d} | {m[0,0]:6.3f} {m[2,0]:6.3f} {m[3,0]:6.3f} {m[4,0]:6.3f} {m[-1,0]:6.3f} | "
                       f"{rat:7.4f} {flw:7.4f} {plq:7.4f} | {sec:5.1f}")
        log(lines, "  " + "-" * 96)

    log(lines, f"\nCompleted Bottleneck Assault #2 in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
