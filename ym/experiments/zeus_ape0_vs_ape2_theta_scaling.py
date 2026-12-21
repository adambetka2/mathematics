#!/usr/bin/env python3
"""
zeus_ape0_vs_ape2_theta_scaling.py — Diagnoses the exact source of (theta_BE - 4) = O(1/beta):
  Compares APE0 (Straight 2-link, ZERO 1/r_APE normalization!) vs APE1(0.35) vs APE2(0.30)
  at beta = 15, 25, 50 using exact 100% gauge-invariant power iteration (n_pow = 14)!
"""

import ctypes
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_NLH = ROOT / "ym" / "experiments" / "libym_nlhess.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"

lib_h = ctypes.CDLL(str(LIB_NLH))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)

lib_h.su2_true_theta_power_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, _dp, ctypes.c_uint64
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]


def main():
    t0 = time.time()
    seed = 91000
    rng = np.random.default_rng(911)
    print("=" * 102)
    print("DIAGNOSTIC: APE0 (NO 1/r_APE!) vs APE1(0.35) vs APE2(0.30) EXACT WORST-CASE theta_NL (beta=15,25,50)")
    print("=" * 102)
    print(f"  {'beta':>5s} {'kernel':>10s} | {'lam_act':>8s} {'lam_BE':>8s} | {'th(Ric=0)':>10s} {'th(BE)':>10s} | {'(thBE-4)*b':>10s}")
    print("  " + "-" * 80)

    for beta in [15.0, 25.0, 50.0]:
        U = rng.standard_normal((4, 4, 4, 4, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 90, 3, seed); seed += 1
        cfgs = []
        for _ in range(4):
            lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 8, 3, seed); seed += 1
            cfgs.append(U.copy())
        for lbl, n_ape, alp in [("APE0(0.00)", 0, 0.00), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
            res = []
            for Ucfg in cfgs:
                out4 = np.zeros(4, dtype=np.float64)
                lib_h.su2_true_theta_power_c(
                    Ucfg.ctypes.data_as(_dp), 4, beta, n_ape, alp, 12.0, 0, 14, out4.ctypes.data_as(_dp), seed
                )
                seed += 1
                res.append(out4)
            res = np.asarray(res)
            m0 = float(np.mean(res[:, 0])); m1 = float(np.mean(res[:, 1]))
            print(f"  {beta:5.1f} {lbl:>10s} | {res[:,2].mean():+8.4f} {res[:,3].mean():+8.4f} | "
                  f"{m0:10.5f} {m1:10.5f} | {(m1 - 4.0)*beta:+10.3f}", flush=True)
        print("  " + "-" * 80)
    print(f"Done in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
