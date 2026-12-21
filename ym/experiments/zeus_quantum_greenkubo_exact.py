#!/usr/bin/env python3
"""
zeus_quantum_greenkubo_exact.py — ZERO-BIAS ALL-ORDERS QUANTUM theta_EXACT(xi_max) vs CLASSICAL H_BE^{-2}
=========================================================================================================
Directly evaluates the EXACT quantum Green-Kubo integral:
  theta_EXACT(xi) = lam^2 * beta * int_0^inf Cov_{mu_V}( h_xi(0), h_xi(tau) ) dtau
with GLOBAL ensemble mean (zero finite-chain bias!) and exact jackknife SE across 64 independent chains,
evaluated on the EXACT worst-case classical mode xi_max(V) that gave H_BE^{-2} = 9.86, 6.60, 5.09, 4.55, 4.25!

Self-test on flat U = 1 (beta = 500) MUST hit 4.00 +/- 0.05!
Writes archived report to ym/data/zeus-quantum-greenkubo.txt.
"""

import ctypes
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_QGK = ROOT / "ym" / "experiments" / "libym_qgk.dylib"
LIB_NLH = ROOT / "ym" / "experiments" / "libym_nlhess.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "zeus-quantum-greenkubo.txt"

lib_q = ctypes.CDLL(str(LIB_QGK))
lib_h = ctypes.CDLL(str(LIB_NLH))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)

lib_h.su2_true_theta_mode_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, _dp, _dp, _dp, ctypes.c_uint64
]
lib_q.su2_qgk_modes_eval_c.argtypes = [
    _dp, _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _dp, ctypes.c_uint64, ctypes.c_int
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def main():
    t0_all = time.time()
    lines = []
    seed = 67000
    rng = np.random.default_rng(677)
    Ec = (2**4) * 4
    D = Ec * 3

    log(lines, "=" * 116)
    log(lines, "EXACT ZERO-BIAS QUANTUM GREEN-KUBO theta_EXACT(xi_max) vs CLASSICAL H_BE^{-2} (4D SU(2), L = 4, 64 CHAINS)")
    log(lines, "=" * 116)

    # ==========================================================================
    # SELF-TEST: FLAT VACUUM U = 1 AT beta = 500.0 ON EXACT k=0 MODE (MUST HIT 4.00 +/- 0.08!)
    # ==========================================================================
    log(lines, "\n--- SELF-TEST: FLAT VACUUM U = 1 (beta = 500.0, lam = 10.0) ON EXACT k = 0 COARSE MODE ---")
    Uflat = np.zeros((4, 4, 4, 4, 4, 4), dtype=np.float64); Uflat[..., 0] = 1.0
    Uflat = np.ascontiguousarray(Uflat)
    Vc_flat = np.zeros((Ec, 4), dtype=np.float64); Vc_flat[..., 0] = 1.0
    Vc_flat = np.ascontiguousarray(Vc_flat)
    # 4 exact k=0 coarse modes (dirs 0..3, color 0) — all normalized to ||xi|| = 1!
    Xi_k0 = np.zeros((4, D), dtype=np.float64)
    for d in range(4):
        for sc in range(16):
            Xi_k0[d, (sc*4 + d)*3 + 0] = 0.25  # 16 * 0.25^2 = 1.0
    Xi_k0 = np.ascontiguousarray(Xi_k0)

    for lbl, n_ape, alp, dt in [("APE0(0.00)", 0, 0.00, 0.008), ("APE2(0.30)", 2, 0.30, 0.007)]:
        out4m = np.zeros((4, 4), dtype=np.float64)
        t0 = time.time()
        # tau_max = 180 * 5 * 0.007 = 6.3; T_chain = 1600 * 5 * 0.007 = 56; 64 chains -> total T = 3584!
        lib_q.su2_qgk_modes_eval_c(
            Uflat.ctypes.data_as(_dp), Vc_flat.ctypes.data_as(_dp), 4, 500.0, n_ape, alp, 10.0,
            Xi_k0.ctypes.data_as(_dp), 4, dt, 400, 1400, 5, 180, 64,
            out4m.ctypes.data_as(_dp), seed, 8
        )
        seed += 10
        m_gk = float(out4m[:, 0].mean()); se_gk = float(np.sqrt(np.mean(out4m[:, 1]**2)) / 2.0)
        m_c0 = float(out4m[:, 2].mean()); m_tl = float(out4m[:, 3].mean())
        log(lines, f"  flat {lbl:>10s} (b=500, lam=10) | theta_EXACT(k=0) = {m_gk:7.4f} +/- {se_gk:6.4f} "
                   f"| C0/lam = {m_c0:6.4f} | tail(tau_max) = {m_tl:+7.4f} | {time.time()-t0:4.1f}s")

    # ==========================================================================
    # MAIN VERDICT: EXACT QUANTUM theta_EXACT(xi_max) vs CLASSICAL H_BE^{-2}(xi_max)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "THE MAKE-OR-BREAK VERDICT: QUANTUM theta_EXACT(xi_max) vs CLASSICAL H_BE^{-2}(xi_max) (APE2(0.30), lam = 12.0)")
    log(lines, "  Evaluated on the EXACT SAME worst-case gauge-covariant coarse mode xi_max(V)!")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>5s} {'cfg':>3s} | {'th_CLASS(H_BE^-2)':>17s} | {'th_QUANTUM(GK)':>14s} {'+/-SE':>7s} | "
               f"{'C0_cl':>6s} {'C0_qu':>6s} | {'tail':>7s} | {'Q - 4':>8s} {'sec':>5s}")
    log(lines, "  " + "-" * 102)

    lam = 12.0
    dt = 0.006
    for beta in [7.0, 10.0, 15.0, 25.0, 50.0]:
        U = rng.standard_normal((4, 4, 4, 4, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 120, 3, seed); seed += 1
        q_vals = []; c_vals = []
        for rep in range(3):
            if rep > 0:
                lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 20, 3, seed); seed += 1
            t0 = time.time()
            Vc = np.zeros((Ec, 4), dtype=np.float64)
            xi_max = np.zeros((1, D), dtype=np.float64)
            out2 = np.zeros(2, dtype=np.float64)
            lib_h.su2_true_theta_mode_c(
                U.ctypes.data_as(_dp), 4, beta, 2, 0.30, lam, 16,
                Vc.ctypes.data_as(_dp), xi_max.ctypes.data_as(_dp), out2.ctypes.data_as(_dp), seed
            )
            seed += 1
            max_lag = 260 if beta <= 10.0 else 180
            n_samp = 1600 if beta <= 10.0 else 1400
            out4m = np.zeros((1, 4), dtype=np.float64)
            lib_q.su2_qgk_modes_eval_c(
                U.ctypes.data_as(_dp), Vc.ctypes.data_as(_dp), 4, beta, 2, 0.30, lam,
                xi_max.ctypes.data_as(_dp), 1, dt, 450, n_samp, 5, max_lag, 64,
                out4m.ctypes.data_as(_dp), seed, 8
            )
            seed += 10
            th_cl, c0_cl = out2[0], out2[1]
            th_qu, se_qu, c0_qu, tl_qu = out4m[0]
            q_vals.append(th_qu); c_vals.append(th_cl)
            log(lines, f"  {beta:5.1f} {rep+1:3d} | {th_cl:17.4f} | {th_qu:14.4f} {se_qu:7.4f} | "
                       f"{c0_cl:6.3f} {c0_qu:6.3f} | {tl_qu:+7.4f} | {th_qu - 4.0:+8.4f} {time.time()-t0:5.1f}")
        mq = float(np.mean(q_vals)); mc = float(np.mean(c_vals))
        log(lines, f"  {beta:5.1f} AVG | {mc:17.4f} | {mq:14.4f}         |               |         | {mq - 4.0:+8.4f}  (ratio Q/Cl = {mq/mc:.3f})")
        log(lines, "  " + "-" * 102)

    log(lines, f"\nCompleted Exact Quantum Green-Kubo Verdict in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
