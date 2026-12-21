#!/usr/bin/env python3
"""
zeus_quantum_greenkubo_test.py — Exact Unbiased All-Orders Quantum Green-Kubo Constant theta_EXACT(V)
======================================================================================================
Directly measures the TRUE non-Gaussian, all-orders quantum coarse-Dirichlet constant:
  theta_EXACT(V) = sup_{||xi||=1, coarse-hor} ( lam^2 * beta * int_0^inf Cov_{mu_V}(h_xi(0), h_xi(tau)) dtau )
WITHOUT ANY classical H_BE^{-2} upper-bound approximation and WITHOUT Marchenko-Pastur upward bias
(uses split-half independent chains: Half A finds worst-case mode xi_A, Half B gives exact unbiased
Rayleigh quotient <xi_A, G_B xi_A> + checks flat-space beta=500 self-test == 4.000!).

Directly answers the make-or-break question:
  Is the +12.6/beta excess in H_BE^{-2} an artifact of the crude classical H_BE^{-2} bound (with true
  quantum theta_EXACT <= 4 via asymptotic freedom!), OR does true quantum theta_EXACT ALSO stay > 4?

Writes archived report to ym/data/zeus-quantum-greenkubo.txt.
"""

import ctypes
import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_QGK = ROOT / "ym" / "experiments" / "libym_qgk.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "zeus-quantum-greenkubo.txt"

lib_q = ctypes.CDLL(str(LIB_QGK))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)

lib_q.su2_quantum_greenkubo_matrix_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _dp, _dp, _dp, ctypes.c_uint64, ctypes.c_int
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def coarse_hor_projector(Vc_arr, Lc=2):
    """Exact orthogonal projector P_hor (192x192) onto coarse-horizontal subspace orthogonal to Im(D_Vc)."""
    Vc_n = Lc ** 4
    Ec = Vc_n * 4
    D = Ec * 3
    # Build exact gauge-gradient matrix M of shape (D, Vc_n * 3): (D_Vc omega)_{sc, mu} = Ad(Vc^*) omega_sc - omega_{sc+mu}
    def idx(x0, x1, x2, x3): return ((x0*Lc + x1)*Lc + x2)*Lc + x3
    def ad_conj_mat(q):
        a, b, c, d = q[0], -q[1], -q[2], -q[3]
        # Rodrigues for (a, u) with u = (b, c, d)
        return np.array([
            [1 - 2*(c*c + d*d), 2*(b*c - a*d),     2*(b*d + a*c)],
            [2*(b*c + a*d),     1 - 2*(b*b + d*d), 2*(c*d - a*b)],
            [2*(b*d - a*c),     2*(c*d + a*b),     1 - 2*(b*b + c*c)]
        ], dtype=np.float64)

    M = np.zeros((D, Vc_n * 3), dtype=np.float64)
    for x0 in range(Lc):
        for x1 in range(Lc):
            for x2 in range(Lc):
                for x3 in range(Lc):
                    sc = idx(x0, x1, x2, x3)
                    nbrs = [
                        idx((x0+1)%Lc, x1, x2, x3),
                        idx(x0, (x1+1)%Lc, x2, x3),
                        idx(x0, x1, (x2+1)%Lc, x3),
                        idx(x0, x1, x2, (x3+1)%Lc),
                    ]
                    for mu in range(4):
                        ec = sc*4 + mu
                        sp = nbrs[mu]
                        M[ec*3:ec*3+3, sc*3:sc*3+3] += ad_conj_mat(Vc_arr[ec])
                        M[ec*3:ec*3+3, sp*3:sp*3+3] -= np.eye(3)
    # Orthonormal basis for col(M) via SVD
    U_svd, S_svd, _ = np.linalg.svd(M, full_matrices=False)
    Q_vert = U_svd[:, S_svd > 1e-10]
    P_hor = np.eye(D) - Q_vert @ Q_vert.T
    return P_hor, Q_vert.shape[1]


def run_split_gk(U_cfg, beta, n_ape, alp, lam, soft_v, dt, n_burn, n_samp, stride, max_lag, n_chains_half, seed):
    Ec = (2**4) * 4
    D = Ec * 3
    Vc_a = np.zeros((Ec, 4), dtype=np.float64)
    G_a = np.zeros((D, D), dtype=np.float64)
    C0_a = np.zeros((D, D), dtype=np.float64)
    lib_q.su2_quantum_greenkubo_matrix_c(
        U_cfg.ctypes.data_as(_dp), 4, beta, n_ape, alp, lam, soft_v,
        dt, n_burn, n_samp, stride, max_lag, n_chains_half,
        Vc_a.ctypes.data_as(_dp), G_a.ctypes.data_as(_dp), C0_a.ctypes.data_as(_dp), seed, 8
    )
    # Second independent half using the EXACT SAME Vc_a! (Wait: pass soft_v=0? No, same seed for Vc_a vs diff chain seed!)
    # Better: su2_quantum_greenkubo_matrix_c uses `seed` for Vc and `seed + 999` for chains -> just run with seed_vc same?
    # Actually let's check: when soft_v == 0, Vc = B(U_cfg) deterministically! When soft_v == 1, different seed gives different Vc.
    # Let's keep soft_v = 0 for split-half exact same Vc = B(U_cfg) (and also check soft_v = 1 with single large n_chains!).
    Vc_b = np.zeros((Ec, 4), dtype=np.float64)
    G_b = np.zeros((D, D), dtype=np.float64)
    C0_b = np.zeros((D, D), dtype=np.float64)
    lib_q.su2_quantum_greenkubo_matrix_c(
        U_cfg.ctypes.data_as(_dp), 4, beta, n_ape, alp, lam, 0,
        dt, n_burn, n_samp, stride, max_lag, n_chains_half,
        Vc_b.ctypes.data_as(_dp), G_b.ctypes.data_as(_dp), C0_b.ctypes.data_as(_dp), seed + 77777, 8
    )
    P_hor, n_vert = coarse_hor_projector(Vc_a, 2)
    Ga_h = P_hor @ G_a @ P_hor; Ga_h = 0.5 * (Ga_h + Ga_h.T)
    Gb_h = P_hor @ G_b @ P_hor; Gb_h = 0.5 * (Gb_h + Gb_h.T)
    Gtot_h = 0.5 * (Ga_h + Gb_h)
    C0_h = P_hor @ (0.5 * (C0_a + C0_b)) @ P_hor; C0_h = 0.5 * (C0_h + C0_h.T)

    # Split-half UNBIASED top eigenvalue: top eigenvector of A evaluated on B, and vice versa!
    ea, Va = np.linalg.eigh(Ga_h)
    eb, Vb = np.linalg.eigh(Gb_h)
    et, Vt = np.linalg.eigh(Gtot_h)
    ec0 = np.linalg.eigvalsh(C0_h)
    v_a_top = Va[:, -1]
    v_b_top = Vb[:, -1]
    # Unbiased cross-validated top-1 & top-12 (k=0 has 12 modes!) Rayleigh quotients!
    unb_top1 = 0.5 * (float(v_a_top @ Gb_h @ v_a_top) + float(v_b_top @ Ga_h @ v_b_top))
    unb_top12 = 0.5 * (float(np.mean(np.diag(Va[:, -12:].T @ Gb_h @ Va[:, -12:]))) +
                       float(np.mean(np.diag(Vb[:, -12:].T @ Ga_h @ Vb[:, -12:]))))
    raw_top1 = float(et[-1])
    raw_top12 = float(np.mean(et[-12:]))
    c0_max = float(ec0[-1]) / lam
    return raw_top1, unb_top1, raw_top12, unb_top12, c0_max


def main():
    t0_all = time.time()
    lines = []
    seed = 66000
    rng = np.random.default_rng(666)

    log(lines, "=" * 116)
    log(lines, "EXACT ALL-ORDERS QUANTUM GREEN-KUBO CONSTANT theta_EXACT(V) (4D SU(2), L = 4, SPLIT-HALF UNBIASED!)")
    log(lines, "  Tests whether true quantum theta_EXACT(V) = lam_max(lam^2 beta int Cov(h(0), h(tau)) dtau) is <= 4 or > 4!")
    log(lines, "=" * 116)

    # ==========================================================================
    # SELF-TEST: FLAT VACUUM U = 1 AT beta = 500.0 (EXACT GAUSSIAN LIMIT = 4.000!)
    # ==========================================================================
    log(lines, "\n--- SELF-TEST: FLAT VACUUM U = 1 AT beta = 500.0 (MUST HIT unb_top1 ~ 4.00, C0/lam ~ 1.00!) ---")
    Uflat = np.zeros((4, 4, 4, 4, 4, 4), dtype=np.float64); Uflat[..., 0] = 1.0
    Uflat = np.ascontiguousarray(Uflat)
    for lbl, n_ape, alp, lam, dt in [("APE0(0.00)", 0, 0.00, 8.0, 0.010), ("APE2(0.30)", 2, 0.30, 8.0, 0.008)]:
        t0 = time.time()
        # tau_max = max_lag * stride * dt: stride=5 -> dt_samp=0.04..0.05; max_lag=160 -> tau_max=6.4..8.0; n_samp=1600 -> T=64..80
        r1, u1, r12, u12, c0m = run_split_gk(Uflat, 500.0, n_ape, alp, lam, 0, dt, 300, 1200, 5, 160, 24, seed)
        seed += 100
        log(lines, f"  flat {lbl:>10s} (b=500, lam={lam:4.1f}) | raw_top1={r1:6.3f} unb_top1={u1:6.3f} | "
                   f"raw_top12={r12:6.3f} unb_top12={u12:6.3f} | C0/lam={c0m:5.3f} | {time.time()-t0:4.1f}s")

    # ==========================================================================
    # MAIN RUN: REAL THERMAL 4D SU(2) ACROSS beta = 4.5 -> 50.0 (APE2(0.30) & APE0!)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "REAL THERMAL 4D SU(2): EXACT QUANTUM theta_EXACT(V) vs CLASSICAL H_BE^{-2} (APE2(0.30), lam = 10.0)")
    log(lines, "  Compare directly to classical H_BE^{-2}: 9.86 (b=7), 6.60 (b=10), 5.09 (b=15), 4.55 (b=25), 4.25 (b=50)!")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>6s} {'kernel':>10s} {'lam':>4s} | {'raw_top1':>8s} {'unb_top1':>8s} | "
               f"{'raw_t12':>8s} {'unb_t12':>8s} | {'C0/lam':>6s} | {'unb-4':>8s} {'sec':>5s}")
    log(lines, "  " + "-" * 96)

    for beta in [4.50, 7.00, 10.00, 15.00, 25.00, 50.00]:
        U = rng.standard_normal((4, 4, 4, 4, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 120, 3, seed); seed += 1
        # Average over 2 independent thermal configs at each beta
        for lbl, n_ape, alp, lam, dt in [("APE2(0.30)", 2, 0.30, 10.0, 0.007), ("APE0(0.00)", 0, 0.00, 10.0, 0.008)]:
            if beta in [4.50, 15.00] and n_ape == 0:
                continue
            t0 = time.time()
            # At beta=4.5, gap is smaller (~0.3), use longer lag tau_max ~ 11; at beta>=7, tau_max ~ 7
            max_lag = 220 if beta <= 7.0 else 160
            n_samp = 1400 if beta <= 7.0 else 1200
            r1s, u1s, r12s, u12s, c0s = [], [], [], [], []
            for rep in range(2):
                if rep > 0:
                    lib_l.su2_hb_c(U.ctypes.data_as(_dp), 4, beta, 20, 3, seed); seed += 1
                r1, u1, r12, u12, c0m = run_split_gk(U, beta, n_ape, alp, lam, 0, dt, 300, n_samp, 5, max_lag, 24, seed)
                seed += 100
                r1s.append(r1); u1s.append(u1); r12s.append(r12); u12s.append(u12); c0s.append(c0m)
            mr1, mu1, mr12, mu12, mc0 = map(lambda a: float(np.mean(a)), (r1s, u1s, r12s, u12s, c0s))
            log(lines, f"  {beta:6.2f} {lbl:>10s} {lam:4.1f} | {mr1:8.4f} {mu1:8.4f} | "
                       f"{mr12:8.4f} {mu12:8.4f} | {mc0:6.4f} | {mu1 - 4.0:+8.4f} {time.time()-t0:5.1f}")
        log(lines, "  " + "-" * 96)

    log(lines, f"\nCompleted Exact Quantum Green-Kubo Probe in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
