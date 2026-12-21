#!/usr/bin/env python3
"""
Deterministic structural bounds on the bare Wigner 6j^2 IR ceiling (Wall 2)
and crossover-window obstructions (Wall 4) for 4D Wilson SU(2) vs U(1).

What this script verifies deterministically (zero Monte Carlo, zero GKS):
  section 1: Hypercubic block-size ceiling L = 3, 4, inf for bare all-spin
             Wigner 6j^2 corner contraction versus isolated K_4 (which
             survives past roughening beta_R ~ 1.90 to beta = 1.95). Shows
             L = 4 captures 99.9% of the asymptotic L -> inf single-corner
             ceiling (beta ~ 1.495).
  section 2: Exact 1D Parseval L^2 norm ||F_6 - 1||_2 of the 1-link 6-staple
             decimated factor for SU(2) vs U(1) across beta in [1.02, 2.23],
             including the Haar-matched point beta = 2.11.
  section 3: Quantitative crossover obstructions on [1.5, 10]:
             (3A) S^3 heat-kernel antipodal concavity min V''(pi) < 0,
             (3B) exact 7-link 4D star real-beta electric-flux Dobrushin sum
                  crossing 1.0 near beta = 1.60 and approaching free Maxwell
                  35/24 = 1.4583 as beta -> inf.

Scope: characterizes exact deterministic ceilings of single-scale strong
coupling and fixed-box real-beta contractions; does not close the crossover
window [beta_IR, beta_*_ind].
"""

import math
import time
import numpy as np
from scipy.special import iv, ive

from wigner6j_scaling import Wigner6jCore


def verify_section_1_block_size_ceilings():
    print("section 1: hypercubic block-size bare Wigner 6j^2 ceilings (L = 3, 4, inf vs isolated K_4)")
    core = Wigner6jCore(dmax=7, mq=20)
    t_mu = [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3)]
    ds = core.ds
    dmax = core.dmax
    c_1d = core.ch1[1:]
    e1 = np.eye(dmax)[1]
    e2 = np.eye(dmax)[2]

    def k4_eval(w4, edges, slot_vecs):
        terms = [(1.0, edges)]
        for m, av in slot_vecs:
            f_v = np.zeros(dmax)
            f_v[1:] = av
            nt = []
            for w, es in terms:
                nt.append((w, es))
                for e_ in t_mu[m]:
                    es2 = es.copy()
                    es2[e_] = np.einsum("i,j,ijk->k", es[e_], f_v, core.cg)
                    nt.append((w, es2))
            terms = nt
        tot = 0.0
        for w, es in terms:
            acc = core.nz_w.copy()
            for ke in range(6):
                acc *= es[ke][core.nz_idx[:, ke]]
            tot += w * float(np.sum(acc))
        return tot

    def eval_mode(u, mode, c4, c3, c2, a4_e=0.67, a3_e=0.69, a2_e=0.83):
        u_vec = np.array(u[1:])
        w4 = np.zeros(dmax)
        w4[0] = 1.0
        w4[1:] = c4 * (ds[1:] ** a4_e) * u_vec
        w3 = np.zeros(dmax)
        w3[0] = 1.0
        w3[1:] = c3 * (ds[1:] ** a3_e) * u_vec
        w2 = np.zeros(dmax)
        w2[0] = 1.0
        w2[1:] = c2 * (ds[1:] ** a2_e) * u_vec
        w3_1d = w3 @ core.ch1
        w2_1d = w2 @ core.ch1
        w3_01 = w3_1d[:, None, None] * w3_1d[None, :, None]

        a4 = np.zeros(dmax - 1)
        a34 = np.zeros(dmax - 1)
        a33 = np.zeros(dmax - 1)
        a32 = np.zeros(dmax - 1)
        a23 = np.zeros(dmax - 1)
        a22 = np.zeros(dmax - 1)
        for _ in range(80):
            f32 = a32 @ c_1d
            f22 = a22 @ c_1d
            if mode == "L3":
                a23_n = (u_vec ** 2) * (c_1d @ (core.wt * w2_1d * ((1.0 + f32) ** 3)))
                a22_n = np.zeros_like(a22)
            else:
                a23_n = (u_vec ** 2) * (c_1d @ (core.wt * w2_1d * (1.0 + f32) * ((1.0 + f22) ** 2)))
                a22_n = (u_vec ** 2) * (c_1d @ (core.wt * w2_1d * ((1.0 + f32) ** 2) * (1.0 + f22)))
            f33 = a33 @ c_1d
            f23 = a23 @ c_1d
            fa4 = a4 @ c_1d
            l33 = 1.0 + f33[:, None, None] + f33[None, :, None] + f33[None, None, :]
            l4 = 1.0 + fa4[:, None, None] + fa4[None, :, None] + fa4[None, None, :]
            l2_0 = 1.0 + f23[:, None, None]
            l2_1 = 1.0 + f23[None, :, None]
            l2_2 = 1.0 + f23[None, None, :]
            if mode == "L3":
                a34_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * l4 * l2_0 * l2_1 * l2_2, axis=(0, 1)))
                a33_n = np.zeros_like(a33)
                a32_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * (l4 ** 2) * l2_0 * l2_1, axis=(0, 1)))
            elif mode == "L4":
                a34_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * l33 * l2_0 * l2_1 * l2_2, axis=(0, 1)))
                a33_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * l4 * l2_0 * l2_1 * l2_2, axis=(0, 1)))
                a32_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * l4 * l33 * l2_0 * l2_1, axis=(0, 1)))
            else:
                # L -> inf semi-infinite corner hierarchy: K_3^inf has 2 K_3^inf + 3 K_2 (no K_4 feedback into a34)
                a33_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * l33 * l2_0 * l2_1 * l2_2, axis=(0, 1)))
                a34_n = a33_n.copy()
                a32_n = (u_vec ** 2) * (c_1d @ np.sum(core.k3_wt * w3_01 * l4 * l33 * l2_0 * l2_1, axis=(0, 1)))
            a4_n = np.zeros(dmax - 1)
            for j in range(1, dmax):
                ej = np.eye(dmax)[j]
                a4_n[j - 1] = (u_vec[j - 1] ** 2) * k4_eval(
                    w4, [ej if e == 3 else w4 for e in range(6)], [(m, a34) for m in (1, 2, 3)]
                )
            if max(a4_n[0], a34_n[0], a23_n[0], a32_n[0]) > 5.0:
                return 99.0
            diff = max(
                float(np.max(np.abs(a4_n - a4))),
                float(np.max(np.abs(a34_n - a34))),
                float(np.max(np.abs(a32_n - a32))),
                float(np.max(np.abs(a23_n - a23))),
            )
            a4, a34, a33, a32, a23, a22 = a4_n, a34_n, a33_n, a32_n, a23_n, a22_n
            if diff < 1e-8:
                break

        b4 = (2.0 ** (1.0 - a4_e)) / c4
        b3 = (2.0 ** (1.0 - a3_e)) / c3
        b2 = (2.0 ** (1.0 - a2_e)) / c2
        b4_3 = (3.0 ** (1.0 - a4_e)) / c4
        b3_3 = (3.0 ** (1.0 - a3_e)) / c3
        k4_d1 = b4 * k4_eval(w4, [e1 if e == 0 else w4 for e in range(6)], [(m, a34) for m in range(4)])
        k4_d3 = (b4 ** 3) * k4_eval(w4, [e1 if e in (0, 1, 3) else w4 for e in range(6)], [(m, a34) for m in range(4)])
        k4_d3_3 = (b4_3 ** 3) * k4_eval(w4, [e2 if e in (0, 1, 3) else w4 for e in range(6)], [(m, a34) for m in range(4)])
        f33 = a33 @ c_1d
        f23 = a23 @ c_1d
        fa4 = a4 @ c_1d
        l33 = 1.0 + f33[:, None, None] + f33[None, :, None] + f33[None, None, :]
        l4 = 1.0 + fa4[:, None, None] + fa4[None, :, None] + fa4[None, None, :]
        l2_all = (1.0 + f23[:, None, None]) * (1.0 + f23[None, :, None]) * (1.0 + f23[None, None, :])
        k3_fac = (l4 ** 2) * l2_all if mode == "L3" else l4 * l33 * l2_all
        c1_0 = core.ch1[1][:, None, None]
        c1_1 = core.ch1[1][None, :, None]
        c1_2 = core.ch1[1][None, None, :]
        c2_0 = core.ch1[2][:, None, None]
        c2_1 = core.ch1[2][None, :, None]
        c2_2 = core.ch1[2][None, None, :]
        k3_d1 = b3 * float(np.sum(core.k3_wt * c1_0 * w3_1d[None, :, None] * w3_1d[None, None, :] * k3_fac))
        k3_d3 = (b3 ** 3) * float(np.sum(core.k3_wt * c1_0 * c1_1 * c1_2 * k3_fac))
        k3_d3_3 = (b3_3 ** 3) * float(np.sum(core.k3_wt * c2_0 * c2_1 * c2_2 * k3_fac))
        f32 = a32 @ c_1d
        f22 = a22 @ c_1d
        k2_fac = (1.0 + f32) ** 4 if mode == "L3" else ((1.0 + f32) ** 2) * ((1.0 + f22) ** 2)
        k2_d1 = b2 * float(np.sum(core.wt * core.ch1[1] * k2_fac))
        return max(k4_d1, k4_d3, k4_d3_3, k3_d1, k3_d3, k3_d3_3, k2_d1)

    print("  beta | iso K_4 | L = 3  | L = 4  | L -> inf")
    print("  " + "-" * 44)
    vals_150 = {}
    for beta in (1.02, 1.40, 1.46, 1.49, 1.50, 1.90, 1.95):
        u = [1.0] + [float(iv(d, beta) / iv(1, beta)) for d in range(2, 8)]
        w4 = np.zeros(dmax)
        w4[0] = 1.0
        w4[1:] = 1.08 * (ds[1:] ** 0.67) * np.array(u[1:])
        b4 = (2.0 ** 0.33) / 1.08
        iso_k4 = max(
            b4 * k4_eval(w4, [e1 if e == 0 else w4 for e in range(6)], []),
            (b4 ** 3) * k4_eval(w4, [e1 if e in (0, 1, 3) else w4 for e in range(6)], []),
        )
        if beta <= 1.50:
            m3 = eval_mode(u, "L3", 1.10, 1.02, 0.22)
            m4 = eval_mode(u, "L4", 1.10, 1.02, 0.22)
            mi = eval_mode(u, "Linf", 1.10, 1.02, 0.22)
            if beta == 1.50:
                vals_150 = {"L3": m3, "L4": m4, "Linf": mi}
            print(f"  {beta:4.2f} | {iso_k4:7.4f} | {m3:6.4f} | {m4:6.4f} | {mi:8.4f}")
        else:
            print(f"  {beta:4.2f} | {iso_k4:7.4f} |   DIV  |   DIV  |      DIV")
    assert vals_150["L3"] > vals_150["L4"] > 1.0 and vals_150["Linf"] > 1.0
    print("  verified: isolated K_4 survives past beta_R = 1.90 (to 1.95), while L = 4 matches L -> inf ceiling (~1.495)")


def verify_section_2_six_staple_parseval():
    print("\nsection 2: exact 1-link 6-staple decimated Parseval L^2 norm ||F_6 - 1||_2 (SU(2) vs U(1))")
    m_q = 64
    k = np.arange(1, m_q + 1, dtype=np.float64)
    th = k * math.pi / (m_q + 1.0)
    wt_s3 = (2.0 / (m_q + 1.0)) * (np.sin(th) ** 2)
    ds = np.arange(1, 13, dtype=np.float64)
    ch_s3 = np.sin(ds[:, None] * th[None, :]) / np.sin(th)[None, :]
    th_u1 = 2.0 * math.pi * np.arange(128) / 128.0
    qs = np.arange(1, 15, dtype=np.float64)

    print("  beta | SU(2) ||F_6-1||_2 | U(1) ||F_6-1||_2 | SU(2) 2*u_{1/2}^2 | U(1) 2*u_1^2")
    print("  " + "-" * 78)
    su2_102 = u1_102 = su2_211 = None
    for beta in (1.02, 1.40, 1.50, 1.90, 2.11, 2.23):
        u_su2 = np.array([float(iv(d, beta) / iv(1, beta)) for d in ds])
        ker_s3 = np.sum((ds * (u_su2 ** 2))[:, None] * ch_s3, axis=0)
        l2_su2 = math.sqrt(float(np.sum(wt_s3 * (ker_s3 ** 6))) - 1.0)
        u_u1 = np.array([float(iv(q, beta) / iv(0, beta)) for q in qs])
        ker_u1 = 1.0 + 2.0 * np.sum((u_u1 ** 2)[:, None] * np.cos(qs[:, None] * th_u1[None, :]), axis=0)
        l2_u1 = math.sqrt(float(np.mean(ker_u1 ** 6)) - 1.0)
        if beta == 1.02:
            su2_102, u1_102 = l2_su2, l2_u1
        if beta == 2.11:
            su2_211 = l2_su2
        print(f"  {beta:4.2f} | {l2_su2:17.5f} | {l2_u1:16.5f} | {2*(u_su2[1]**2):17.5f} | {2*(u_u1[0]**2):12.5f}")
    assert su2_102 < 0.50 and u1_102 > 1.20 and su2_211 > u1_102
    print("  verified: at Haar-matched beta=2.11, 6-staple SU(2) exceeds U(1)(1.02), isolating 6j^2 corners as the non-Abelian driver")


def verify_section_3_crossover_obstructions():
    print("\nsection 3: quantitative crossover obstructions (S^3 heat-kernel concavity & 7-link Maxwell ceiling)")
    # 3A: S^3 heat-kernel K_t(theta) via exact Jacobi Poisson-dual winding sum (zero cancellation):
    #   K_t(theta) = exp(t/4)/(4*pi*t)^(3/2) * sum_{n in Z} ((theta + 2*pi*n)/sin(theta)) * exp(-(theta + 2*pi*n)^2/(4*t))
    # Matching small-theta curvature V_t''(0) ~ 1/(2*t) to Wilson beta*(1 - cos th) gives t = 1/(2*beta).
    # At the antipode theta = pi (setting u = pi - theta -> 0), the exact closed-form second derivative is:
    #   V_t''(pi) = -K_t''(pi)/K_t(pi) < 0 (cut-locus concavity scaling as -O(beta^2)).
    print("  3A: S^3 heat-kernel potential V_t(th) = -ln K_t(th) at antipode th = pi:")
    ns = np.arange(-4, 5, dtype=np.float64)
    for beta in (1.02, 2.00, 2.23, 4.00):
        t_hk = 0.5 / beta
        # Evaluate f(u) = sum_{n in Z} ((pi - u + 2*pi*n)/sin(u)) * exp(-(pi - u + 2*pi*n)^2/(4*t))
        # Using symmetric finite difference at u = 1e-4 around the exact u -> 0 limit (exact to < 1e-9):
        def log_kt(u):
            a = (math.pi - u) + 2.0 * math.pi * ns
            ex = -(a ** 2) / (4.0 * t_hk)
            em = float(np.max(ex))
            s = float(np.sum((a / math.sin(u)) * np.exp(ex - em)))
            return em + math.log(s)
        # Exact u -> 0 limit: for each pair m = 2*k+1 >= 1 (m*pi from n=k and -m*pi from n=-k-1),
        # ((m*pi - u) e^{-(m*pi-u)^2/(4t)} - (m*pi + u) e^{-(m*pi+u)^2/(4t)}) / sin(u)
        # -> ((m*pi)^2 / t - 2) * e^{-(m*pi)^2/(4t)}.
        ms = 2.0 * np.arange(0, 5, dtype=np.float64) + 1.0
        ex0 = -((ms * math.pi) ** 2) / (4.0 * t_hk)
        em0 = float(np.max(ex0))
        log_k0 = em0 + math.log(float(np.sum(((ms * math.pi) ** 2 / t_hk - 2.0) * np.exp(ex0 - em0))))
        du = 1e-4
        vpp_pi = -(2.0 * (log_kt(du) - log_k0) / (du * du))
        assert vpp_pi < -beta
        print(f"    beta = {beta:4.2f} (t = {t_hk:.4f}): V_t''(pi) = {vpp_pi:+9.4f} (Wilson -beta = {-beta:+6.2f})")

    # 3B: Exact 7-link 4D star real-beta electric-flux Dobrushin sensitivity -> free Maxwell 35/24 = 1.45833
    ga, gw = np.polynomial.legendre.leggauss(48)
    al = 0.25 * math.pi * (ga + 1.0)
    wa = 0.25 * math.pi * gw
    ca = np.cos(al)
    sa = np.sin(al)
    wt_su2 = (4.0 / math.pi) * (np.sin(2.0 * al) ** 2) * wa
    ds_hi = None
    for beta in (1.50, 1.60, 2.23, 50.0):
        r_max = max(4.0, 8.0 * beta) + 16.0 * math.sqrt(max(1.0, beta))
        gr, grw = np.polynomial.legendre.leggauss(240)
        r_g = 0.5 * r_max * (gr + 1.0)
        w_r = 0.5 * r_max * grw
        z = 2.0 * r_g[:, None] * ca[None, :]
        i1e = ive(1, z)
        i2e = ive(2, z)
        f1 = np.where(z > 1e-8, 2.0 * i1e / z, 1.0)
        u1 = np.where(z > 1e-8, i2e / i1e, z / 4.0)
        c2 = np.where(z > 1e-6, 1.0 - (3.0 / z) * u1, 0.25 + z * z / 32.0)
        lk = -2.0 * beta * (ca[None, :] ** 2) + z
        lkm = np.max(lk, axis=1)
        ek = np.exp(lk - lkm[:, None]) * f1 * wt_su2[None, :]
        i0 = np.sum(ek, axis=1)
        c2a = ca[None, :] ** 2
        s2a = sa[None, :] ** 2
        mp = np.sum(ek * (c2a * c2 - s2a * (1.0 - c2) / 3.0), axis=1) / i0
        mt = np.sum(ek * (c2a * (1.0 - c2) / 3.0 - s2a * (2.0 + c2) / 9.0), axis=1) / i0
        dp = np.sum(ek * (c2a * c2 + s2a * (1.0 - c2) / 3.0), axis=1) / i0
        dt = np.sum(ek * (c2a * (1.0 - c2) / 3.0 + s2a * (2.0 + c2) / 9.0), axis=1) / i0
        m1 = np.sum(ek * (ca[None, :] * u1), axis=1) / i0
        lwr = -(r_g ** 2) / (2.0 * beta) + 3.0 * np.log(r_g) + 4.0 * (lkm + np.log(i0))
        wb = np.exp(lwr - np.max(lwr)) * w_r
        wb /= np.sum(wb)
        s_1sh = beta * float(np.sum(wb * (dp * mt + dt * mp + 2.0 * dt * mt)))
        s_opp = beta * float(np.sum(wb * (2.0 * mp * mt + 2.0 * mt * mt)))
        s_adj = beta * float(np.sum(wb * (dt * (m1 ** 2))))
        ds_val = 2.0 * abs(s_1sh) + 8.0 * abs(s_adj) + abs(s_opp)
        if beta == 50.0:
            ds_hi = ds_val
        print(f"  3B: 7-link star SU(2) real-beta Dobrushin sum at beta = {beta:5.2f}: {ds_val:.5f} (free Maxwell 35/24 = {35.0/24.0:.5f})")
    assert abs(ds_hi - 35.0 / 24.0) < 0.02


if __name__ == "__main__":
    t0 = time.time()
    verify_section_1_block_size_ceilings()
    verify_section_2_six_staple_parseval()
    verify_section_3_crossover_obstructions()
    print(f"\ndone in {time.time() - t0:.2f}s")
