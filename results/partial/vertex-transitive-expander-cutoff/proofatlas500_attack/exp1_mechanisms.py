#!/usr/bin/env python3
"""
Experiment Batch 1 for ProofAtlas #455 (Peres's Conjecture).
Tests:
  1. Pathwise Dynkin decomposition & integrated local-KL covariance kernel
     C_R(u, v) = Cov(R_u(X_u), R_v(X_v)) and Var(int R_s(X_s) ds) across ALL controls
     (PSL2 asym3, PSL2 unip10+S, SkewWt PSL2(7), BS(1,2), Aff(F_p, 2), Weighted Product,
     2-Branch non-VT, Teleportation).
  2. Exact Data-Processing / Conditional-Independence identity:
     E|Z(0; h+u, h+u+v) - Z(h; h+u, h+u+v)| <= Delta + sqrt(2 Delta),
     and exact -H''(u) = sum_y P(o,y) E_{p_u}(g_y, log g_y) scaling!
  3. Scaling of Left-Right inversion defect E_{p_{t-s}}[dtil_s^2] and D_t / t
     across growing N (PSL2(p) asym3 & unip10, BS(1,2) k=5..9, Aff(F_p, 2)).
"""

from __future__ import annotations

import math
import os
import sys

import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply

# Import graph builders from our verified suite
sys.path.insert(
    0,
    os.path.join(
        os.path.dirname(__file__),
        "..",
        "..",
        "results",
        "vertex-transitive-expander-cutoff",
        "experiments",
    ),
)
import verify_cutoff_theorems as vct


def compute_R_Phi_psi(P: csr_matrix, p: np.ndarray):
    ell = -np.log(p)
    Lp = P.dot(p) - p
    Phi = P.dot(ell) - ell
    psi = Lp / p
    R = Phi + psi
    # Backward local KL: R_tilde(x) = sum_y P(x,y) (u log u - u + 1), u = p(y)/p(x)
    # = (1/p(x)) * sum_y P(x,y) p(y) (log p(y) - log p(x)) - (Lp(x)/p(x))
    # = (P (p log p))(x)/p(x) - (P p)(x)/p(x) * log p(x) - psi(x)
    # Wait: sum_y P(x,y) p(y)/p(x) * (ell(x) - ell(y)) - psi(x)
    # = (1 + psi(x)) * ell(x) - (P (p * ell))(x)/p(x) - psi(x)
    P_p_ell = P.dot(p * ell)
    R_tilde = (1.0 + psi) * ell - P_p_ell / p - psi
    return ell, Phi, psi, R, R_tilde


def test_exp1_pathwise_dynkin_and_covariance():
    print("=" * 92)
    print("EXP 1: Pathwise Dynkin Identity & Integrated Local-KL Covariance C_R(u, v)")
    print("=" * 92)

    # Build weighted product Petersen □ Heawood (or PSL2(7) □ PSL2(7) skewed!)
    _, _, _, P7, _, _ = vct.psl2_group(7, "std")
    P1_sm, _ = vct.graph_transition_matrix(nx.petersen_graph())
    P2_sm, _ = vct.graph_transition_matrix(nx.heawood_graph())
    n1, n2 = P1_sm.shape[0], P2_sm.shape[0]
    w1, w2 = 0.85, 0.15
    P_prod = csr_matrix(w1 * np.kron(P1_sm.toarray(), np.eye(n2)) + w2 * np.kron(np.eye(n1), P2_sm.toarray()))

    # Teleportation on PSL2(11)
    _, _, _, P_std11, _, _ = vct.psl2_group(11, "std")
    n11 = P_std11.shape[0]
    p_tel = 1.6 / math.log(n11)
    P_tel = csr_matrix((1.0 - p_tel) * P_std11.toarray() + p_tel * np.full((n11, n11), 1.0 / n11))

    # 2-branch non-VT
    P_nt, _, s_v = vct.two_branch_nontransitive_expander(11, depth=5, slow_subdiv=4)

    cases = [
        ("PSL2(11) asym3", vct.psl2_group(11, "asym3")[3], 0),
        ("PSL2(11) unip10+S", vct.psl2_group(11, "unip10")[3], 0),
        ("SkewWt PSL2(7)", vct.psl2_group(7, "skew")[3], 0),
        ("BS(1,2) k=7", vct.bs12_quotient(7)[3], 0),
        ("Aff(F_29, 2) w=0.5", vct.aff_fp2(29, 0.5)[3], 0),
        ("Pet□Hea (0.85/0.15)", P_prod, 0),
        ("2-Branch Non-VT", P_nt, s_v),
        ("Teleport PSL2(11)", P_tel, 0),
    ]

    header = (
        f"{'Graph':21s} {'t50':>6s} {'V(t)':>7s} {'VarM':>7s} {'VarIntR':>8s} "
        f"{'VarIntRt':>8s} {'VarIntPsi':>9s} {'maxVarR':>8s} {'IntSD_R':>8s} {'SDIntR/t':>8s}"
    )
    print(header)

    for name, P, o in cases:
        t50 = vct.find_mixing_time(P, 0.50, o=o)
        t0 = max(0.3, 0.05 * t50)
        M = 24
        us = np.linspace(t0, t50, M + 1)
        du = (t50 - t0) / M

        ps = [vct.heat_vec(P, u, o) for u in us]
        Rs, Rts, psis, Phis, E2s, varRs = [], [], [], [], [], []
        for u, p in zip(us, ps):
            ell, Phi, psi, R, Rt = compute_R_Phi_psi(P, p)
            Hp = float(np.dot(p, Phi))
            Rs.append(R - Hp)
            Rts.append(Rt - Hp)
            psis.append(psi)
            Phis.append(Phi - Hp)
            E2s.append(vct.dirichlet_form(P, p, ell))
            varRs.append(float(np.dot(p, (R - Hp) ** 2)))

        # Compute exact two-time covariance matrices Cov(f_u(X_u), f_v(X_v)) for u <= v:
        # Cov(f_u(X_u), f_v(X_v)) = < p_u * f_u, P_{v-u} f_v >
        # Integrate with trapezoid weights
        tw = np.ones(M + 1) * du
        tw[0] *= 0.5
        tw[-1] *= 0.5

        def var_integral(fs):
            cov = np.zeros((M + 1, M + 1))
            for i in range(M + 1):
                pf_i = ps[i] * fs[i]
                cov[i, i] = float(np.dot(pf_i, fs[i]))
                # propagate forward step by step using P_{du} on pf_i!
                cur = pf_i.copy()
                for j in range(i + 1, M + 1):
                    cur = vct.apply_semi(P, du, cur)
                    val = float(np.dot(cur, fs[j]))
                    cov[i, j] = val
                    cov[j, i] = val
            return float(tw @ cov @ tw), cov

        var_int_R, cov_R = var_integral(Rs)
        var_int_Rt, _ = var_integral(Rts)
        var_int_psi, _ = var_integral(psis)
        var_M = float(np.dot(tw, E2s))
        int_sd_R = float(np.dot(tw, np.sqrt(np.maximum(varRs, 0.0))))
        _, Vt, _ = vct.entropy_and_varentropy(ps[-1])

        print(
            f"{name:21s} {t50:6.2f} {Vt:7.3f} {var_M:7.3f} {var_int_R:8.3f} "
            f"{var_int_Rt:8.3f} {var_int_psi:9.4f} {max(varRs):8.3f} {int_sd_R:8.3f} "
            f"{math.sqrt(max(var_int_R, 0.0))/t50:8.4f}"
        )
        # Also print slice of correlation C_R(u_mid, u_j) for j >= mid
        mid = M // 3
        c0 = max(cov_R[mid, mid], 1e-12)
        lags = [0, 2, 4, 8, 12, M - mid]
        lag_str = "  ".join(
            f"dt={lag*du:.1f}:{cov_R[mid, mid+lag]/c0:+.3f}" for lag in lags if mid + lag <= M
        )
        print(f"    corr(R_u, R_v) from u={us[mid]:.2f}: {lag_str}")


def test_exp2_left_right_defect_scaling():
    print("\n" + "=" * 92)
    print("EXP 2: Left-Right Inversion Defect E_{p_{t-s}}[dtil_s^2] & D_t / t Scaling With N")
    print("=" * 92)
    header = (
        f"{'Family':22s} {'N':>5s} {'t50':>6s} {'V(t)':>7s} {'maxEd2':>9s} "
        f"{'D_t':>9s} {'D_t/t':>9s} {'D_t/log2':>9s} {'intB/t':>8s}"
    )
    print(header)

    families = [
        ("PSL2(7) asym3", vct.psl2_group(7, "asym3")),
        ("PSL2(11) asym3", vct.psl2_group(11, "asym3")),
        ("PSL2(13) asym3", vct.psl2_group(13, "asym3")),
        ("PSL2(17) asym3", vct.psl2_group(17, "asym3")),
        ("PSL2(11) unip10+S", vct.psl2_group(11, "unip10")),
        ("PSL2(13) unip10+S", vct.psl2_group(13, "unip10")),
        ("PSL2(17) unip10+S", vct.psl2_group(17, "unip10")),
        ("BS(1,2) k=5", vct.bs12_quotient(5)),
        ("BS(1,2) k=6", vct.bs12_quotient(6)),
        ("BS(1,2) k=7", vct.bs12_quotient(7)),
        ("BS(1,2) k=8", vct.bs12_quotient(8)),
        ("Aff(F_29, 2) w=0.5", vct.aff_fp2(29, 0.5)),
        ("Aff(F_43, 2) w=0.5", vct.aff_fp2(43, 0.5)),
        ("Aff(F_73, 2) w=0.5", vct.aff_fp2(73, 0.5)),
    ]

    for name, (_, _, inv_idx, P_R, P_L, _) in families:
        n = P_R.shape[0]
        inv_arr = np.array(inv_idx)
        t = vct.find_mixing_time(P_R, 0.50)
        p = vct.heat_vec(P_R, t, 0)
        ell = -np.log(p)
        _, V, _ = vct.entropy_and_varentropy(p)

        M = 20
        ss = np.linspace(0.0, t, M + 1)
        ds = t / M
        tw = np.ones(M + 1) * ds
        tw[0] *= 0.5
        tw[-1] *= 0.5

        max_ed2 = 0.0
        D_t = 0.0
        int_B = 0.0
        for s, wq in zip(ss, tw):
            mu = vct.heat_vec(P_R, t - s, 0)
            gs = vct.apply_semi(P_R, s, ell)
            hs = gs[inv_arr]
            dtil = 0.5 * (gs - hs)
            ed2 = float(np.dot(mu, dtil ** 2))
            Pmu = P_R.dot(mu)
            ds_val = float(np.dot(mu + Pmu, dtil ** 2))
            Bs = vct.dirichlet_form(P_L, mu, gs)
            max_ed2 = max(max_ed2, ed2)
            D_t += wq * ds_val
            int_B += wq * Bs

        logN = math.log(n)
        print(
            f"{name:22s} {n:5d} {t:6.2f} {V:7.3f} {max_ed2:9.5f} "
            f"{D_t:9.5f} {D_t/t:9.5f} {D_t/(logN**2):9.5f} {int_B/t:8.4f}"
        )


def test_exp3_data_processing_shift_identity():
    print("\n" + "=" * 92)
    print("EXP 3: Exact Data-Processing Shift Identity E|Z(0)-Z(h)| <= Delta + sqrt(2 Delta)")
    print("=" * 92)
    # Test on PSL2(7) asym3 and Petersen □ Heawood (small enough to compute exact triple expectation!)
    for name, P in [
        ("PSL2(7) asym3", vct.psl2_group(7, "asym3")[3]),
        ("SkewWt PSL2(7)", vct.psl2_group(7, "skew")[3]),
    ]:
        n = P.shape[0]
        t50 = vct.find_mixing_time(P, 0.50)
        # Choose h, u1, v such that h + u1 + v = t50
        h = 0.25 * t50
        u1 = 0.35 * t50
        v = 0.40 * t50
        # Compute full transition matrices P_h, P_u1, P_v, P_{u1+v}
        from scipy.linalg import expm
        L = (P - csr_matrix(np.eye(n))).toarray()
        Ph = np.maximum(expm(h * L), 1e-300)
        Pu1 = np.maximum(expm(u1 * L), 1e-300)
        Pv = np.maximum(expm(v * L), 1e-300)
        Pu1v = np.maximum(expm((u1 + v) * L), 1e-300)
        p_hu1 = np.maximum(expm((h + u1) * L)[0], 1e-300)
        p_hu1v = np.maximum(expm((h + u1 + v) * L)[0], 1e-300)

        H_u1 = -float(np.dot(Pu1[0], np.log(Pu1[0])))
        H_u1v = -float(np.dot(Pu1v[0], np.log(Pu1v[0])))
        H_hu1 = -float(np.dot(p_hu1, np.log(p_hu1)))
        H_hu1v = -float(np.dot(p_hu1v, np.log(p_hu1v)))
        Delta = (H_u1v - H_u1) - (H_hu1v - H_hu1)

        # Monte Carlo (50k triples) for exact E|Z(0) - Z(h)| and E[Z(0) - Z(h)]
        rng = np.random.default_rng(7)
        nsamp = 40000
        a_idx = rng.choice(n, size=nsamp, p=Ph[0] / Ph[0].sum())
        # Sample b given a, c given b
        b_idx = np.empty(nsamp, dtype=int)
        c_idx = np.empty(nsamp, dtype=int)
        # Vectorized CDF sampling
        cdf_u1 = np.cumsum(Pu1, axis=1)
        cdf_u1[:, -1] = 1.0
        cdf_v = np.cumsum(Pv, axis=1)
        cdf_v[:, -1] = 1.0
        u_r1 = rng.random(nsamp)
        u_r2 = rng.random(nsamp)
        for k in range(nsamp):
            b_idx[k] = np.searchsorted(cdf_u1[a_idx[k]], u_r1[k])
            c_idx[k] = np.searchsorted(cdf_v[b_idx[k]], u_r2[k])

        Z0 = (-np.log(p_hu1v[c_idx])) - (-np.log(p_hu1[b_idx]))
        Zh = (-np.log(Pu1v[a_idx, c_idx])) - (-np.log(Pu1[a_idx, b_idx]))
        diff = Zh - Z0
        E_diff = float(np.mean(diff))
        E_abs = float(np.mean(np.abs(diff)))
        ub = Delta + math.sqrt(max(2.0 * Delta, 0.0))
        print(
            f"  {name:16s} | h={h:.2f} u1={u1:.2f} v={v:.2f} | "
            f"Delta={Delta:.5f}  E[Zh-Z0]={E_diff:.5f}  E|Zh-Z0|={E_abs:.5f} <= UB={ub:.5f}"
        )


if __name__ == "__main__":
    test_exp1_pathwise_dynkin_and_covariance()
    test_exp2_left_right_defect_scaling()
    test_exp3_data_processing_shift_identity()
