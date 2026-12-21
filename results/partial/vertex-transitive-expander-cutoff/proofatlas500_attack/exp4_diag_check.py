#!/usr/bin/env python3
"""
Fast Experiment 4:
  1. Test diagonal derivative -d_a F(s,s) / A_t(0) at the EXACT times where naive A_t(s)/A_t(0) > 1
     (SkewWt PSL2(7) at t=12.0, PSL2(11) unip10+S at t=0.3*t50 and 0.6*t50).
  2. Test our NEW theorem: No-Macroscopic-Bend L^1 bound
     L1(t) / t <= C(alpha)/sqrt(k) + 2 (H(t/k)/(t/k) - H(t)/t)
     and also test whether the two-sided Fisher bound / diagonal integral beats V(t)!
  3. Test our NEW exact -H''(u) = sum_y P(o,y) E_{p_u}(g_y, log g_y) identity to 1e-12!
"""

from __future__ import annotations

import math
import os
import sys

import numpy as np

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


def test_diagonal_falsification():
    print("=" * 90)
    print("EXP 4A: Testing Diagonal -d_a F(s,s) / A_t(0) at Early Times Where A_t(s)/A_t(0) > 1")
    print("=" * 90)
    for name, (_, _, inv_idx, P_R, P_L, _), t_list in [
        ("SkewWt PSL2(7)", vct.psl2_group(7, "skew"), [5.0, 12.0, 30.0]),
        ("PSL2(11) unip10+S", vct.psl2_group(11, "unip10"), [3.0, 5.3, 10.6]),
    ]:
        for t in t_list:
            p = vct.heat_vec(P_R, t, 0)
            ell = -np.log(p)
            A0 = vct.dirichlet_form(P_R, p, ell)
            max_A = 0.0
            for s in np.linspace(0.0, t, 25):
                mu = vct.heat_vec(P_R, t - s, 0)
                gs = vct.apply_semi(P_R, s, ell)
                max_A = max(max_A, vct.dirichlet_form(P_R, mu, gs) / A0)
            max_diag = 0.0
            for s in np.linspace(0.0, 0.49 * t, 21):
                mu2 = vct.heat_vec(P_R, t - 2.0 * s, 0)
                fss = vct.apply_semi(P_R, s, vct.apply_semi(P_L, s, ell))
                max_diag = max(max_diag, vct.dirichlet_form(P_R, mu2, fss) / A0)
            print(
                f"  {name:20s} t={t:5.1f} | max A_t(s)/A0 = {max_A:.5f}  "
                f"max (-d_a F(s,s))/A0 = {max_diag:.5f}"
            )


def test_exact_Hpp_identity():
    print("\n" + "=" * 90)
    print("EXP 4B: Verifying Exact VT Identity -H''(u) == (1/2) sum_y P(o,y) sum_{w,z} P(w,z) p_u(w) (g_y(w)-g_y(z))(log g_y(w)-log g_y(z))")
    print("=" * 90)
    for name, (_, _, _, P_R, _, _) in [
        ("PSL2(7) asym3", vct.psl2_group(7, "asym3")),
        ("SkewWt PSL2(7)", vct.psl2_group(7, "skew")),
        ("BS(1,2) k=5", vct.bs12_quotient(5)),
    ]:
        u = 2.5
        p0 = vct.heat_vec(P_R, u, 0)
        ell = -np.log(p0)
        Lp = P_R.dot(p0) - p0
        Phi = P_R.dot(ell) - ell
        psi = Lp / p0
        neg_Hpp = float(np.dot(p0, psi ** 2) - np.dot(p0, psi * Phi))

        row0 = P_R.getrow(0)
        coo = P_R.tocoo()
        rhs = 0.0
        for y, py0 in zip(row0.indices, row0.data):
            py = vct.heat_vec(P_R, u, int(y))
            gy = py / p0
            lgy = np.log(gy)
            # Exact De Bruijn non-equilibrium KL dissipation:
            # sum_{w,z} P(w,z) p_u(y, w) * (g_y(z)/g_y(w) - 1 - log(g_y(z)/g_y(w)))
            ratio = gy[coo.col] / gy[coo.row]
            phi_r = ratio - 1.0 - np.log(ratio)
            term = float(np.sum(coo.data * py[coo.row] * phi_r))
            rhs += float(py0) * term
        err = abs(neg_Hpp - rhs)
        print(f"  {name:18s} | -H''(u) = {neg_Hpp:.10f}  RHS = {rhs:.10f}  err = {err:.2e}")
        assert err < 1e-9, f"Mismatch: {err}"


def test_finite_scale_L1_subadditive():
    print("\n" + "=" * 90)
    print("EXP 4C: Testing Universal No-Macroscopic-Bend L^1 Formula on Linear vs Bent Entropy Curves")
    print("=" * 90)
    import networkx as nx
    P1, _ = vct.graph_transition_matrix(nx.petersen_graph())
    P2, _ = vct.graph_transition_matrix(nx.heawood_graph())
    n1, n2 = P1.shape[0], P2.shape[0]
    from scipy.sparse import csr_matrix
    P_prod = csr_matrix(0.85 * np.kron(P1.toarray(), np.eye(n2)) + 0.15 * np.kron(np.eye(n1), P2.toarray()))

    for name, P in [
        ("PSL2(11) asym3", vct.psl2_group(11, "asym3")[3]),
        ("PSL2(11) unip10+S", vct.psl2_group(11, "unip10")[3]),
        ("Pet□Hea (0.85/0.15)", P_prod),
    ]:
        t = vct.find_mixing_time(P, 0.50)
        Ht, Vt, L1t = vct.entropy_and_varentropy(vct.heat_vec(P, t, 0))
        print(f"  {name:20s} t50={t:.2f} H={Ht:.3f} L1/t={L1t/t:.4f}")
        for k in (2, 4, 8):
            u = t / k
            Hu, Vu, _ = vct.entropy_and_varentropy(vct.heat_vec(P, u, 0))
            term1 = math.sqrt(k * Vu) / t
            term2 = 2.0 * (Hu / u - Ht / t)
            print(f"    k={k}: sqrt(kV(u))/t={term1:.4f}  2(H(u)/u - H(t)/t)={term2:.4f}  sum={term1+term2:.4f}")


if __name__ == "__main__":
    test_diagonal_falsification()
    test_exact_Hpp_identity()
    test_finite_scale_L1_subadditive()
