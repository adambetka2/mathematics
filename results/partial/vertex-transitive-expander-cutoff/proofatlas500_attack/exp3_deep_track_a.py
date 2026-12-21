#!/usr/bin/env python3
"""
Experiment Batch 3 for ProofAtlas #455 (Track A Deep Probes).
Tests:
  1. Exact -H''(u) vs E^L_{p_u}(R_u^R) vs E^R_{p_u}(R_u^R) vs Var_{p_u}(R_u^R).
  2. Diagonal two-sided derivative -d_a F(s, s) = 2 E^R_{p_{t-2s}}(P_s^R P_s^L ell_t)
     relative to A_t(0) on SkewWt PSL2(7), PSL2(11) unip10+S, BS(1,2), AND
     Finite Lamplighters Z_2 ≀ C_L (L=6,7,8,9) and Z_2 ≀ Z_3^2 (N=4608)!
  3. Macroscopic concave bend check on Margulis F_5^2 ⋊ SL_2(5) fiber_heavy,
     PSL2(17) Borel-heavy, SL_3(F_3) parabolic-heavy, and Weighted Product.
  4. One-sided gamma_R(p_t) vs Two-sided gamma_{L+R}(p_t) non-equilibrium Poincare constants
     on PSL2(7, 11) asym3 and BS(1,2) k=6,7.
"""

from __future__ import annotations

import math
import os
import sys

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix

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
import exp2_counterexamples as exp2


def build_lamplighter_cycle(L: int):
    """Cayley graph of Z_2 ≀ C_L (order L * 2^L), switch-move generators."""
    # Element: (mask in 0..2^L-1, pos in 0..L-1)
    # Group multiplication: (m1, p1) * (m2, p2) = (m1 XOR rot(m2, p1), (p1 + p2) % L)
    full = (1 << L) - 1

    def rot(m: int, shift: int) -> int:
        s = shift % L
        return ((m << s) | (m >> (L - s))) & full

    def mul(x, y):
        return (x[0] ^ rot(y[0], x[1]), (x[1] + y[1]) % L)

    def inv(x):
        p = (-x[1]) % L
        return (rot(x[0], p), p)

    ident = (0, 0)
    # Standard degree-3 or degree-4 generators: flip lamp at 0, step +1, step -1
    flip = (1, 0)
    step_p = (0, 1)
    step_m = (0, L - 1)
    gw = [(flip, 1.0), (step_p, 1.0), (step_m, 1.0)]
    return vct.build_cayley_from_generators(mul, inv, ident, gw)


def build_lamplighter_torus_3x3():
    """Cayley graph of Z_2 ≀ (Z_3 x Z_3) (order 9 * 512 = 4608), degree 5."""
    # Bit index for (x, y) in Z_3^2 is 3*x + y
    def rot2d(m: int, dx: int, dy: int) -> int:
        out = 0
        for x in range(3):
            for y in range(3):
                if (m >> (3 * x + y)) & 1:
                    nx_ = (x + dx) % 3
                    ny_ = (y + dy) % 3
                    out |= 1 << (3 * nx_ + ny_)
        return out

    def mul(a, b):
        m1, (x1, y1) = a
        m2, (x2, y2) = b
        return (m1 ^ rot2d(m2, x1, y1), ((x1 + x2) % 3, (y1 + y2) % 3))

    def inv(a):
        m, (x, y) = a
        nx_, ny_ = (-x) % 3, (-y) % 3
        return (rot2d(m, nx_, ny_), (nx_, ny_))

    ident = (0, (0, 0))
    gw = [
        ((1, (0, 0)), 1.0),
        ((0, (1, 0)), 1.0),
        ((0, (2, 0)), 1.0),
        ((0, (0, 1)), 1.0),
        ((0, (0, 2)), 1.0),
    ]
    return vct.build_cayley_from_generators(mul, inv, ident, gw)


def test_1_Hpp_and_left_dirichlet_of_R():
    print("=" * 95)
    print("PROBE 1: Exact -H''(u) vs E^L_{p_u}(R_u^R) vs E^R_{p_u}(R_u^R) vs Var_{p_u}(R_u^R)")
    print("=" * 95)
    print(
        f"{'Graph':20s} {'u':>6s} {'-Hpp':>10s} {'2E^L(R)':>10s} {'2E^R(R)':>10s} "
        f"{'Var(R)':>10s} {'2E^L/-Hpp':>10s} {'E^L/E^R':>10s}"
    )
    for name, (_, _, _, P_R, P_L, _) in [
        ("PSL2(11) asym3", vct.psl2_group(11, "asym3")),
        ("PSL2(11) unip10+S", vct.psl2_group(11, "unip10")),
        ("SkewWt PSL2(7)", vct.psl2_group(7, "skew")),
        ("BS(1,2) k=7", vct.bs12_quotient(7)),
        ("Z_2 ≀ C_8", build_lamplighter_cycle(8)),
    ]:
        t50 = vct.find_mixing_time(P_R, 0.50)
        for frac in (0.3, 0.7):
            u = frac * t50
            p = vct.heat_vec(P_R, u, 0)
            ell = -np.log(p)
            Lp = P_R.dot(p) - p
            Phi = P_R.dot(ell) - ell
            psi = Lp / p
            R = Phi + psi
            Hp = float(np.dot(p, Phi))
            Hpp = float(np.dot(p, psi * Phi) - np.dot(p, psi ** 2))
            EL_R = vct.dirichlet_form(P_L, p, R)
            ER_R = vct.dirichlet_form(P_R, p, R)
            varR = float(np.dot(p, (R - Hp) ** 2))
            print(
                f"{name:20s} {u:6.2f} {-Hpp:10.5f} {EL_R:10.5f} {ER_R:10.5f} "
                f"{varR:10.5f} {EL_R/max(-Hpp,1e-12):10.3f} {EL_R/max(ER_R,1e-12):10.4f}"
            )


def test_2_diagonal_surface_and_lamplighters():
    print("\n" + "=" * 95)
    print("PROBE 2: Diagonal Surface -d_a F(s,s) / A_t(0), V(t)/t, and D_t/t (incl. Lamplighters!)")
    print("=" * 95)
    print(
        f"{'Cayley Graph':20s} {'N':>5s} {'t50':>6s} {'V(t)':>7s} {'V/t':>7s} "
        f"{'D_t/t':>8s} {'maxA/A0':>8s} {'maxDiag/A0':>10s} {'intB/V':>7s}"
    )

    cases = [
        ("SkewWt PSL2(7)", vct.psl2_group(7, "skew")),
        ("PSL2(11) unip10+S", vct.psl2_group(11, "unip10")),
        ("PSL2(11) asym3", vct.psl2_group(11, "asym3")),
        ("BS(1,2) k=7", vct.bs12_quotient(7)),
        ("Z_2 ≀ C_6", build_lamplighter_cycle(6)),
        ("Z_2 ≀ C_7", build_lamplighter_cycle(7)),
        ("Z_2 ≀ C_8", build_lamplighter_cycle(8)),
        ("Z_2 ≀ Z_3^2", build_lamplighter_torus_3x3()),
    ]
    for name, (_, _, inv_idx, P_R, P_L, _) in cases:
        n = P_R.shape[0]
        inv_arr = np.array(inv_idx)
        t = vct.find_mixing_time(P_R, 0.50)
        p = vct.heat_vec(P_R, t, 0)
        ell = -np.log(p)
        _, V, _ = vct.entropy_and_varentropy(p)
        A0 = vct.dirichlet_form(P_R, p, ell)

        M = 16
        ss = np.linspace(0.0, t, M + 1)
        ds = t / M
        tw = np.ones(M + 1) * ds
        tw[0] *= 0.5
        tw[-1] *= 0.5

        max_A_ratio = 0.0
        D_t = 0.0
        int_B = 0.0
        for s, wq in zip(ss, tw):
            mu = vct.heat_vec(P_R, t - s, 0)
            gs = vct.apply_semi(P_R, s, ell)
            hs = gs[inv_arr]
            dtil = 0.5 * (gs - hs)
            As = vct.dirichlet_form(P_R, mu, gs)
            Bs = vct.dirichlet_form(P_L, mu, gs)
            Pmu = P_R.dot(mu)
            D_t += wq * float(np.dot(mu + Pmu, dtil ** 2))
            int_B += wq * Bs
            max_A_ratio = max(max_A_ratio, As / A0)

        # Diagonal s in [0, t/2]: -d_a F(s, s) = 2 E^R_{p_{t-2s}}(P_s^R P_s^L ell)
        max_diag_ratio = 0.0
        for s in np.linspace(0.0, 0.48 * t, 11):
            mu2 = vct.heat_vec(P_R, t - 2.0 * s, 0)
            f_ss = vct.apply_semi(P_R, s, vct.apply_semi(P_L, s, ell))
            diag_s = vct.dirichlet_form(P_R, mu2, f_ss)
            max_diag_ratio = max(max_diag_ratio, diag_s / A0)

        print(
            f"{name:20s} {n:5d} {t:6.2f} {V:7.3f} {V/t:7.4f} "
            f"{D_t/t:8.5f} {max_A_ratio:8.4f} {max_diag_ratio:10.4f} {int_B/max(V,1e-12):7.3f}"
        )


def test_3_concave_bend_profiles():
    print("\n" + "=" * 95)
    print("PROBE 3: Rescaled Concave Entropy Rate H'(tau * t50) Profiles (Macroscopic Bend Check)")
    print("=" * 95)
    cases = [
        ("PSL2(13) Borel-heavy", exp2.psl2_borel_heavy(13, k_unip=4, include_diag=True)[3]),
        ("Margulis F5 fiber_hvy", exp2.margulis_fp(5, "fiber_heavy")[3]),
        ("Margulis F5 base_hvy", exp2.margulis_fp(5, "base_heavy")[3]),
        ("SL3(F3) parab-heavy", exp2.sl3_f3_parabolic_heavy()[3]),
    ]
    taus = [0.05, 0.15, 0.30, 0.50, 0.70, 0.90, 1.00]
    print(f"{'Graph':22s} {'t50':>6s} | " + " ".join(f"H'({tau:.2f})" for tau in taus))
    for name, P in cases:
        t50 = vct.find_mixing_time(P, 0.50)
        vals = []
        for tau in taus:
            p = vct.heat_vec(P, tau * t50, 0)
            ell = -np.log(p)
            Hp = float(np.dot(p, P.dot(ell) - ell))
            vals.append(Hp)
        print(f"{name:22s} {t50:6.2f} | " + " ".join(f"{v:8.4f}" for v in vals))


def test_4_onesided_vs_twosided_poincare():
    print("\n" + "=" * 95)
    print("PROBE 4: One-Sided gamma_R(p_t) vs Two-Sided gamma_{L+R}(p_t) Non-Equilibrium Poincare")
    print("=" * 95)
    print(f"{'Graph':20s} {'N':>5s} {'t75':>6s} {'g_R':>9s} {'g_L+R':>9s} {'ratio':>8s} {'g_LR*t75':>9s}")
    for name, (_, _, _, P_R, P_L, _) in [
        ("PSL2(7) std", vct.psl2_group(7, "std")),
        ("PSL2(7) asym3", vct.psl2_group(7, "asym3")),
        ("PSL2(11) std", vct.psl2_group(11, "std")),
        ("PSL2(11) asym3", vct.psl2_group(11, "asym3")),
        ("BS(1,2) k=6", vct.bs12_quotient(6)),
    ]:
        n = P_R.shape[0]
        t75 = vct.find_mixing_time(P_R, 0.75)
        mu = vct.heat_vec(P_R, t75, 0)
        inv_s = 1.0 / np.sqrt(mu)

        def get_gap(A):
            W = 0.5 * (mu[:, None] * A + A * mu[None, :])
            L = np.diag(W.sum(axis=1)) - W
            S = (inv_s[:, None] * L) * inv_s[None, :]
            return float(eigh(S, eigvals_only=True)[1])

        AR = P_R.toarray()
        AL = P_L.toarray()
        gR = get_gap(AR)
        gLR = get_gap(AR + AL)
        print(
            f"{name:20s} {n:5d} {t75:6.2f} {gR:9.5f} {gLR:9.5f} {gLR/max(gR,1e-12):8.3f} {gLR*t75:9.4f}"
        )


if __name__ == "__main__":
    test_1_Hpp_and_left_dirichlet_of_R()
    test_2_diagonal_surface_and_lamplighters()
    test_3_concave_bend_profiles()
    test_4_onesided_vs_twosided_poincare()
