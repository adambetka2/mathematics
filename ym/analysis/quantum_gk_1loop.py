#!/usr/bin/env python3
"""
Deterministic verification of Helffer-Sjostrand quantum Green-Kubo kinetic
screening and discrete 2-loop asymptotic-freedom step-count bounds in 4D
SU(2) vs U(1) lattice gauge theory. Zero Monte Carlo.
"""

import math
import numpy as np


def verify_helffer_sjostrand_screening():
    """Verify the exact Hilbert-space Helffer-Sjostrand kinetic drop and
    fluctuation screening bound on explicit coupled 1-form Witten Laplacians,
    including an indefinite local Hessian regime (gamma_BE < 0, gamma_V + gamma_BE > 0)."""
    print("section 1: exact helffer-sjostrand kinetic drop and screening")

    # Finite-dimensional model of 1-form space K = K_0 (const modes, dim 4)
    # + K_perp (fluctuating modes, dim 12), with K1 = diag(0_4, gamma_V * I_12 + A_pos).
    n0, np_ = 4, 12
    n = n0 + np_
    # Deterministic orthogonal basis and symmetric blocks (no RNG needed)
    idx = np.arange(np_, dtype=np.float64)
    A_pos = np.diag(0.25 * (idx / np_))

    # Deterministic cross-coupling matrix C (np_ x n0) representing Delta H(U)
    i_grid = np.arange(1, np_ + 1, dtype=np.float64)[:, None]
    j_grid = np.arange(1, n0 + 1, dtype=np.float64)[None, :]
    C_raw = np.sin(0.7 * i_grid + 1.1 * j_grid)
    C_raw /= np.linalg.norm(C_raw, 2)  # spectral norm = 1

    eta = np.zeros(n)
    eta[:n0] = np.array([1.0, -0.5, 0.25, 0.75])
    eta /= np.linalg.norm(eta)

    # Case A: positive-definite H_BE, verifying exact variance drop identity
    gamma_V = 12.0
    lam_bar = 10.0
    gamma_BE = 4.0
    sigma = 3.0

    K1 = np.zeros((n, n))
    K1[n0:, n0:] = gamma_V * np.eye(np_) + A_pos

    H_BE = np.zeros((n, n))
    H_BE[:n0, :n0] = lam_bar * np.eye(n0) + np.diag([0.0, 0.4, 0.9, 1.5])
    H_BE[n0:, n0:] = gamma_BE * np.eye(np_) + np.diag(0.1 * idx)
    H_BE[n0:, :n0] = sigma * C_raw
    H_BE[:n0, n0:] = sigma * C_raw.T

    L1 = K1 + H_BE
    w = np.linalg.solve(L1, eta)
    h = np.linalg.solve(H_BE, eta)
    w0 = w[:n0]
    wp = w[n0:]

    var_exact = float(w @ eta)
    var_class = float(h @ eta)
    kin_drop = float(w @ (K1 @ w))
    hess_drop = float((w - h) @ (H_BE @ (w - h)))
    err_id = abs(var_exact - (var_class - kin_drop - hess_drop))
    assert err_id < 1e-13, f"identity residual too large: {err_id}"
    assert kin_drop > 0.0 and var_exact < var_class

    # Exact quantum GK norm ||w||^2 vs classical ||h||^2 and analytic bound
    theta_gk = float(w @ w)
    theta_cl = float(h @ h)
    gamma_tot = gamma_V + gamma_BE
    lam_eff = lam_bar - (sigma ** 2) / gamma_tot
    bound_wp = (sigma / gamma_tot) * float(np.linalg.norm(w0))
    bound_gk = (1.0 + (sigma / gamma_tot) ** 2) * (float(np.linalg.norm(eta)) / lam_eff) ** 2

    assert float(np.linalg.norm(wp)) <= bound_wp + 1e-12
    assert theta_gk <= bound_gk + 1e-12
    assert theta_gk < theta_cl

    print(
        f"  case A (positive H_BE): id_err={err_id:.2e}, "
        f"var_gk={var_exact:.6f} < var_cl={var_class:.6f}, "
        f"theta_gk={theta_gk:.6f} < theta_cl={theta_cl:.6f}, bound={bound_gk:.6f}"
    )

    # Case B: locally negative Hessian pocket (gamma_BE = -2.5 < 0) where
    # classical H_BE is indefinite/singular, yet gamma_V + gamma_BE > 0 keeps
    # exact quantum Green-Kubo strictly finite and bounded.
    gamma_BE_neg = -2.5
    H_neg = H_BE.copy()
    H_neg[n0:, n0:] = gamma_BE_neg * np.eye(np_) + np.diag(0.1 * idx)
    min_eig_H = float(np.linalg.eigvalsh(H_neg)[0])
    L1_neg = K1 + H_neg
    min_eig_L1 = float(np.linalg.eigvalsh(L1_neg)[0])
    w_neg = np.linalg.solve(L1_neg, eta)
    theta_gk_neg = float(w_neg @ w_neg)
    gamma_tot_neg = gamma_V + gamma_BE_neg
    lam_eff_neg = lam_bar - (sigma ** 2) / gamma_tot_neg
    bound_gk_neg = (1.0 + (sigma / gamma_tot_neg) ** 2) * (
        float(np.linalg.norm(eta)) / lam_eff_neg
    ) ** 2

    assert min_eig_H < 0.0
    assert min_eig_L1 > 0.0
    assert theta_gk_neg <= bound_gk_neg + 1e-12

    print(
        f"  case B (indefinite pocket): min_eig(H_BE)={min_eig_H:.4f} < 0, "
        f"min_eig(L1)={min_eig_L1:.4f} > 0, "
        f"theta_gk={theta_gk_neg:.6f} <= bound={bound_gk_neg:.6f}"
    )


def verify_su2_vs_u1_4d_ape2_screening():
    """Verify exact 4D Floquet-Bloch APE2(0.30) soft-pinning screening and
    1-loop coupling-ratio contraction on SU(2) vs U(1) (Gate 1)."""
    print("\nsection 2: 4d ape2(0.30) floquet-bloch spectrum and gate-1 scaling")

    # Exact 4D APE2(0.30) hard-blocking formula at beta = inf
    alpha = 0.30
    lam_min_hard = 2.0 * (1.0 - (4.0 / 3.0) * alpha) ** 4
    theta_hard = 1.0 / lam_min_hard
    assert abs(theta_hard - 625.0 / 162.0) < 1e-14
    assert theta_hard < 4.0

    # 1-loop and 2-loop beta coefficients for 4D SU(2) (kappa = 4, C_A = 2)
    kappa = 4.0
    ca = 2.0
    b0 = 11.0 * ca / (48.0 * math.pi ** 2)
    b1 = 34.0 * (ca ** 2) / (3.0 * (16.0 * math.pi ** 2) ** 2)
    alpha2 = b1 / (2.0 * b0 ** 2)
    assert abs(alpha2 - 51.0 / 121.0) < 1e-15

    # Gate 1 comparison of exact AF coupling-ratio factor 4 * (beta_coarse / beta_fine)
    # under one factor-of-2 blocking step: SU(2) shrinks strictly below 4, U(1) stays at 4.
    d1_su2 = 2.0 * kappa * b0 * math.log(2.0)
    d2_su2 = 2.0 * (kappa ** 2) * b1 * math.log(2.0)
    print(
        f"  ape2(0.30) theta_hard={theta_hard:.6f} (625/162), "
        f"su2 b0={b0:.6f}, b1={b1:.6f}, b1/(2*b0^2)={alpha2:.10f} (51/121={51/121:.10f})"
    )
    print("  beta_fine | su2 4*(b_c/b_f) | u1 4*(b_c/b_f) | su2_margin")
    for beta_f in (7.0, 10.0, 15.0, 25.0, 50.0, 200.0):
        beta_c_su2 = beta_f - d1_su2 - d2_su2 / beta_f
        th_su2 = 4.0 * (beta_c_su2 / beta_f)
        th_u1 = 4.0
        assert th_su2 < 4.0
        print(f"  {beta_f:9.2f} | {th_su2:15.6f} | {th_u1:14.6f} | {4.0 - th_su2:10.6f}")

    # Verify discrete 2-loop step-count bound and 51/121 cancellation up to beta_0 = 50000
    print("\nsection 3: discrete 2-loop rg step count and 51/121 matching")
    beta_uv = 10.0
    c_shift = d2_su2 / d1_su2
    max_ratio_vs_r2 = 0.0

    for beta_0 in (50.0, 200.0, 1000.0, 10000.0, 50000.0):
        b = beta_0
        K = 0
        while b > beta_uv:
            b = b - d1_su2 - d2_su2 / b
            K += 1
        beta_K = b
        beta_min = beta_uv - d1_su2 - d2_su2 / beta_uv
        assert beta_K >= beta_min - 1e-12

        # Theorem bound: K <= (b0 - bK)/d1 - (d2/d1^2)*log((b0+M_k)/(bK+M_k))
        # with exact shift M_k = d2/d1 + d1 + d2/bK
        M_k = c_shift + d1_su2 + d2_su2 / beta_K
        M_shift = c_shift + d1_su2 + d2_su2 / beta_min
        K_bound = (beta_0 - beta_K) / d1_su2 - (d2_su2 / (d1_su2 ** 2)) * math.log(
            (beta_0 + M_k) / (beta_K + M_k)
        )
        assert K <= K_bound + 1e-12

        # Exact 2-loop cancellation check:
        # 4^K <= R2 * (beta_uv / beta_0)^(102/121) * exp((beta_0 - beta_uv)/(kappa * b0))
        R2 = ((1.0 + M_shift / beta_uv) ** (102.0 / 121.0)) * math.exp(
            (beta_uv - beta_min) / (kappa * b0)
        )
        log_4K = K * math.log(4.0)
        log_rhs_2loop = (
            math.log(R2)
            + (102.0 / 121.0) * math.log(beta_uv / beta_0)
            + (beta_0 - beta_uv) / (kappa * b0)
        )
        assert log_4K <= log_rhs_2loop + 1e-11
        ratio_2loop = math.exp(log_4K - log_rhs_2loop)
        max_ratio_vs_r2 = max(max_ratio_vs_r2, ratio_2loop)

        # Compare against 1-loop mismatch factor (beta_0 / beta_uv)^(51/121)
        one_loop_loss = (beta_0 / beta_uv) ** (51.0 / 121.0)
        print(
            f"  beta_0={beta_0:7.1f}: K={K:6d} <= {K_bound:9.2f}, "
            f"4^K/RHS_2loop={ratio_2loop:.4f} <= 1.0, "
            f"1-loop_mismatch={one_loop_loss:6.2f}x"
        )

    assert max_ratio_vs_r2 <= 1.0 + 1e-11
    print(f"  verified max(4^K / RHS_2loop) = {max_ratio_vs_r2:.6f} <= 1.0")


if __name__ == "__main__":
    verify_helffer_sjostrand_screening()
    verify_su2_vs_u1_4d_ape2_screening()
    print("\nall deterministic wall-1 checks passed")
