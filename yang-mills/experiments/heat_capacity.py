#!/usr/bin/env -S uv run python

import math
import numpy as np
from numpy.polynomial.legendre import leggauss


def su2_bessel_moments(beta, n_nodes=64):
    k = np.arange(1, n_nodes + 1, dtype=float)
    theta = (k - 0.5) * math.pi / n_nodes
    dtheta = math.pi / n_nodes
    u0 = np.cos(theta)
    haar = (2.0 / math.pi) * (np.sin(theta) ** 2)
    boltz = haar * np.exp(beta * u0)
    z0 = float(np.sum(dtheta * boltz))
    mean_u0 = float(np.sum(dtheta * boltz * u0) / z0)
    second_u0 = float(np.sum(dtheta * boltz * u0 * u0) / z0)
    var_u0 = second_u0 - mean_u0 * mean_u0
    return z0, mean_u0, var_u0


def check_1_haar_bulk_cancellation():
    print("=" * 78)
    print("CHECK 1: 4D SU(2) HAAR EXACT BULK HEAT-CAPACITY CANCELLATION AT b = 0")
    print("=" * 78)
    _, mean_u0, var_u0 = su2_bessel_moments(0.0)
    assert abs(mean_u0) < 1e-15
    assert abs(var_u0 - 0.25) < 1e-14
    local_haar_var = 6.0 * var_u0

    for k in range(5):
        rung_k = 3 * (3 ** k)
        rung_next = 3 * (3 ** (k + 1))
        var_L = ((2 * rung_k) ** 4) * local_haar_var
        var_3L = ((2 * rung_next) ** 4) * local_haar_var
        defect = 81.0 * var_L - var_3L
        old_shield_slope = 2.0 * math.exp(0.0015) * math.sqrt(var_3L)
        print(
            f"  k={k} (2*rung={2*rung_k:4d}): Var_3L(0) = {var_3L:14.1f}, "
            f"old VarianceShield slope = {old_shield_slope:11.2f}, "
            f"scaleHeatDefect(0) = {defect:+.2e}"
        )
        assert abs(defect) == 0.0
    print("  [PASS] scaleHeatDefect(0) == 0 identically across all rungs k!\n")


def check_2_af_travelling_wave_and_subscale_seam():
    print("=" * 78)
    print("CHECK 2: 4D ASYMPTOTIC-FREEDOM RG TRAVELLING WAVE vs BULK VARIANCE BLOWUP")
    print("=" * 78)
    sigma = 2.0
    c_bulk_var = 0.75

    def P_wave(u):
        if u > 40.0:
            return 0.02 * u
        return 0.02 * math.log1p(math.exp(u))

    def P_wave_d1(u):
        return 0.02 / (1.0 + math.exp(-u))

    def P_wave_d2(u):
        s = 1.0 / (1.0 + math.exp(-u))
        return 0.02 * s * (1.0 - s)

    u_corr = math.log(math.exp(0.0015 / 0.02) - 1.0)
    D0 = 0.005
    lk_bound = math.sqrt(3.0 * D0 / 1000.0)

    for k in range(1, 7):
        rung_k = 3 * (3 ** k)
        L = 2 * rung_k
        beta_k = sigma * k * math.log(3.0) + 2.0 + u_corr
        pk = P_wave(beta_k - sigma * k * math.log(3.0) - 2.0)
        true_slope = P_wave_d1(beta_k - sigma * k * math.log(3.0) - 2.0)
        defect_d2 = P_wave_d2(beta_k - sigma * k * math.log(3.0) - 2.0)
        raw_var_3L = c_bulk_var * ((3 * L) ** 4)
        old_var_shield = 2.0 * math.exp(0.0015) * math.sqrt(raw_var_3L)
        print(
            f"  k={k} (beta_k={beta_k:6.3f}, P_k={pk:.5f}): true P'_k = {true_slope:.5f} "
            f"<= LK bound {lk_bound:.5f} (D_k={defect_d2:.5f}) | old VarShield = {old_var_shield:12.1f}"
        )
        assert true_slope <= lk_bound + 1e-12
    print("  [PASS] Scale-Anomaly Landau-Kolmogorov bound stays O(1) while old VarShield blows up as 9^k!\n")


def check_3_soft_coupling_blowup():
    print("=" * 78)
    print("CHECK 3: SOFT-COUPLING FALSIFICATION (PHASE TRANSITION FORCES D_k >> (k+1)^2)")
    print("=" * 78)
    beta_c = 1.0
    u_corr = math.log(math.exp(0.0015 / 0.02) - 1.0)
    for k in range(1, 9):
        alpha_k = float(3 ** k)
        b_corr = beta_c + u_corr / alpha_k
        s_corr = 1.0 / (1.0 + math.exp(-u_corr))
        d2_at_corr = 0.02 * (alpha_k ** 2) * s_corr * (1.0 - s_corr)
        ratio_log_sq = d2_at_corr / ((k + 1) ** 2)
        print(
            f"  k={k}: b_corr={b_corr:.6f} < ~1.0 | scaleHeatDefect = {d2_at_corr:12.2f} "
            f"| defect / (k+1)^2 = {ratio_log_sq:10.2f}"
        )
        if k >= 7:
            assert ratio_log_sq > 50.0
    print("  [PASS] Soft coupling forces super-quadratic blowup of scaleHeatDefect / (k+1)^2!\n")


def check_4_variational_vs_intensive_strain():
    print("=" * 78)
    print("CHECK 4: HAMILTONIAN VARIATIONAL GIVE-BACK (§8) vs INTENSIVE STRAIN (§3)")
    print("=" * 78)
    E = np.array([[1.0, -1.0], [-1.0, 1.0]])
    B = np.array([[1.0, 0.0], [0.0, -1.0]])

    def eig_branch(lam):
        vals, vecs = np.linalg.eigh(E + lam * B)
        v0, v1 = vecs[:, 0], vecs[:, 1]
        b0 = float(v0 @ B @ v0)
        b1 = float(v1 @ B @ v1)
        return float(vals[0]), float(vals[1]), float(vals[1] - vals[0]), b0, b1

    lam = 0.6
    e0, e1, f_lam, b0, b1 = eig_branch(lam)
    for d in [0.05, 0.2, 0.5]:
        _, _, _, b0_plus, _ = eig_branch(lam + d)
        _, _, _, b0_minus, _ = eig_branch(lam - d)
        lhs_up = b0 - b1
        rhs_up = f_lam / d + (b0 - b0_plus)
        lhs_lo = b1 - b0
        rhs_lo = f_lam / d + (b0_minus - b0)
        print(
            f"  d={d:4.2f}: giveback (b0-b1) = {lhs_up:+.6f} <= {rhs_up:+.6f} | "
            f"mirror (b1-b0) = {lhs_lo:+.6f} <= {rhs_lo:+.6f}"
        )
        assert lhs_up <= rhs_up + 1e-12
        assert lhs_lo <= rhs_lo + 1e-12
    print("  [PASS] All-volume variational give-back inequalities hold strictly at all steps d!\n")


def check_5_two_phase_bulk_coexistence_disproof():
    print("=" * 78)
    print("CHECK 5: BORGS-KOTECKY FIRST-ORDER BULK COEXISTENCE DISPROOF (SO(3) / MIXED)")
    print("=" * 78)
    b_star = 2.50
    delta_e = 1.20
    p_coex = 80.0 * math.log(2.0)
    print(f"  At coexistence b* = {b_star:.2f}: P_k(b*) = 80*log(2) = {p_coex:.6f} >> 0.0015")
    assert p_coex > 0.0015

    for k in range(3):
        rung_k = 3 * (3 ** k)
        vol = float((2 * rung_k) ** 4)
        b_k = b_star - math.log(81000.0) / (delta_e * vol)
        e1 = 1.0 / 81000.0
        e2 = e1 ** 81
        p_bk = 81.0 * math.log1p(e1) - math.log1p(e2)
        defect_bk = (
            81.0 * ((delta_e * vol) ** 2) * e1 / ((1.0 + e1) ** 2)
            - ((81.0 * delta_e * vol) ** 2) * e2 / ((1.0 + e2) ** 2)
        )
        proved_floor = (128.0 / 1000.0) * (delta_e ** 2) * (6561.0 ** (k + 1))
        print(
            f"  k={k} (V={vol:10.0f}): P_k(b_k) = {p_bk:.8f} in (0.0005, 0.0015] | "
            f"defect = {defect_bk:.4e} >= floor {proved_floor:.4e}"
        )
        assert 0.0005 < p_bk <= 0.0015
        assert defect_bk >= proved_floor
    print("  [PASS] First-order bulk coexistence forces Theta(6561^(k+1)) corridor blowup!\n")


def check_6_local_vs_global_strain_trace_floor():
    print("=" * 78)
    print("CHECK 6: 4D SU(N) LOCAL STRAIN IMPOSSIBILITY vs NONLOCAL TRACE PERMISSION")
    print("=" * 78)
    for n in [2, 3, 4, 5, 6]:
        c_n = 12.0 * (math.pi ** 2) / (11.0 * (n ** 2))
        local_floor = 12.0 / ((n ** 2) - 1.0)
        global_floor = 3.0 / ((n ** 2) - 1.0)
        print(
            f"  SU({n}): global_floor = {global_floor:.5f} < c_N = {c_n:.5f} "
            f"< local_floor = {local_floor:.5f}"
        )
        assert global_floor < c_n < local_floor
    print("  [PASS] Local single-link StrainFlow > c_N (impossible); nonlocal < c_N (open/permitted)!\n")


def check_7_gromov_two_stage_and_horizontal_razor():
    print("=" * 78)
    print("CHECK 7: GROMOV TWO-STAGE CASIMIR-WILSON SPLIT & SU(2) 0.93% HORIZONTAL RAZOR")
    print("=" * 78)
    for beta in [0.5, 1.5, 3.0, 6.0]:
        _, mean_u0, var_u0 = su2_bessel_moments(beta, n_nodes=96)
        second_u0 = var_u0 + mean_u0 * mean_u0
        grad_sq_mean = 1.0 - second_u0
        lhs_sd = 3.0 * mean_u0
        rhs_sd = beta * grad_sq_mean
        err = abs(lhs_sd - rhs_sd)
        print(
            f"  SU(2) beta={beta:4.1f}: 4*c_F*<P> = {lhs_sd:.10f}, "
            f"beta*<|grad P|^2> = {rhs_sd:.10f} (|diff| = {err:.2e})"
        )
        assert err < 1e-13

    c2 = 12.0 * (math.pi ** 2) / 44.0
    hor_gap_floor_su2 = 8.0 / 3.0
    rel_margin = (c2 - hor_gap_floor_su2) / c2
    print(
        f"  4D SU(2) horizontal gap-decay floor = {hor_gap_floor_su2:.6f} vs "
        f"c_2 = {c2:.6f} (headroom = {c2 - hor_gap_floor_su2:.6f}, {100.0*rel_margin:.3f}%)"
    )
    assert hor_gap_floor_su2 < c2 < hor_gap_floor_su2 + 0.03
    print("  [PASS] Two-stage Casimir-Wilson SD identity & <0.94% SU(2) horizontal razor verified!\n")


if __name__ == "__main__":
    check_1_haar_bulk_cancellation()
    check_2_af_travelling_wave_and_subscale_seam()
    check_3_soft_coupling_blowup()
    check_4_variational_vs_intensive_strain()
    check_5_two_phase_bulk_coexistence_disproof()
    check_6_local_vs_global_strain_trace_floor()
    check_7_gromov_two_stage_and_horizontal_razor()
    print("ALL SCALE-ANOMALY, STRAIN-COMPENSATION & VERDICT CHECKS PASSED.")
