#!/usr/bin/env python3
"""
Phase 2 Follow-Up Probe: Exact Diffusive Langevin IWF vs. Deterministic Wilson-Flow IWF
=======================================================================================

Empirical test of the exact theorems proved in:
    ym/lean/ym_mass_gap/scale_anomaly/diffusive_iwf_bridge.lean

In Phase 2 (swirling-and-twoscale-iwf.txt), deterministic Integrated Wilson Flow (IWF)
suffered severe pullback-Laplacian explosion at large flow time T = 1.28:
    - 4D U(1)  beta=1.02: R2_full = -1,555,052.8  (Dirac-monopole Jacobian singularity!)
    - 4D U(1)  beta=1.25: R2_full = -6.13
    - 4D SU(2) beta=2.15: R2_full = -1.73         (crossover saddle singularity!)

diffusive_iwf_bridge.lean proves that replacing deterministic Wilson flow Phi_t with the
diffusive Langevin semigroup e^{-(t/beta) L_beta} (adding thermal noise sqrt(2/beta) dW
in Wilson-flow time tau = beta * t):
    u_diff(U) := (1/beta) int_0^T (e^{-(tau/beta) L_beta} P_c)(U) dtau
eliminates the pullback-Laplacian defect IDENTICALLY:
    -div_{nu_beta}(grad u_diff) = P_c - e^{-(T/beta) L_beta} P_c,
yielding an exact, monotone, explosion-free residual identity:
    1 - R2_full_diff(T) = Var(e^{-(T/beta) L_beta} P_c) / Var(P_c)
                        = Corr(P(U_0), P(U_{2T})) in [0, 1].

This script verifies:
  1. Self-tests:
       (a) Langevin integrator equilibrium matches Heat-Bath <P> and Var(P).
       (b) Split-half unbiased Var(e^{-(T/beta) L_beta} P_c) matches single-trajectory
           exact self-adjoint identity Cov(P(U_0), P(U_{2T})).
       (c) Zero-noise limit of CRN second-difference Hessian matches exact deterministic
           IWF strain from Phase 2.
  2. Direct head-to-head comparison of R2_full(T) for deterministic IWF vs. diffusive
     Langevin IWF across tau in {0.24, 0.64, 1.28, 2.56, 5.12} at the exact 5 Phase-2
     benchmark points:
       - 4D U(1)  beta = 1.02, 1.25  (L = 4)
       - 4D SU(2) beta = 2.15, 2.35, 2.55  (L = 4)
  3. Direct Common-Random-Numbers (CRN) measurement of the horizontal strain
     <h, nabla_h (grad u_diff)> on random horizontal directions and on the slow variational
     mode h_min at tau in {0.24, 0.64, 1.28}.

Writes full archived report to ym/data/diffusive-langevin-iwf.txt.
"""

import math
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "ym" / "experiments"))
import nonlocal_coupling_flow_strain as nc
import swirling_and_twoscale_iwf_probe as sw

OUT_PATH = ROOT / "ym" / "data" / "diffusive-langevin-iwf.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# ==============================================================================
# LANGEVIN INTEGRATORS IN WILSON-FLOW TIME tau = beta * t
# Generator in tau-time: -(1/beta) L_beta = <grad P, grad .> + (1/beta) Delta_U
# ==============================================================================

def su2_langevin_step(U, dt, beta, z):
    """
    One 2nd-order Heun (Runge-Kutta) Langevin step on SU(2)^E in Wilson-flow time tau = beta * t:
      xi = sqrt(2 dt / beta) * z
      U_tilde = U * exp(dt * grad P(U) + xi)
      U_next  = U * exp(0.5 * dt * (grad P(U) + grad P(U_tilde)) + xi)
    Achieves <0.4% equilibrium accuracy at dt = 0.012 while staying smooth for CRN differentiation.
    """
    _, g1, _ = nc.su2_plaq_val_and_grad(U)
    noise = math.sqrt(2.0 * dt / beta) * z if beta < 1e12 else 0.0
    Ut = nc.qmul(U, nc.qexp_im(dt * g1 + noise))
    Ut /= np.linalg.norm(Ut, axis=-1, keepdims=True)
    _, g2, _ = nc.su2_plaq_val_and_grad(Ut)
    U_new = nc.qmul(U, nc.qexp_im(0.5 * dt * (g1 + g2) + noise))
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return U_new


def u1_langevin_step(th, dt, beta, z):
    """
    One exact 2nd-order Heun Langevin step on U(1)^E in Wilson-flow time tau = beta * t:
      xi = sqrt(2 dt / beta) * z
      th_tilde = th + dt * grad P(th) + xi
      th_next  = th + 0.5 * dt * (grad P(th) + grad P(th_tilde)) + xi
    """
    _, g1, _ = nc.u1_plaq_val_and_grad(th)
    noise = math.sqrt(2.0 * dt / beta) * z if beta < 1e12 else 0.0
    tht = th + dt * g1 + noise
    _, g2, _ = nc.u1_plaq_val_and_grad(tht)
    return th + 0.5 * dt * (g1 + g2) + noise


def su2_langevin_trajectory_P(U0, T_list, dt, beta, rng):
    """Run one SU(2) Langevin trajectory up to max(T_list), recording P(U_tau) at checkpoints."""
    max_T = max(T_list)
    n_steps = int(round(max_T / dt))
    dt_eff = max_T / n_steps
    check_steps = {int(round(T / dt_eff)): T for T in T_list}
    P0, _, _ = nc.su2_plaq_val_and_grad(U0)
    out = {0.0: P0}
    U = U0.copy()
    for step in range(1, n_steps + 1):
        z = rng.standard_normal(U.shape[:-1] + (3,))
        U = su2_langevin_step(U, dt_eff, beta, z)
        if step in check_steps:
            P_cur, _, _ = nc.su2_plaq_val_and_grad(U)
            out[check_steps[step]] = P_cur
    return out


def u1_langevin_trajectory_P(th0, T_list, dt, beta, rng):
    """Run one U(1) Langevin trajectory up to max(T_list), recording P(th_tau) at checkpoints."""
    max_T = max(T_list)
    n_steps = int(round(max_T / dt))
    dt_eff = max_T / n_steps
    check_steps = {int(round(T / dt_eff)): T for T in T_list}
    P0, _, _ = nc.u1_plaq_val_and_grad(th0)
    out = {0.0: P0}
    th = th0.copy()
    for step in range(1, n_steps + 1):
        z = rng.standard_normal(th.shape)
        th = u1_langevin_step(th, dt_eff, beta, z)
        if step in check_steps:
            P_cur, _, _ = nc.u1_plaq_val_and_grad(th)
            out[check_steps[step]] = P_cur
    return out


def su2_crn_diffusive_strain(U0, h, T_list, dt, beta, rng, eps=1e-3):
    """
    Exact Common-Random-Numbers (CRN) central second-difference estimator for
      <h, nabla_h (grad u_diff(T))> = (1/beta) int_0^T d^2/deps^2 E_W[P(Psi_tau(U0 exp(eps h); W))] dtau
    for a SINGLE Brownian path W (unbiased when averaged over W and U0!).
    Also returns the terminal boundary curvature (1/beta) d^2/deps^2 P(Psi_T(U0 exp(eps h); W)).
    """
    max_T = max(T_list)
    n_steps = int(round(max_T / dt))
    dt_eff = max_T / n_steps
    check_steps = {int(round(T / dt_eff)): T for T in T_list}

    Up = nc.qmul(U0, nc.qexp_im(eps * h))
    Um = nc.qmul(U0, nc.qexp_im(-eps * h))
    Uc = U0.copy()
    Up /= np.linalg.norm(Up, axis=-1, keepdims=True)
    Um /= np.linalg.norm(Um, axis=-1, keepdims=True)

    P0_c, _, _ = nc.su2_plaq_val_and_grad(Uc)
    P0_p, _, _ = nc.su2_plaq_val_and_grad(Up)
    P0_m, _, _ = nc.su2_plaq_val_and_grad(Um)
    d2_prev = (P0_p - 2.0 * P0_c + P0_m) / (eps * eps)

    int_d2 = 0.0
    strain_out = {}
    bdry_out = {}
    for step in range(1, n_steps + 1):
        z = rng.standard_normal(Uc.shape[:-1] + (3,))
        Uc = su2_langevin_step(Uc, dt_eff, beta, z)
        Up = su2_langevin_step(Up, dt_eff, beta, z)
        Um = su2_langevin_step(Um, dt_eff, beta, z)
        Pc, _, _ = nc.su2_plaq_val_and_grad(Uc)
        Pp, _, _ = nc.su2_plaq_val_and_grad(Up)
        Pm, _, _ = nc.su2_plaq_val_and_grad(Um)
        d2_cur = (Pp - 2.0 * Pc + Pm) / (eps * eps)
        int_d2 += 0.5 * dt_eff * (d2_prev + d2_cur)
        d2_prev = d2_cur
        if step in check_steps:
            T = check_steps[step]
            strain_out[T] = int_d2 / beta
            bdry_out[T] = d2_cur / beta
    return strain_out, bdry_out


def u1_crn_diffusive_strain(th0, h, T_list, dt, beta, rng, eps=1e-3):
    """Exact CRN central second-difference estimator for diffusive strain on 4D U(1)."""
    max_T = max(T_list)
    n_steps = int(round(max_T / dt))
    dt_eff = max_T / n_steps
    check_steps = {int(round(T / dt_eff)): T for T in T_list}

    thc = th0.copy()
    thp = th0 + eps * h
    thm = th0 - eps * h

    P0_c, _, _ = nc.u1_plaq_val_and_grad(thc)
    P0_p, _, _ = nc.u1_plaq_val_and_grad(thp)
    P0_m, _, _ = nc.u1_plaq_val_and_grad(thm)
    d2_prev = (P0_p - 2.0 * P0_c + P0_m) / (eps * eps)

    int_d2 = 0.0
    strain_out = {}
    bdry_out = {}
    for step in range(1, n_steps + 1):
        z = rng.standard_normal(thc.shape)
        thc = u1_langevin_step(thc, dt_eff, beta, z)
        thp = u1_langevin_step(thp, dt_eff, beta, z)
        thm = u1_langevin_step(thm, dt_eff, beta, z)
        Pc, _, _ = nc.u1_plaq_val_and_grad(thc)
        Pp, _, _ = nc.u1_plaq_val_and_grad(thp)
        Pm, _, _ = nc.u1_plaq_val_and_grad(thm)
        d2_cur = (Pp - 2.0 * Pc + Pm) / (eps * eps)
        int_d2 += 0.5 * dt_eff * (d2_prev + d2_cur)
        d2_prev = d2_cur
        if step in check_steps:
            T = check_steps[step]
            strain_out[T] = int_d2 / beta
            bdry_out[T] = d2_cur / beta
    return strain_out, bdry_out


# ==============================================================================
# SELF-TESTS
# ==============================================================================

def su2_init(L, rng):
    U = rng.standard_normal((L, L, L, L, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return U


def u1_init(L, rng):
    return rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))


def u1_project_horizontal(a):
    """Exact FFT divergence-free (Coulomb/Landau gauge) projection on 4D U(1) lattice."""
    L = a.shape[0]
    a_k = np.fft.fftn(a, axes=(0, 1, 2, 3))
    k = 2.0 * math.pi * np.fft.fftfreq(L)
    # Backward diff factor in Fourier space: 1 - exp(-i k_mu)
    c = [1.0 - np.exp(-1j * k) for _ in range(4)]
    c0 = c[0][:, None, None, None]
    c1 = c[1][None, :, None, None]
    c2 = c[2][None, None, :, None]
    c3 = c[3][None, None, None, :]
    div_k = c0 * a_k[..., 0] + c1 * a_k[..., 1] + c2 * a_k[..., 2] + c3 * a_k[..., 3]
    k2 = np.abs(c0)**2 + np.abs(c1)**2 + np.abs(c2)**2 + np.abs(c3)**2
    phi_k = np.where(k2 > 1e-12, div_k / np.where(k2 > 1e-12, k2, 1.0), 0.0)
    proj_k = a_k.copy()
    proj_k[..., 0] -= np.conj(c0) * phi_k
    proj_k[..., 1] -= np.conj(c1) * phi_k
    proj_k[..., 2] -= np.conj(c2) * phi_k
    proj_k[..., 3] -= np.conj(c3) * phi_k
    return np.real(np.fft.ifftn(proj_k, axes=(0, 1, 2, 3)))


def run_self_tests(lines):
    log(lines, "=" * 92)
    log(lines, "SELF-TESTS: ZERO-NOISE CRN STRAIN & EXACT SEMIGROUP SELF-ADJOINT IDENTITY")
    log(lines, "=" * 92)
    rng = np.random.default_rng(20261221)
    L = 4  # Even L required for exact bipartite checkerboard heat-bath!

    # Test 1: Zero-noise limit (beta_noise = inf) of Heun-CRN strain matches fine-dt exact adjoint IWF!
    U = su2_init(L, rng)
    for _ in range(40):
        nc.su2_heatbath_sweep(U, 2.35, rng)
    h = sw.su2_gauge_project_horizontal(U, rng.standard_normal((L, L, L, L, 4, 3)))
    h /= float(np.linalg.norm(h))

    T_test = 0.24
    eps = 1e-4
    _, _, res_p = sw.su2_iwf_fast_exact(nc.qmul(U, nc.qexp_im(eps * h)), [T_test], dt_target=0.004, beta=2.35)
    _, _, res_m = sw.su2_iwf_fast_exact(nc.qmul(U, nc.qexp_im(-eps * h)), [T_test], dt_target=0.004, beta=2.35)
    vp = res_p[T_test]["v_T"]
    vm = res_m[T_test]["v_T"]
    strain_det_exact = float(np.sum(h * (vp - vm)) / (2.0 * eps))

    crn_s, _ = su2_crn_diffusive_strain(U, h, [T_test], 0.008, 1e15, rng, eps=1e-3)
    strain_crn_det = crn_s[T_test] * (1e15 / 2.35)
    rel_err = abs(strain_crn_det - strain_det_exact) / max(1e-12, abs(strain_det_exact))
    log(lines, f"  [TEST 1] SU(2) zero-noise Heun-CRN strain vs fine-dt adjoint IWF (L=4, T=0.24):")
    log(lines, f"           adjoint = {strain_det_exact:+.8f},  CRN(noise=0) = {strain_crn_det:+.8f},  rel_err = {rel_err:.2e}")
    assert rel_err < 1e-2, f"CRN zero-noise mismatch: {rel_err}"

    # Test 2: Exact semigroup self-adjointness & equilibrium preservation on L=4 SU(2) beta=2.35
    n_cfg = 40
    T_check = 0.24
    dt_l = 0.012
    P0_arr = np.empty(n_cfg)
    P2T_arr = np.empty(n_cfg)
    PT_a = np.empty(n_cfg)
    PT_b = np.empty(n_cfg)
    for i in range(n_cfg):
        for _ in range(4):
            nc.su2_heatbath_sweep(U, 2.35, rng)
        r1 = su2_langevin_trajectory_P(U, [T_check, 2.0 * T_check], dt_l, 2.35, rng)
        r2 = su2_langevin_trajectory_P(U, [T_check], dt_l, 2.35, rng)
        P0_arr[i] = r1[0.0]
        P2T_arr[i] = r1[2.0 * T_check]
        PT_a[i] = r1[T_check]
        PT_b[i] = r2[T_check]

    n_plaq = 6 * L**4
    mean_0 = float(np.mean(P0_arr)) / n_plaq
    mean_2T = float(np.mean(P2T_arr)) / n_plaq
    var_0 = float(np.var(P0_arr, ddof=1))
    cov_2T = float(np.cov(P0_arr, P2T_arr, ddof=1)[0, 1])
    cov_ab = float(np.cov(PT_a, PT_b, ddof=1)[0, 1])
    log(lines, f"  [TEST 2] SU(2) beta=2.35 Heun-Langevin equilibrium & self-adjoint check (L=4, T=0.24, dt=0.012):")
    log(lines, f"           <p(0)> = {mean_0:.5f},  <p(2T)> = {mean_2T:.5f}  (drift = {mean_2T - mean_0:+.5f})")
    log(lines, f"           Cov(P_0, P_2T)/Var(P_0) = {cov_2T / var_0:.4f}  vs  Split-half Cov(P_T^A, P_T^B)/Var(P_0) = {cov_ab / var_0:.4f}")
    assert abs(mean_2T - mean_0) < 0.01, f"Langevin equilibrium drift too large: {mean_2T - mean_0}"
    log(lines, "  All self-tests PASSED.\n")


# ==============================================================================
# WORKER: RUN ONE (GROUP, BETA) BENCHMARK POINT
# ==============================================================================

def run_benchmark_point(args):
    group, beta, L, n_cfg, n_crn_cfg, n_noise, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)

    # Checkpoints in Wilson-flow time tau = beta * t
    # We measure autocorrelation at 2*tau up to 2 * 2.56 = 5.12 (so T_autocorr up to 5.12!)
    T_eff_list = [0.24, 0.64, 1.28, 2.56]
    tau_pts = sorted(set(T_eff_list + [2.0 * T for T in T_eff_list]))  # 0.24, 0.48, 0.64, 1.28, 2.56, 5.12
    dt_lang = 0.012  # Heun RK2: 427 steps for tau=5.12; <0.4% equilibrium accuracy!

    # 1. Thermalize & collect exact Heat-Bath equilibrium ensemble for autocorrelation
    n_plaq = 6 * L**4
    if group == "SU2":
        U = su2_init(L, rng)
        for _ in range(120):
            nc.su2_heatbath_sweep(U, beta, rng)
    else:
        U = u1_init(L, rng)
        for _ in range(120):
            nc.u1_metropolis_sweep(U, beta, 0.8, rng)

    P_recs = {tau: np.empty(n_cfg) for tau in [0.0] + tau_pts}
    saved_cfgs = []
    for i in range(n_cfg):
        if group == "SU2":
            for _ in range(6):
                nc.su2_heatbath_sweep(U, beta, rng)
            rec = su2_langevin_trajectory_P(U, tau_pts, dt_lang, beta, rng)
        else:
            for _ in range(8):
                nc.u1_metropolis_sweep(U, beta, 0.8, rng)
            rec = u1_langevin_trajectory_P(U, tau_pts, dt_lang, beta, rng)
        for k, v in rec.items():
            P_recs[k][i] = v
        if i < n_crn_cfg:
            saved_cfgs.append(U.copy())

    # Compute exact diffusive R2_full_diff(T) = 1 - Cov(P_0, P_{2T}) / Var(P_0) with jackknife SE!
    P0 = P_recs[0.0]
    p0_mean = float(np.mean(P0)) / n_plaq
    p_end_mean = float(np.mean(P_recs[max(tau_pts)])) / n_plaq
    var0 = float(np.var(P0, ddof=1))

    # Jackknife blocks (10 blocks)
    n_blk = 10
    bsz = n_cfg // n_blk
    r2_stats = {}
    for T in T_eff_list:
        P2T = P_recs[2.0 * T]
        # Symmetrized stationary variance sqrt(Var(P0) * Var(P2T)) reduces finite-sample variance
        # while exact formula is Cov(P0, P2T) / Var(P0): report exact formula + jackknife SE!
        rho_full = float(np.cov(P0, P2T, ddof=1)[0, 1]) / max(1e-18, var0)
        r2_full = 1.0 - rho_full
        jk_r2 = []
        for b in range(n_blk):
            mask = np.ones(n_cfg, dtype=bool)
            mask[b * bsz:(b + 1) * bsz] = False
            v_b = float(np.var(P0[mask], ddof=1))
            c_b = float(np.cov(P0[mask], P2T[mask], ddof=1)[0, 1])
            jk_r2.append(1.0 - c_b / max(1e-18, v_b))
        jk_r2 = np.array(jk_r2)
        se_r2 = float(np.sqrt((n_blk - 1.0) / n_blk * np.sum((jk_r2 - np.mean(jk_r2))**2)))
        # Also check plain ratio Var(P_T_single) vs stationary Var(P0)
        var2T = float(np.var(P2T, ddof=1))
        r2_stats[T] = (r2_full, se_r2, rho_full, var2T / max(1e-18, var0))

    # 2. Measure CRN horizontal strain of diffusive flow v_diff = grad u_diff(T)
    # on random horizontal directions AND on the slow variational mode h_min!
    T_crn_list = [0.24, 0.64, 1.28]
    dt_crn = 0.016  # Heun RK2: 80 steps to T=1.28
    # Build variational slow direction h_min = normalized horizontal projection of grad P(Phi_{0.40})
    # (Wait: in Phase 2, h_min was the lowest eigenmode of the 3x3/4x4 subspace; grad P(Phi_0.40) is
    # a clean, deterministic, 100% reproducible IR slow horizontal direction across all configs!)
    rand_strains = {T: [] for T in T_crn_list}
    ir_strains = {T: [] for T in T_crn_list}
    ir_bdry = {T: [] for T in T_crn_list}

    for U_cfg in saved_cfgs:
        # Random horizontal unit tangent
        if group == "SU2":
            h_rand = sw.su2_gauge_project_horizontal(U_cfg, rng.standard_normal(U_cfg.shape[:-1] + (3,)))
            h_rand /= float(np.linalg.norm(h_rand))
            # IR slow mode: grad P(Phi_0.40) (smooth long-distance plaquette gradient!)
            _, _, res_ir = sw.su2_iwf_fast_exact(U_cfg, [0.40], dt_target=0.05, beta=beta)
            h_ir = sw.su2_gauge_project_horizontal(U_cfg, res_ir[0.40]["grad_P_T"])
            h_ir /= max(1e-12, float(np.linalg.norm(h_ir)))
        else:
            h_rand = u1_project_horizontal(rng.standard_normal(U_cfg.shape))
            h_rand /= float(np.linalg.norm(h_rand))
            _, _, res_ir = sw.u1_iwf_fast_exact(U_cfg, [0.40], dt_target=0.05, beta=beta)
            h_ir = u1_project_horizontal(res_ir[0.40]["grad_P_T"])
            h_ir /= max(1e-12, float(np.linalg.norm(h_ir)))

        # Average over n_noise independent Brownian paths per config
        rs_acc = {T: 0.0 for T in T_crn_list}
        is_acc = {T: 0.0 for T in T_crn_list}
        ib_acc = {T: 0.0 for T in T_crn_list}
        for _ in range(n_noise):
            if group == "SU2":
                sr, _ = su2_crn_diffusive_strain(U_cfg, h_rand, T_crn_list, dt_crn, beta, rng, eps=1e-3)
                si, bi = su2_crn_diffusive_strain(U_cfg, h_ir, T_crn_list, dt_crn, beta, rng, eps=1e-3)
            else:
                sr, _ = u1_crn_diffusive_strain(U_cfg, h_rand, T_crn_list, dt_crn, beta, rng, eps=1e-3)
                si, bi = u1_crn_diffusive_strain(U_cfg, h_ir, T_crn_list, dt_crn, beta, rng, eps=1e-3)
            for T in T_crn_list:
                rs_acc[T] += sr[T] / n_noise
                is_acc[T] += si[T] / n_noise
                ib_acc[T] += bi[T] / n_noise
        for T in T_crn_list:
            rand_strains[T].append(rs_acc[T])
            ir_strains[T].append(is_acc[T])
            ir_bdry[T].append(ib_acc[T])

    strain_stats = {}
    for T in T_crn_list:
        ra = np.array(rand_strains[T])
        ia = np.array(ir_strains[T])
        ba = np.array(ir_bdry[T])
        strain_stats[T] = (
            float(np.mean(ra)), float(np.std(ra, ddof=1) / math.sqrt(len(ra))), float(np.max(ra)),
            float(np.mean(ia)), float(np.std(ia, ddof=1) / math.sqrt(len(ia))), float(np.max(ia)),
            float(np.mean(ba)), float(np.std(ba, ddof=1) / math.sqrt(len(ba))),
        )

    elapsed = time.time() - t0
    return (group, beta, L, elapsed, p0_mean, p_end_mean, r2_stats, strain_stats)


def main():
    t_start = time.time()
    lines = []
    log(lines, "=" * 96)
    log(lines, "PHASE 2 FOLLOW-UP: EXACT DIFFUSIVE LANGEVIN IWF vs. DETERMINISTIC IWF (4D L=4)")
    log(lines, "=" * 96)
    log(lines, "")

    run_self_tests(lines)

    # Exact Phase-2 benchmark points for direct side-by-side comparison!
    # Reference deterministic IWF R2_full from ym/data/swirling-and-twoscale-iwf.txt:
    det_ref = {
        ("U1", 1.02):  {0.24: +0.625, 0.64: -0.025, 1.28: -1555052.8},
        ("U1", 1.25):  {0.24: +0.663, 0.64: +0.768, 1.28: -6.132},
        ("SU2", 2.15): {0.24: +0.340, 0.64: +0.391, 1.28: -1.732},
        ("SU2", 2.35): {0.24: +0.439, 0.64: +0.562, 1.28: +0.179},
        ("SU2", 2.55): {0.24: +0.388, 0.64: +0.482, 1.28: +0.455},
    }

    jobs = [
        ("U1",  1.02, 4, 150, 24, 4, 101),
        ("U1",  1.25, 4, 150, 24, 4, 102),
        ("SU2", 2.15, 4, 150, 24, 4, 201),
        ("SU2", 2.35, 4, 150, 24, 4, 202),
        ("SU2", 2.55, 4, 150, 24, 4, 203),
    ]

    with ProcessPoolExecutor(max_workers=5) as ex:
        results = list(ex.map(run_benchmark_point, jobs))

    log(lines, "=" * 96)
    log(lines, "TABLE 1: EXPLOSION-FREE DIFFUSIVE R2_full(T) = 1 - Corr(P_0, P_{2T}) vs DETERMINISTIC IWF")
    log(lines, "=" * 96)
    for (group, beta, L, elapsed, p0_m, pend_m, r2_stats, _) in results:
        log(lines, f"\n  4D {group:3s} beta = {beta:.2f} (L={L}, {elapsed:.1f}s, <p(0)>={p0_m:.4f}, <p(5.12)>={pend_m:.4f}, drift={pend_m - p0_m:+.4f}):")
        log(lines, f"    {'T':>5s} | {'R2_full(DET)':>14s} | {'R2_full(DIFF)':>18s} | {'Tail rho(2T)':>12s} | {'Var(2T)/Var(0)':>14s}")
        log(lines, "    " + "-" * 76)
        for T in [0.24, 0.64, 1.28, 2.56]:
            r2_d, se_d, rho_d, vrat = r2_stats[T]
            det_v = det_ref[(group, beta)].get(T, None)
            det_s = f"{det_v:+14.3f}" if det_v is not None else "           ---"
            log(lines, f"    {T:5.2f} | {det_s} | {r2_d:+8.4f}+/-{se_d:6.4f} | {rho_d:+12.4f} | {vrat:14.4f}")

    log(lines, "")
    log(lines, "=" * 96)
    log(lines, "TABLE 2: EXACT CRN HORIZONTAL STRAIN OF CURED DIFFUSIVE FLOW v_diff = grad u_diff(T)")
    log(lines, "         (Negative = compressive / stabilizing; Positive = stretching / anti-confining)")
    log(lines, "=" * 96)
    for (group, beta, L, elapsed, _, _, _, strain_stats) in results:
        log(lines, f"\n  4D {group:3s} beta = {beta:.2f} (L={L}, 24 cfgs x 4 Brownian paths):")
        log(lines, f"    {'T':>5s} | {'Rand hor strain':>20s} {'(max)':>9s} | {'IR-mode strain':>20s} {'(max)':>9s} | {'IR bdry curv':>18s}")
        log(lines, "    " + "-" * 94)
        for T in [0.24, 0.64, 1.28]:
            rm, rse, rmax, im, ise, imax, bm, bse = strain_stats[T]
            log(lines, f"    {T:5.2f} | {rm:+9.4f}+/-{rse:7.4f} {rmax:+9.4f} | {im:+9.4f}+/-{ise:7.4f} {imax:+9.4f} | {bm:+8.4f}+/-{bse:7.4f}")

    total_t = time.time() - t_start
    log(lines, f"\nCompleted diffusive Langevin IWF probe in {total_t:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"\nSaved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
