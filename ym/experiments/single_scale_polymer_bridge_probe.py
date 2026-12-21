#!/usr/bin/env python3
"""
Phase 3 Probe: Single-Physical-Scale Coarse-Blocking Bridge into the Polymer Basin
==================================================================================

Maps the exact bridge between the two known rigorous islands of 4D Yang-Mills:
  - Island A (Weak-Coupling Small-Field Balaban Island): small large-field fraction f_LF << 1%
  - Island B (Strong-Coupling Polymer / Dobrushin / KP Basin):
      * Literal 4D SU(2) Otto-Reznikoff / Barta-Darboux gap: beta_eff < 0.1925 (0.2122)
      * 4D Self-Reproducing KP threshold (scale_step.lean): mu_eff = -log(<p>) >= log(16) = 2.773
      * Thermal corridor / rectangular contrast ratio (scale_anomaly & physical-purity.md)

Implements EXACT gauge-covariant 2^k blocking on 4D lattices (8^4 -> 4^4 -> 2^4), matching
multiscale_polymer/exact_blocking.lean (torusBlockTransport) and Balaban/APE staple blocking:
  - Compares pure 4D SU(2) across strong -> crossover -> scaling -> weak-coupling frozen mimic
    (beta = 1.80, 2.00, 2.15, 2.30, 2.45, 2.60, 3.00, 3.60)
  - Against 4D U(1) negative control (beta = 0.85 confined, 0.98, 1.02, 1.15, 1.30 Coulomb)

Measures at every blocking scale k = 0, 1, 2:
  1. Mean coarse plaquette <p^(k)> and exact running effective coupling beta_eff^(k)
     (inverted via exact Bessel ratio I_2(2b)/I_1(2b) on SU(2), I_1(b)/I_0(b) on U(1))
  2. One-step RG drift Delta_beta(k -> k+1) = beta_eff^(k) - beta_eff^(k+1)
     (direct test of scale_step.lean curvature_rg_enters_universal_basin vs abelian_never_enters_basin!)
  3. Effective polymer mass margin mu_eff^(k) = -log(<p^(k)>) vs log(16) = 2.773
  4. Large-field fraction f_LF^(k) = P(Re W_p^(k) < 0.5) (pinpointing where small-field island ends!)
  5. Coarse nearest-neighbor plaquette correlation rho_nn^(k) and non-Gaussian GTG ratio R_GTG^(k)
  6. Direct finite-box (L vs 2L) thermal-corridor shift Delta p = <p>_L - <p>_{2L} and bulk-cancelled
     specific-heat defect Delta C = 16 Var_L(E) - Var_{2L}(E)!

Writes full archived report to ym/data/single-scale-polymer-bridge.txt.
"""

import math
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import iv

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "ym" / "experiments"))
import nonlocal_coupling_flow_strain as nc

OUT_PATH = ROOT / "ym" / "data" / "single-scale-polymer-bridge.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# ==============================================================================
# EXACT EFFECTIVE COUPLING INVERSION (BESSEL RATIOS)
# ==============================================================================

def su2_single_plaq_mean(beta):
    if beta < 1e-9:
        return 0.5 * beta
    return float(iv(2, 2.0 * beta) / iv(1, 2.0 * beta))


def u1_single_plaq_mean(beta):
    if beta < 1e-9:
        return 0.5 * beta
    return float(iv(1, beta) / iv(0, beta))


def invert_beta_eff(p_val, is_su2):
    """Exact monotone inversion of <p>(beta_eff) = p_val via bisection."""
    if p_val <= 1e-9:
        return 0.0
    if p_val >= 1.0 - 1e-9:
        return 1e4
    fn = su2_single_plaq_mean if is_su2 else u1_single_plaq_mean
    lo, hi = 0.0, 200.0
    while fn(hi) < p_val and hi < 1e5:
        hi *= 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if fn(mid) < p_val:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ==============================================================================
# EXACT GAUGE-COVARIANT 2x BLOCKING (BALABAN / APE & STRAIGHT PARALLEL TRANSPORT)
# ==============================================================================

def su2_block_2x(U, alpha=0.25):
    """
    Exact gauge-covariant 2x blocking map U (L^4, 4, 4) -> V ((L/2)^4, 4, 4):
      - Straight 2-link transport: U_mu(2x) * U_mu(2x + mu)
      - 6 bent 4-link parallel paths (+-nu):
          U_nu(2x) * U_mu(2x+nu) * U_mu(2x+nu+mu) * U_nu(2x+2mu)^*
          U_nu(2x-nu)^* * U_mu(2x-nu) * U_mu(2x-nu+mu) * U_nu(2x+2mu-nu)
      - Projected back onto SU(2) = S^3 by exact quaternion normalization!
    Strictly gauge-covariant: V(g U) = g(2x) V(U) g(2(x+mu))^* for EVERY 4D gauge g(x)!
    """
    L = U.shape[0]
    assert L % 2 == 0
    Lc = L // 2
    V = np.empty((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    sl = (slice(0, L, 2), slice(0, L, 2), slice(0, L, 2), slice(0, L, 2))
    for mu in range(4):
        Umu = U[..., mu, :]
        Umu_p = np.roll(Umu, -1, axis=mu)
        straight = nc.qmul(Umu, Umu_p)  # 2-link straight path starting at every fine x
        acc = straight.copy()
        if alpha > 0.0:
            for nu in range(4):
                if nu == mu:
                    continue
                Unu = U[..., nu, :]
                # +nu path: Unu(x) * straight(x+nu) * Unu(x+2mu)^*
                fwd = nc.qmul(nc.qmul(Unu, np.roll(straight, -1, axis=nu)),
                              nc.qconj(np.roll(Unu, -2, axis=mu)))
                # -nu path: Unu(x-nu)^* * straight(x-nu) * Unu(x+2mu-nu)
                bwd = nc.qmul(nc.qmul(nc.qconj(np.roll(Unu, +1, axis=nu)),
                                      np.roll(straight, +1, axis=nu)),
                              np.roll(np.roll(Unu, -2, axis=mu), +1, axis=nu))
                acc += alpha * (fwd + bwd)
        sub = acc[sl]
        nrm = np.linalg.norm(sub, axis=-1, keepdims=True)
        V[..., mu, :] = sub / np.where(nrm > 1e-14, nrm, 1.0)
    return V


def u1_block_2x(theta, alpha=0.25):
    """Exact gauge-covariant 2x blocking map on 4D U(1) using complex phasor average."""
    L = theta.shape[0]
    assert L % 2 == 0
    Lc = L // 2
    out = np.empty((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    sl = (slice(0, L, 2), slice(0, L, 2), slice(0, L, 2), slice(0, L, 2))
    for mu in range(4):
        tm = theta[..., mu]
        straight = tm + np.roll(tm, -1, axis=mu)
        acc = np.exp(1j * straight)
        if alpha > 0.0:
            for nu in range(4):
                if nu == mu:
                    continue
                tn = theta[..., nu]
                fwd = tn + np.roll(straight, -1, axis=nu) - np.roll(tn, -2, axis=mu)
                bwd = -np.roll(tn, +1, axis=nu) + np.roll(straight, +1, axis=nu) + np.roll(np.roll(tn, -2, axis=mu), +1, axis=nu)
                acc += alpha * (np.exp(1j * fwd) + np.exp(1j * bwd))
        out[..., mu] = np.angle(acc[sl])
    return out


# ==============================================================================
# COARSE OBSERVABLES: PLAQUETTE, LARGE-FIELD FRACTION, NN CORR, COARSE GTG RATIO
# ==============================================================================

def su2_lattice_diagnostics(U):
    """Return (p_mean, f_large_field, nn_prod_mean, gtg_C, gtg_D, total_P) on lattice U."""
    L = U.shape[0]
    plaqs = []  # list of 6 arrays of shape (L^4, 4) for each plane (mu < nu)
    for mu in range(4):
        for nu in range(mu + 1, 4):
            W = nc.qmul(
                nc.qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu)),
                nc.qmul(nc.qconj(np.roll(U[..., mu, :], -1, axis=nu)), nc.qconj(U[..., nu, :]))
            )
            plaqs.append(W)
    W_all = np.stack(plaqs, axis=-2)  # (L^4, 6, 4)
    re_W = W_all[..., 0]
    p_mean = float(np.mean(re_W))
    total_P = float(np.sum(re_W))
    f_lf = float(np.mean(re_W < 0.5))
    # Nearest-neighbor plaquette product (coplanar shift by +mu along plane (mu, nu))
    nn_vals = []
    idx = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            r = re_W[..., idx]
            nn_vals.append(float(np.mean(r * np.roll(r, -1, axis=mu))))
            nn_vals.append(float(np.mean(r * np.roll(r, -1, axis=nu))))
            idx += 1
    nn_prod = float(np.mean(nn_vals))
    # Site-based GTG commutator C = avg_{a<b} (2 |Im P_a x Im P_b|^2) and D = avg_a (1 - Re P_a)
    D_val = float(np.mean(1.0 - re_W))
    c_acc = 0.0
    n_pairs = 0
    for a in range(6):
        for b in range(a + 1, 6):
            c_acc += float(np.mean(2.0 * np.sum(np.cross(W_all[..., a, 1:], W_all[..., b, 1:]) ** 2, axis=-1)))
            n_pairs += 1
    C_val = c_acc / n_pairs
    return p_mean, f_lf, nn_prod, C_val, D_val, total_P


def u1_lattice_diagnostics(theta):
    """Return (p_mean, f_large_field, nn_prod_mean, gtg_C=0, gtg_D, total_P) on 4D U(1)."""
    re_list = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            ang = theta[..., mu] + np.roll(theta[..., nu], -1, axis=mu) - np.roll(theta[..., mu], -1, axis=nu) - theta[..., nu]
            re_list.append(np.cos(ang))
    re_W = np.stack(re_list, axis=-1)
    p_mean = float(np.mean(re_W))
    total_P = float(np.sum(re_W))
    f_lf = float(np.mean(re_W < 0.5))
    nn_vals = []
    idx = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            r = re_W[..., idx]
            nn_vals.append(float(np.mean(r * np.roll(r, -1, axis=mu))))
            nn_vals.append(float(np.mean(r * np.roll(r, -1, axis=nu))))
            idx += 1
    nn_prod = float(np.mean(nn_vals))
    D_val = float(np.mean(1.0 - re_W))
    return p_mean, f_lf, nn_prod, 0.0, D_val, total_P


# ==============================================================================
# SELF-TEST: EXACT 4D GAUGE COVARIANCE OF 2x BLOCKING & BESSEL INVERSION
# ==============================================================================

def run_self_tests(lines):
    log(lines, "=" * 96)
    log(lines, "SECTION 1: EXACT SELF-TESTS (GAUGE COVARIANCE OF 2x BLOCKING & BESSEL INVERSION)")
    log(lines, "=" * 96)
    rng = np.random.default_rng(20261222)
    L = 4
    U = rng.standard_normal((L, L, L, L, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    g = rng.standard_normal((L, L, L, L, 4))
    g /= np.linalg.norm(g, axis=-1, keepdims=True)
    Ug = np.empty_like(U)
    for mu in range(4):
        Ug[..., mu, :] = nc.qmul(nc.qmul(g, U[..., mu, :]), nc.qconj(np.roll(g, -1, axis=mu)))
    sl = (slice(0, L, 2), slice(0, L, 2), slice(0, L, 2), slice(0, L, 2))
    gc = g[sl]
    for alpha in [0.0, 0.25]:
        V = su2_block_2x(U, alpha=alpha)
        Vg = su2_block_2x(Ug, alpha=alpha)
        Vg_exp = np.empty_like(V)
        for mu in range(4):
            Vg_exp[..., mu, :] = nc.qmul(nc.qmul(gc, V[..., mu, :]), nc.qconj(np.roll(gc, -1, axis=mu)))
        err = float(np.max(np.abs(Vg - Vg_exp)))
        log(lines, f"  [SU(2)] Exact 4D gauge covariance of 2x blocking (alpha={alpha:.2f}) err = {err:.3e}")
        assert err < 1e-13
    # U(1) gauge covariance
    th = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
    phi = rng.uniform(-math.pi, math.pi, size=(L, L, L, L))
    thg = np.empty_like(th)
    for mu in range(4):
        thg[..., mu] = th[..., mu] + phi - np.roll(phi, -1, axis=mu)
    V_u1 = u1_block_2x(th, alpha=0.25)
    Vg_u1 = u1_block_2x(thg, alpha=0.25)
    phic = phi[sl]
    err_u1 = 0.0
    for mu in range(4):
        diff = np.angle(np.exp(1j * (Vg_u1[..., mu] - (V_u1[..., mu] + phic - np.roll(phic, -1, axis=mu)))))
        err_u1 = max(err_u1, float(np.max(np.abs(diff))))
    log(lines, f"  [U(1) ] Exact 4D gauge covariance of 2x blocking (alpha=0.25) err = {err_u1:.3e}")
    assert err_u1 < 1e-13
    # Bessel inversion check
    for b_test in [0.15, 1.2, 2.35]:
        b_rec_s = invert_beta_eff(su2_single_plaq_mean(b_test), True)
        b_rec_u = invert_beta_eff(u1_single_plaq_mean(b_test), False)
        assert abs(b_rec_s - b_test) < 1e-8 and abs(b_rec_u - b_test) < 1e-8
    log(lines, "  [PASS] All blocking gauge-covariance and Bessel inversion checks passed!\n")


# ==============================================================================
# WORKER: 8^4 -> 4^4 -> 2^4 BLOCKING TOWER + MATCHED (4^4 vs 8^4) CORRIDOR CHECK
# ==============================================================================

def run_blocking_beta(args):
    theory, beta, n_therm, n_meas, n_skip, seed = args
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")
    t0 = time.time()

    # Run BOTH L=8 (for 8->4->2 blocking AND 8^4 corridor) AND L=4 (for direct 4^4 vs 8^4 finite-size defect!)
    L_big, L_sml = 8, 4
    if is_su2:
        U8 = np.zeros((L_big, L_big, L_big, L_big, 4, 4)); U8[..., 0] = 1.0
        U4 = np.zeros((L_sml, L_sml, L_sml, L_sml, 4, 4)); U4[..., 0] = 1.0
        for _ in range(n_therm):
            nc.su2_heatbath_sweep(U8, beta, rng)
            nc.su2_heatbath_sweep(U4, beta, rng)
    else:
        U8 = rng.uniform(-math.pi, math.pi, size=(L_big, L_big, L_big, L_big, 4))
        U4 = rng.uniform(-math.pi, math.pi, size=(L_sml, L_sml, L_sml, L_sml, 4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm):
            nc.u1_metropolis_sweep(U8, beta, eps_mc, rng)
            nc.u1_metropolis_sweep(U4, beta, eps_mc, rng)

    # Track BOTH alpha=0.25 (Balaban/APE smoothed blocking) AND alpha=0.0 (straight transport)
    stats = {alpha: {k: {"p": [], "lf": [], "nn": [], "C": [], "D": []} for k in [0, 1, 2]}
             for alpha in [0.25, 0.0]}
    P8_list, P4_list = [], []

    for _ in range(n_meas):
        for _ in range(n_skip):
            if is_su2:
                nc.su2_heatbath_sweep(U8, beta, rng)
                nc.su2_heatbath_sweep(U4, beta, rng)
            else:
                nc.u1_metropolis_sweep(U8, beta, eps_mc, rng)
                nc.u1_metropolis_sweep(U4, beta, eps_mc, rng)

        d4 = su2_lattice_diagnostics(U4) if is_su2 else u1_lattice_diagnostics(U4)
        P4_list.append(d4[5])

        d8_0 = su2_lattice_diagnostics(U8) if is_su2 else u1_lattice_diagnostics(U8)
        P8_list.append(d8_0[5])

        for alpha in [0.25, 0.0]:
            for key, val in zip(["p", "lf", "nn", "C", "D"], d8_0[:5]):
                stats[alpha][0][key].append(val)
            V1 = su2_block_2x(U8, alpha=alpha) if is_su2 else u1_block_2x(U8, alpha=alpha)
            d1 = su2_lattice_diagnostics(V1) if is_su2 else u1_lattice_diagnostics(V1)
            for key, val in zip(["p", "lf", "nn", "C", "D"], d1[:5]):
                stats[alpha][1][key].append(val)
            V2 = su2_block_2x(V1, alpha=alpha) if is_su2 else u1_block_2x(V1, alpha=alpha)
            d2 = su2_lattice_diagnostics(V2) if is_su2 else u1_lattice_diagnostics(V2)
            for key, val in zip(["p", "lf", "nn", "C", "D"], d2[:5]):
                stats[alpha][2][key].append(val)

    # Summarize finite-box shift and bulk-cancelled heat-capacity defect (4^4 vs 8^4)
    P4 = np.array(P4_list); P8 = np.array(P8_list)
    p4_m = float(np.mean(P4)) / (6 * L_sml ** 4)
    p8_m = float(np.mean(P8)) / (6 * L_big ** 4)
    dp_48 = p4_m - p8_m
    dp_se = math.sqrt(float(np.var(P4 / (6 * L_sml ** 4), ddof=1)) / n_meas +
                      float(np.var(P8 / (6 * L_big ** 4), ddof=1)) / n_meas)
    var4 = float(np.var(P4, ddof=1))
    var8 = float(np.var(P8, ddof=1))
    # Bulk-cancelled defect: 16 * Var(P_4) - Var(P_8) normalized per 8^4 plaquette!
    c_def = (16.0 * var4 - var8) / (6 * L_big ** 4)
    # Ratio Var(P_8) / (16 * Var(P_4)) == 1 if purely extensive!
    ext_rat = var8 / max(16.0 * var4, 1e-18)

    elapsed = time.time() - t0
    lines = [
        f"\n  4D {theory} beta = {beta:.2f}  ({elapsed:.1f}s | Delta_p(4-8)={dp_48:+.5f}+/-{dp_se:.5f}, "
        f"Var8/(16*Var4)={ext_rat:.3f}, bulk_def/plq={c_def:+.4f}):"
    ]
    for alpha, label in [(0.25, "Balaban/APE 2x (alpha=0.25)"), (0.0, "Straight 2x (alpha=0.00)")]:
        lines.append(f"    [{label}]")
        lines.append(f"    {'k (L_k)':>8} | {'<p^(k)>':>9} | {'beta_eff':>8} | {'d_beta':>8} | {'mu_eff':>7} | {'f_LF':>7} | {'rho_nn':>7} | {'R_GTG':>7} | {'Basin?':>12}")
        lines.append("    " + "-" * 94)
        prev_b = None
        for k, Lk in [(0, 8), (1, 4), (2, 2)]:
            st = stats[alpha][k]
            pm = float(np.mean(st["p"]))
            lf = float(np.mean(st["lf"]))
            nn = float(np.mean(st["nn"]))
            C = float(np.mean(st["C"]))
            D = float(np.mean(st["D"]))
            beff = invert_beta_eff(pm, is_su2)
            db_str = "---" if prev_b is None else f"{prev_b - beff:+8.3f}"
            prev_b = beff
            mu_eff = -math.log(max(pm, 1e-12)) if pm > 0 else 99.0
            # Connected nearest-neighbor correlation: (<p_1 p_2> - <p>^2) / Var(p_single)
            # Approx Var(p_single) using 1/4 for SU(2) rough normalization, or raw cov = nn - pm^2:
            cov_nn = nn - pm ** 2
            r_gtg = (C / (D ** 2)) if (is_su2 and D > 1e-12) else 0.0
            if beff < 0.2122 and is_su2:
                status = "DOBRUSHIN!"
            elif mu_eff >= math.log(16.0):
                status = "KP_4D!"
            elif lf < 0.01:
                status = "SMALL-FLD"
            else:
                status = "MIDDLE-GAP"
            lines.append(
                f"    k={k} ({Lk}^4) | {pm:+9.5f} | {beff:8.3f} | {db_str:>8} | {mu_eff:7.3f} | "
                f"{lf:7.4f} | {cov_nn:+7.4f} | {r_gtg:7.3f} | {status:>12}"
            )
    return theory, beta, lines


def main():
    t0 = time.time()
    lines = []
    run_self_tests(lines)

    # Run all 11 jobs (7 SU(2) + 4 U(1)) in parallel across 8 workers!
    su2_betas = [1.80, 2.00, 2.15, 2.30, 2.45, 2.60, 3.20]
    u1_betas = [0.85, 0.98, 1.02, 1.25]
    tasks = (
        [("SU(2)", b, 60, 80, 2, 20261260 + 17 * i) for i, b in enumerate(su2_betas)] +
        [("U(1)",  b, 80, 80, 3, 20261280 + 17 * i) for i, b in enumerate(u1_betas)]
    )

    with ProcessPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(run_blocking_beta, tasks))

    for th_hdr in ["SU(2)", "U(1)"]:
        log(lines, "=" * 98)
        log(lines, f"4D {th_hdr} EXACT 2^k COARSE-BLOCKING BRIDGE (8^4 -> 4^4 -> 2^4) & (4^4 vs 8^4) CORRIDOR")
        log(lines, "=" * 98)
        for th, _b, blk in results:
            if th == th_hdr:
                for ln in blk:
                    log(lines, ln)

    log(lines, f"\nCompleted Phase 3 single-scale polymer bridge probe in {time.time() - t0:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}")


if __name__ == "__main__":
    main()
