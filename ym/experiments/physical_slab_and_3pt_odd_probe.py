#!/usr/bin/env python3
"""
Phase 5 Probe: Physical-Width Renormalized Odd Slabs, Spin-2 Shear, & 3-Point Non-Abelian Lock
==============================================================================================

Directly tests the three surviving hypotheses of Thread 2 (Idea 3 of the overnight plan):
  1. CONSTANT PHYSICAL SLAB WIDTH & SEPARATION SCALING:
     Compares (beta=2.15, h=1, t_s=1) vs (beta=2.45, h=2, t_s=2) on 12 x 6^3 lattices with heavy
     strictly-3D spatial Wilson flow smearing (t_3D = 0.80, preserving exact reflection positivity!)
     against 4D U(1) Coulomb (beta=1.01, 1.25) AND weak-coupling UV/conformal mimic SU(2) beta=3.20!
  2. SPIN-2 TRACELESS SHEAR CHANNEL (2++):
     Tests traceless anisotropic stress T_{11} - T_{22} = P_{01} - P_{12} (zero overlap with 0++!)
     paired against BOTH spin-2 Action trials (P_{01} - P_{12}, raw + flowed) AND purely non-Abelian
     spin-2 GTG commutator trials (|P_{01} x P_{02}|^2 - |P_{02} x P_{12}|^2, raw + flowed)!
  3. 3-POINT NONLINEAR STRESS-PAIR ODD RESPONSE (breaking all 2-point UV twins, moment-twins.md):
     Measures the odd-slab capture of the quadratic/3-point stress insertion:
       A^{(3pt)}_{t_s} = (1/2) * [ (O_c(+t_s))^2 - (O_c(-t_s))^2 ]
     testing whether quartic non-Abelian GTG commutators W_gtg (~ g^4 F^4) unlock a GENUINE
     orthogonal Schur-complement GTG gain over quadratic Action trials W_act (~ F^2) in the 3-point
     nonlinear stress channel, even though they were collinear in the 2-point linear channel!

All scores use exact paired-block zero-bias split-half cross-validation +/- jackknife SEs.
Writes full archived report to ym/data/physical-slab-and-3pt-odd.txt.
"""

import math
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "ym" / "experiments"))
import dynamical_gtg_odd_slab_probe as dgtg

OUT_PATH = ROOT / "ym" / "data" / "physical-slab-and-3pt-odd.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# ==============================================================================
# 3D SITE DENSITIES: 0++ SCALAR (ACT, GTG) & 2++ SPIN-2 SHEAR (ACT, GTG)
# ==============================================================================

def su2_all_trial_densities(X, t_flow=0.50, n_steps=10):
    """
    Returns array of shape (8, L, L, L):
      Scalar 0++ (channels 0..3):
        [0] act0_raw   : (1-Re P01) + (1-Re P02) + (1-Re P12)
        [1] act0_flow  : flowed version
        [2] gtg0_raw   : (2/3) * (|P01xP02|^2 + |P01xP12|^2 + |P02xP12|^2)
        [3] gtg0_flow  : flowed version
      Spin-2 Shear 2++ (channels 4..7, strictly orthogonal to 0++ by cubic symmetry!):
        [4] act2_raw   : (1-Re P01) - (1-Re P12) = Re P12 - Re P01
        [5] act2_flow  : flowed version
        [6] gtg2_raw   : 2*(|P01xP02|^2 - |P02xP12|^2)
        [7] gtg2_flow  : flowed version
    """
    def eval_slice(Y):
        P = dgtg.su2_3d_based_plaquettes(Y)  # (..., 3, 4) for (01, 02, 12)
        e0 = 1.0 - P[..., 0, 0]
        e1 = 1.0 - P[..., 1, 0]
        e2 = 1.0 - P[..., 2, 0]
        c01 = 2.0 * np.sum(np.cross(P[..., 0, 1:], P[..., 1, 1:]) ** 2, axis=-1)
        c02 = 2.0 * np.sum(np.cross(P[..., 0, 1:], P[..., 2, 1:]) ** 2, axis=-1)
        c12 = 2.0 * np.sum(np.cross(P[..., 1, 1:], P[..., 2, 1:]) ** 2, axis=-1)
        return (e0 + e1 + e2), (c01 + c02 + c12) / 3.0, (e0 - e2), (c01 - c12)

    a0_r, g0_r, a2_r, g2_r = eval_slice(X)
    Xf = dgtg.su2_3d_wilson_flow(X, t_flow, n_steps)
    a0_f, g0_f, a2_f, g2_f = eval_slice(Xf)
    return np.stack([a0_r, a0_f, g0_r, g0_f, a2_r, a2_f, g2_r, g2_f], axis=0)


def u1_all_trial_densities(X, t_flow=0.50, n_steps=10):
    """For 4D U(1), all GTG channels [2,3,6,7] are IDENTICALLY ZERO."""
    def eval_slice(Y):
        es = []
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            ang = Y[..., i] + np.roll(Y[..., j], -1, axis=i) - np.roll(Y[..., i], -1, axis=j) - Y[..., j]
            es.append(1.0 - np.cos(ang))
        return (es[0] + es[1] + es[2]), (es[0] - es[2])

    a0_r, a2_r = eval_slice(X)
    Xf = X.copy()
    dt = t_flow / n_steps
    for _ in range(n_steps):
        g = np.zeros_like(Xf)
        for i in range(3):
            for j in range(3):
                if j == i:
                    continue
                a1 = Xf[..., i] + np.roll(Xf[..., j], -1, axis=i) - np.roll(Xf[..., i], -1, axis=j) - Xf[..., j]
                a2 = Xf[..., i] - np.roll(np.roll(Xf[..., j], -1, axis=i), +1, axis=j) - np.roll(Xf[..., i], +1, axis=j) + np.roll(Xf[..., j], +1, axis=j)
                g[..., i] += -np.sin(a1) - np.sin(a2)
        Xf = Xf + dt * g
    a0_f, a2_f = eval_slice(Xf)
    z = np.zeros_like(a0_r)
    return np.stack([a0_r, a0_f, z, z, a2_r, a2_f, z, z], axis=0)


def odd_trials_8(X0, S, is_su2, t_flow=0.50, n_steps=10):
    if is_su2:
        snorm = float(np.max(np.linalg.norm(S, axis=-1)))
        if snorm < 1e-15:
            return np.zeros((8,) + X0.shape[:3])
        eps = 1e-5 / snorm
        fp = su2_all_trial_densities(dgtg.qmul(X0, dgtg.qexp_im(eps * S)), t_flow, n_steps)
        fm = su2_all_trial_densities(dgtg.qmul(X0, dgtg.qexp_im(-eps * S)), t_flow, n_steps)
        return (fp - fm) / (2.0 * eps)
    else:
        snorm = float(np.max(np.abs(S)))
        if snorm < 1e-15:
            return np.zeros((8,) + X0.shape[:3])
        eps = 1e-5 / snorm
        fp = u1_all_trial_densities(X0 + eps * S, t_flow, n_steps)
        fm = u1_all_trial_densities(X0 - eps * S, t_flow, n_steps)
        return (fp - fm) / (2.0 * eps)


def stress_observables_slice(cfg, t, is_su2, t_flow=0.80, n_steps=16):
    """
    Strictly 3D-smeared single-slice reflection-positive observables:
      - O0_sum: zero-momentum scalar stress sum_x E_flow(t, x) / sqrt(V3)
      - O2_sum: zero-momentum spin-2 shear sum_x (E01_flow - E12_flow)(t, x) / sqrt(V3)
      - O_loc_sq: local energy density squared sum_x (E_flow(t, x) - <E_flow>)^2 (assembled post-mean!)
    Returns (E_flow_field (L,L,L), Shear_flow_field (L,L,L)).
    """
    if is_su2:
        X = cfg[t, ..., 1:, :]
        Xf = dgtg.su2_3d_wilson_flow(X, t_flow, n_steps)
        P = dgtg.su2_3d_based_plaquettes(Xf)
        e0 = 1.0 - P[..., 0, 0]
        e1 = 1.0 - P[..., 1, 0]
        e2 = 1.0 - P[..., 2, 0]
        return (e0 + e1 + e2), (e0 - e2)
    else:
        X = cfg[t, ..., 1:]
        Xf = X.copy()
        dt = t_flow / n_steps
        for _ in range(n_steps):
            g = np.zeros_like(Xf)
            for i in range(3):
                for j in range(3):
                    if j == i:
                        continue
                    a1 = Xf[..., i] + np.roll(Xf[..., j], -1, axis=i) - np.roll(Xf[..., i], -1, axis=j) - Xf[..., j]
                    a2 = Xf[..., i] - np.roll(np.roll(Xf[..., j], -1, axis=i), +1, axis=j) - np.roll(Xf[..., i], +1, axis=j) + np.roll(Xf[..., j], +1, axis=j)
                    g[..., i] += -np.sin(a1) - np.sin(a2)
            Xf = Xf + dt * g
        es = []
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            ang = Xf[..., i] + np.roll(Xf[..., j], -1, axis=i) - np.roll(Xf[..., i], -1, axis=j) - Xf[..., j]
            es.append(1.0 - np.cos(ang))
        return (es[0] + es[1] + es[2]), (es[0] - es[2])


# ==============================================================================
# WORKER: PHYSICAL-WIDTH SLAB (h=1,2), 0++, 2++ SHEAR, & 3-POINT QUADRATIC STRESS
# ==============================================================================

def run_phase5_beta(args):
    theory, beta, T, L, n_therm, n_pairs, block_half, n_skip, seed = args
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")
    V3 = L ** 3
    n_meas = 2 * n_pairs * block_half
    time_origins = [0, T // 2]
    n_orig = block_half * len(time_origins)
    t_marks = [1, 2]
    hs = [0, 1, 2]

    t0 = time.time()
    if is_su2:
        cfg = np.zeros((T, L, L, L, 4, 4)); cfg[..., 0] = 1.0
        for _ in range(n_therm):
            dgtg.su2_full_sweep(cfg, beta, rng)
    else:
        cfg = rng.uniform(-math.pi, math.pi, size=(T, L, L, L, 4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm):
            dgtg.u1_full_sweep(cfg, beta, eps_mc, rng)

    # First pass collect all slice fields and zero-momentum trials!
    E_slice_sum = np.empty((n_meas, T), dtype=np.float64)    # sum_x E(t, x) / sqrt(V3)
    S2_slice_sum = np.empty((n_meas, T), dtype=np.float64)   # sum_x (E01-E12)(t, x) / sqrt(V3)
    # Also store local field squared for genuine 3-point local-pair observable!
    E_field_all = np.empty((n_meas, T, L, L, L), dtype=np.float64)
    # Store zero-momentum trial sums W_0(p=0) of shape (8,) for each (m, orig_idx, h)
    # Using two split chains (A, B) for unbiased Gram matrix G^{(h)}!
    W_A_all = {h: np.empty((n_meas, len(time_origins), 8), dtype=np.float64) for h in hs}
    W_B_all = {h: np.empty((n_meas, len(time_origins), 8), dtype=np.float64) for h in hs}

    m = 0
    for _pb in range(n_pairs):
        for _fold in (0, 1):
            for _ in range(block_half):
                for _ in range(n_skip):
                    if is_su2:
                        dgtg.su2_full_sweep(cfg, beta, rng)
                    else:
                        dgtg.u1_full_sweep(cfg, beta, eps_mc, rng)
                for t in range(T):
                    Ef, Sf = stress_observables_slice(cfg, t, is_su2)
                    E_field_all[m, t] = Ef
                    E_slice_sum[m, t] = float(np.sum(Ef)) / math.sqrt(V3)
                    S2_slice_sum[m, t] = float(np.sum(Sf)) / math.sqrt(V3)
                for oi, t_orig in enumerate(time_origins):
                    X0 = cfg[t_orig, ..., 1:, :] if is_su2 else cfg[t_orig, ..., 1:]
                    for h in hs:
                        nb = 4 if h == 1 else 6
                        ns = 6 if h == 1 else 6
                        if is_su2:
                            sA, sB = dgtg.su2_conditional_interior_S_split(cfg, t_orig, h, beta, nb, ns, rng)
                        else:
                            sA, sB = dgtg.u1_conditional_interior_S_split(cfg, t_orig, h, beta, eps_mc, nb, ns, rng)
                        wA = odd_trials_8(X0, sA, is_su2)
                        wB = wA if h == 0 else odd_trials_8(X0, sB, is_su2)
                        W_A_all[h][m, oi] = np.sum(wA, axis=(1, 2, 3)) / math.sqrt(V3)
                        W_B_all[h][m, oi] = np.sum(wB, axis=(1, 2, 3)) / math.sqrt(V3)
                m += 1

    # Build centered observables for ALL THREE channels:
    #  (1) "0++_2pt" : O_0(t) = E_slice_sum(t) - <E_slice_sum>
    #  (2) "2++_shr" : O_2(t) = S2_slice_sum(t) - <S2_slice_sum>  (zero mean by symmetry!)
    #  (3) "3pt_sq"  : O_3(t) = (O_0(t))^2 - <(O_0)^2>  (genuine 3-point quadratic stress operator!)
    #      AND ALSO local 3-point: sum_x (E(t,x) - <E>)^2 / sqrt(V3)! Let's test local 3-point pair!
    E_mean = float(np.mean(E_field_all))
    O_0 = E_slice_sum - float(np.mean(E_slice_sum))
    O_2 = S2_slice_sum - float(np.mean(S2_slice_sum))
    # Local centered stress-squared density (3-point composite operator O_c(t,x)^2 - <O_c^2>!)
    E_loc_sq_sum = np.sum((E_field_all - E_mean) ** 2, axis=(2, 3, 4)) / math.sqrt(V3)
    O_3loc = E_loc_sq_sum - float(np.mean(E_loc_sq_sum))

    obs_map = {
        "0++_2pt": (O_0, slice(0, 2), slice(2, 4), slice(0, 4)),
        "2++_shr": (O_2, slice(4, 6), slice(6, 8), slice(4, 8)),
        "3pt_loc": (O_3loc, slice(0, 2), slice(2, 4), slice(0, 4)),
    }

    # Accumulate per-(pair, fold) Gram G_blk and response r_blk for all 3 channels
    G_blk = {h: np.zeros((n_pairs, 2, 8, 8)) for h in hs}
    r_blk = {ch: {(h, ts): np.zeros((n_pairs, 2, 8)) for h in hs for ts in t_marks} for ch in obs_map}
    B_blk = {ch: {ts: np.zeros(n_pairs) for ts in [0, 1, 2]} for ch in obs_map}

    for ch, (O_arr, _, _, _) in obs_map.items():
        for ts in [0, 1, 2]:
            sep = 2 * ts
            per_cfg = np.zeros(n_meas)
            for t in range(T):
                per_cfg += O_arr[:, t] * O_arr[:, (t + sep) % T]
            per_cfg /= T
            B_blk[ch][ts] = per_cfg.reshape(n_pairs, 2 * block_half).mean(axis=1)

    for pb in range(n_pairs):
        for fold in (0, 1):
            idx0 = (2 * pb + fold) * block_half
            idx1 = idx0 + block_half
            for h in hs:
                wa = W_A_all[h][idx0:idx1].reshape(-1, 8)
                wb = W_B_all[h][idx0:idx1].reshape(-1, 8)
                G_blk[h][pb, fold] = 0.5 * (wa.T @ wb + wb.T @ wa) / len(wa)
                wavg = 0.5 * (W_A_all[h][idx0:idx1] + W_B_all[h][idx0:idx1])  # (block_half, 2, 8)
                for ch, (O_arr, _, _, _) in obs_map.items():
                    for ts in t_marks:
                        acc = np.zeros(8)
                        for oi, t_orig in enumerate(time_origins):
                            O_odd = 0.5 * (O_arr[idx0:idx1, (t_orig + ts) % T] - O_arr[idx0:idx1, (t_orig - ts) % T])
                            acc += O_odd @ wavg[:, oi, :]
                        r_blk[ch][(h, ts)][pb, fold] = acc / n_orig

    def eval_ch(ch, h, ts, mask):
        _, sl_act, sl_gtg, sl_all = obs_map[ch]
        B_val = float(np.mean(B_blk[ch][ts][mask]))
        if B_val <= 1e-12:
            return (float("nan"),) * 5
        G1 = np.mean(G_blk[h][mask, 0], axis=0)
        G2 = np.mean(G_blk[h][mask, 1], axis=0)
        r1 = np.mean(r_blk[ch][(h, ts)][mask, 0], axis=0)
        r2 = np.mean(r_blk[ch][(h, ts)][mask, 1], axis=0)
        qa = dgtg.unbiased_quad_form(r1[sl_act], r2[sl_act], G1[sl_act, sl_act], G2[sl_act, sl_act])
        qg = dgtg.unbiased_quad_form(r1[sl_gtg], r2[sl_gtg], G1[sl_gtg, sl_gtg], G2[sl_gtg, sl_gtg]) if is_su2 else 0.0
        qt = dgtg.unbiased_quad_form(r1[sl_all], r2[sl_all], G1[sl_all, sl_all], G2[sl_all, sl_all]) if is_su2 else qa
        h_slab = max(h, 1)
        B_prev = float(np.mean(B_blk[ch][ts - h_slab][mask]))
        drop = B_prev - B_val
        f_drop = (qt / drop) if drop > 1e-12 else float("nan")
        return (qa / B_val, qg / B_val, qt / B_val, (qt - qa) / B_val, f_drop)

    def jk_ch(ch, h, ts):
        idx = np.arange(n_pairs)
        full = np.array(eval_ch(ch, h, ts, idx), dtype=np.float64)
        jk = np.array([eval_ch(ch, h, ts, idx[idx != j]) for j in range(n_pairs)], dtype=np.float64)
        se = np.sqrt(((n_pairs - 1.0) / n_pairs) * np.sum((jk - np.mean(jk, axis=0, keepdims=True)) ** 2, axis=0))
        return full, se

    def fmt(v, e):
        return f"{'---':>14}" if math.isnan(v) else f"{v:+6.3f}+/-{e:5.3f}"

    elapsed = time.time() - t0
    lines = [f"\n  4D {theory} beta = {beta:.2f}  ({elapsed:.1f}s, {T}x{L}^3, t_3D=0.80):"]
    for ch in ["0++_2pt", "2++_shr", "3pt_loc"]:
        Bm = [float(np.mean(B_blk[ch][ts])) for ts in [0, 1, 2]]
        Bs = [float(np.std(B_blk[ch][ts], ddof=1) / math.sqrt(n_pairs)) for ts in [0, 1, 2]]
        lines.append(f"    B[{ch:7s}]: t_s=0:{Bm[0]:.3e}+/-{Bs[0]:.1e}  t_s=1:{Bm[1]:.3e}+/-{Bs[1]:.1e}  t_s=2:{Bm[2]:.3e}+/-{Bs[2]:.1e}")
        lines.append(f"    {'(t_s,h)':>7} | {'Act eta':>14} | {'GTG eta':>14} | {'All eta':>14} | {'GTG gain':>14} | {'All/Drop':>14}")
        lines.append("    " + "-" * 89)
        for ts in t_marks:
            for h in ([0, 1] if ts == 1 else [0, 1, 2]):
                full, se = jk_ch(ch, h, ts)
                if math.isnan(full[0]):
                    lines.append(f"    ({ts},h={h}) | {'[B<=0]':>14} | {'[B<=0]':>14} | {'[B<=0]':>14} | {'---':>14} | {'---':>14}")
                else:
                    lines.append(
                        f"    ({ts},h={h}) | {fmt(full[0], se[0])} | {fmt(full[1], se[1])} | "
                        f"{fmt(full[2], se[2])} | {fmt(full[3], se[3])} | {fmt(full[4], se[4])}"
                    )
    return theory, beta, lines


def main():
    t0 = time.time()
    lines = []
    log(lines, "=" * 96)
    log(lines, "PHASE 5: PHYSICAL-WIDTH SLAB, SPIN-2 SHEAR (2++), & 3-POINT NON-ABELIAN LOCK (12x6^3)")
    log(lines, "=" * 96)
    T, L = 12, 6
    n_pairs, block_half = 8, 10  # 160 configs = 8 paired jackknife blocks!
    tasks = [
        ("SU(2)", 2.15, T, L, 80, n_pairs, block_half, 2, 20261291),
        ("SU(2)", 2.30, T, L, 80, n_pairs, block_half, 2, 20261292),
        ("SU(2)", 2.45, T, L, 80, n_pairs, block_half, 2, 20261293),
        ("SU(2)", 3.20, T, L, 80, n_pairs, block_half, 2, 20261294),  # UV/conformal mimic!
        ("U(1)",  1.01, T, L, 100, n_pairs, block_half, 3, 20261295),
        ("U(1)",  1.25, T, L, 100, n_pairs, block_half, 3, 20261296),
    ]
    with ProcessPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(run_phase5_beta, tasks))
    for _th, _b, blk in results:
        for ln in blk:
            log(lines, ln)
    log(lines, f"\nCompleted Phase 5 probe in {time.time() - t0:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}")


if __name__ == "__main__":
    main()
