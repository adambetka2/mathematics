#!/usr/bin/env python3
"""
beta_uv_rebalancing_probe.py — Middle-Window beta_UV Shrinkage & Negative-Plaquette Percolation Probe
=====================================================================================================
Uses libym_nlhess.dylib & libym_lean.dylib on 4D SU(2) (L = 4, n_cfg = 48 per beta; plus L = 6
percolation check) across beta = 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 7.0 (plus 4D U(1) Gate-1
control), quantifying how far below pointwise beta_UV = 7.0 non-pointwise coercivity extends:

  1. Pointwise strict Bakry-Emery log-concavity: P(lam_BE > 0), mean/median/min(lam_BE), mean(lam_act).
  2. `nonlocal_transport_rebalancing` integrated-curvature criterion:
       int V_0 dmu = E[lam_BE] > 0, SE, and surplus/deficit ratio E[(lam_BE)_+] / E[(lam_BE)_-].
  3. `sphere_liouville_shield` S^3 conformal curvature reserve (Ric_{S^3} = 2 -> +2/beta vs U(1) 0)
     & L^2 Weitzenbock small-field plaquette fractions P(W_p > 0), P(W_p > 0.5), P(all W_p > 0).
  4. Negative-plaquette percolation diagnostics on L = 4 AND L = 6:
       p_neg = P(W_p < 0), fraction of sites touching a negative plaquette, largest connected
       negative-plaquette cluster fraction C_max / V, and torus-wrapping probability P(wrap)!

Writes archived report to ym/data/beta-uv-rebalancing-probe.txt.
"""

import ctypes
import math
import pathlib
import time
from collections import deque
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_NLH = ROOT / "ym" / "experiments" / "libym_nlhess.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "beta-uv-rebalancing-probe.txt"

lib_h = ctypes.CDLL(str(LIB_NLH))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)

lib_h.su2_analyze_nonlinear_hessian_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, _dp, ctypes.c_uint64
]
lib_h.u1_analyze_nonlinear_hessian_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, _dp, ctypes.c_uint64
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
lib_l.u1_metro_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_uint64]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def qmul_arr(x, y):
    out = np.empty_like(x)
    out[..., 0] = x[..., 0]*y[..., 0] - x[..., 1]*y[..., 1] - x[..., 2]*y[..., 2] - x[..., 3]*y[..., 3]
    out[..., 1] = x[..., 0]*y[..., 1] + x[..., 1]*y[..., 0] + x[..., 2]*y[..., 3] - x[..., 3]*y[..., 2]
    out[..., 2] = x[..., 0]*y[..., 2] - x[..., 1]*y[..., 3] + x[..., 2]*y[..., 0] + x[..., 3]*y[..., 1]
    out[..., 3] = x[..., 0]*y[..., 3] + x[..., 1]*y[..., 2] - x[..., 2]*y[..., 1] + x[..., 3]*y[..., 0]
    return out


def qconj_arr(x):
    out = x.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def su2_plaquette_stats_and_percolation(U, L):
    """Compute all 6*L^4 plaquette traces Re(W_p) and connected negative-plaquette site clusters."""
    V = L ** 4
    w_list = []
    bad_site = np.zeros((L, L, L, L), dtype=bool)
    for mu in range(4):
        for nu in range(mu + 1, 4):
            U0 = U[:, :, :, :, mu, :]
            U1 = np.roll(U[:, :, :, :, nu, :], -1, axis=mu)
            U2 = np.roll(U[:, :, :, :, mu, :], -1, axis=nu)
            U3 = U[:, :, :, :, nu, :]
            W = qmul_arr(qmul_arr(U0, U1), qmul_arr(qconj_arr(U2), qconj_arr(U3)))
            reW = W[..., 0]
            w_list.append(reW)
            neg = reW < 0.0
            if np.any(neg):
                bad_site |= neg
                bad_site |= np.roll(neg, 1, axis=mu)
                bad_site |= np.roll(neg, 1, axis=nu)
                bad_site |= np.roll(np.roll(neg, 1, axis=mu), 1, axis=nu)
    all_w = np.stack(w_list, axis=-1)  # (L, L, L, L, 6)
    p_gt0 = float(np.mean(all_w > 0.0))
    p_gt05 = float(np.mean(all_w > 0.5))
    p_gt07 = float(np.mean(all_w > 0.7))
    p_neg = float(np.mean(all_w < 0.0))
    all_pos = bool(np.all(all_w > 0.0))
    min_w = float(np.min(all_w))
    mean_w = float(np.mean(all_w))
    p_bad_site = float(np.mean(bad_site))

    # BFS connected components of bad_site on 4-torus (and check coordinate-span wrapping!)
    if not np.any(bad_site):
        return dict(mean_w=mean_w, min_w=min_w, p_gt0=p_gt0, p_gt05=p_gt05, p_gt07=p_gt07,
                    p_neg=p_neg, all_pos=all_pos, p_bad_site=0.0, cmax_frac=0.0, wrapped=False)

    visited = np.zeros((L, L, L, L), dtype=bool)
    max_sz = 0
    wrapped = False
    dirs = [(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)]
    coords = np.argwhere(bad_site)
    for c in coords:
        x0, x1, x2, x3 = int(c[0]), int(c[1]), int(c[2]), int(c[3])
        if visited[x0, x1, x2, x3]:
            continue
        q = deque()
        q.append((x0, x1, x2, x3, 0, 0, 0, 0))
        visited[x0, x1, x2, x3] = True
        disp = {(x0, x1, x2, x3): (0, 0, 0, 0)}
        sz = 0
        while q:
            a0, a1, a2, a3, d0, d1, d2, d3 = q.popleft()
            sz += 1
            for s0, s1, s2, s3 in dirs:
                b0, b1, b2, b3 = (a0+s0)%L, (a1+s1)%L, (a2+s2)%L, (a3+s3)%L
                if not bad_site[b0, b1, b2, b3]:
                    continue
                nd = (d0+s0, d1+s1, d2+s2, d3+s3)
                if not visited[b0, b1, b2, b3]:
                    visited[b0, b1, b2, b3] = True
                    disp[(b0, b1, b2, b3)] = nd
                    q.append((b0, b1, b2, b3, nd[0], nd[1], nd[2], nd[3]))
                else:
                    if disp[(b0, b1, b2, b3)] != nd:
                        wrapped = True
        if sz > max_sz:
            max_sz = sz
    return dict(mean_w=mean_w, min_w=min_w, p_gt0=p_gt0, p_gt05=p_gt05, p_gt07=p_gt07,
                p_neg=p_neg, all_pos=all_pos, p_bad_site=p_bad_site,
                cmax_frac=float(max_sz) / V, wrapped=wrapped)


def main():
    t0_all = time.time()
    lines = []
    rng = np.random.default_rng(20261223)
    seed = 88000

    log(lines, "=" * 122)
    log(lines, "MIDDLE-WINDOW beta_UV SHRINKAGE & NON-POINTWISE COERCIVITY PROBE (4D SU(2) vs 4D U(1), beta = 2.5 -> 7.0)")
    log(lines, "  Tests: (1) Pointwise strict log-concavity P(lam_BE > 0); (2) Integrated curvature E[lam_BE] > 0")
    log(lines, "  (nonlocal_transport_rebalancing); (3) S^3 Ricci reserve +2/beta (sphere_liouville_shield) vs U(1);")
    log(lines, "  (4) Small-field Weitzenbock plaquette fractions & negative-plaquette percolation on L = 4 AND L = 6!")
    log(lines, "=" * 122)

    betas = [2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 7.0]
    L = 4
    N_CFG = 48

    # Generate thermal L = 4 SU(2) ensembles once per beta
    ensembles_l4 = {}
    for beta in betas:
        U = rng.standard_normal((L, L, L, L, 4, 4))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
        U = np.ascontiguousarray(U, dtype=np.float64)
        lib_l.su2_hb_c(U.ctypes.data_as(_dp), L, beta, 120, 3, seed); seed += 1
        cfgs = []
        for _ in range(N_CFG):
            lib_l.su2_hb_c(U.ctypes.data_as(_dp), L, beta, 10, 3, seed); seed += 1
            cfgs.append(U.copy())
        ensembles_l4[beta] = cfgs

    # ==========================================================================
    # PART 1: EXACT NONLINEAR HESSIAN & INTEGRATED CURVATURE (L = 4, n_cfg = 48)
    # ==========================================================================
    log(lines, "\n" + "=" * 122)
    log(lines, f"PART 1: 4D SU(2) POINTWISE vs INTEGRATED CONDITIONAL CURVATURE (L = 4, n_cfg = {N_CFG})")
    log(lines, "  lam_BE = lam_act + 2/beta (Ric_{S^3} = 2).  R_+- = E[max(0, lam_BE)] / E[max(0, -lam_BE)] (inf if all > 0).")
    log(lines, "=" * 122)

    configs_to_run = [
        ("APE2(0.30)", 2, 0.30, 12.0, 1, "genuine thermal soft-sampled Vc"),
        ("APE2(0.30)", 2, 0.30, 25.0, 1, "genuine thermal soft-sampled Vc"),
        ("APE2(0.30)", 2, 0.30, 25.0, 0, "deterministic Vc = B(U), bias control"),
        ("APE0(0.00)", 0, 0.00, 12.0, 1, "genuine thermal soft-sampled Vc"),
    ]
    for lbl, n_ape, alp, lam, soft_vc, vc_desc in configs_to_run:
        log(lines, f"\n  >>> Kernel: {lbl}, lam = {lam:.1f} (soft_Vc = {soft_vc}: {vc_desc}) <<<")
        log(lines, f"  {'beta':>5s} | {'2/beta':>6s} | {'E[lam_act]':>10s} | {'E[lam_BE]':>10s} {'+/-SE':>7s} {'med_BE':>8s} {'min_BE':>8s} | "
                   f"{'P(>0)':>6s} {'R_+-':>8s} | {'int>0?':>8s} {'sec':>5s}")
        log(lines, "  " + "-" * 102)
        for beta in betas:
            t0 = time.time()
            res = np.zeros((N_CFG, 6), dtype=np.float64)
            for i, Ucfg in enumerate(ensembles_l4[beta]):
                lib_h.su2_analyze_nonlinear_hessian_c(
                    Ucfg.ctypes.data_as(_dp), L, beta, n_ape, alp, lam, soft_vc, res[i].ctypes.data_as(_dp), seed
                ); seed += 1
            l_act = res[:, 0]
            l_be = res[:, 1]
            m_act = float(np.mean(l_act))
            m_be = float(np.mean(l_be))
            se_be = float(np.std(l_be, ddof=1) / math.sqrt(N_CFG))
            med_be = float(np.median(l_be))
            min_be = float(np.min(l_be))
            p_pos = float(np.mean(l_be > 0.0))
            surplus = float(np.mean(np.maximum(0.0, l_be)))
            deficit = float(np.mean(np.maximum(0.0, -l_be)))
            ratio_str = "     inf" if deficit < 1e-12 else f"{surplus / deficit:8.2f}"
            verdict = "PT+INT" if p_pos > 0.999 else ("INT>0" if m_be > 2.0 * se_be else ("MARGIN" if m_be > 0.0 else "FAIL<0"))
            log(lines, f"  {beta:5.1f} | {2.0/beta:6.3f} | {m_act:+10.4f} | {m_be:+10.4f} {se_be:7.4f} {med_be:+8.4f} {min_be:+8.4f} | "
                       f"{100*p_pos:5.1f}% {ratio_str} | {verdict:>8s} {time.time()-t0:5.1f}")

    # ==========================================================================
    # PART 2: GATE-1 CONTROL — 4D U(1) (Ric_{S^1} = 0, b_Liouville = 0, lam = 12.0)
    # ==========================================================================
    log(lines, "\n" + "=" * 122)
    log(lines, f"PART 2 (GATE-1 CONTROL): 4D U(1) CONDITIONAL CURVATURE (L = 4, APE0, lam = 12.0, n_cfg = {N_CFG})")
    log(lines, "  Notice: 4D U(1) has Ric_{S^1} = 0 (ZERO +2/beta shift) and stays GAPLESS for all beta >= 1.02!")
    log(lines, "  This verifies that conditional lam_BE > 0 alone is a UV fluctuation gap (NOT an IR mass gap!).")
    log(lines, "=" * 122)
    log(lines, f"  {'beta':>5s} | {'E[lam_BE]':>10s} {'+/-SE':>7s} {'med_BE':>8s} {'min_BE':>8s} | {'P(>0)':>6s} {'R_+-':>8s} {'sec':>5s}")
    log(lines, "  " + "-" * 72)

    for beta in [1.15, 2.5, 4.0, 7.0]:
        t0 = time.time()
        th = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
        th = np.ascontiguousarray(th, dtype=np.float64)
        step = 0.7 if beta < 2.0 else 0.4
        lib_l.u1_metro_c(th.ctypes.data_as(_dp), L, beta, 220, step, seed); seed += 1
        res = np.zeros((N_CFG, 4), dtype=np.float64)
        for i in range(N_CFG):
            lib_l.u1_metro_c(th.ctypes.data_as(_dp), L, beta, 15, step, seed); seed += 1
            lib_h.u1_analyze_nonlinear_hessian_c(th.ctypes.data_as(_dp), L, beta, 12.0, res[i].ctypes.data_as(_dp), seed); seed += 1
        l_be = res[:, 1]
        m_be = float(np.mean(l_be)); se_be = float(np.std(l_be, ddof=1) / math.sqrt(N_CFG))
        med_be = float(np.median(l_be)); min_be = float(np.min(l_be))
        p_pos = float(np.mean(l_be > 0.0))
        surplus = float(np.mean(np.maximum(0.0, l_be)))
        deficit = float(np.mean(np.maximum(0.0, -l_be)))
        ratio_str = "     inf" if deficit < 1e-12 else f"{surplus / deficit:8.2f}"
        log(lines, f"  {beta:5.2f} | {m_be:+10.4f} {se_be:7.4f} {med_be:+8.4f} {min_be:+8.4f} | {100*p_pos:5.1f}% {ratio_str} {time.time()-t0:5.1f}")

    # ==========================================================================
    # PART 3: L^2 WEITZENBOCK SMALL-FIELD FRACTIONS & NEGATIVE-PLAQUETTE PERCOLATION (L = 4 & L = 6)
    # ==========================================================================
    log(lines, "\n" + "=" * 122)
    log(lines, "PART 3: 4D SU(2) SMALL-FIELD PLAQUETTE FRACTIONS & NEGATIVE-PLAQUETTE PERCOLATION (L = 4 AND L = 6)")
    log(lines, "  Tracks when negative plaquettes (Re W_p < 0) nucleate, form macroscopic clusters, and wrap the 4-torus!")
    log(lines, "=" * 122)

    for L_perc, n_p in [(4, N_CFG), (6, 24)]:
        log(lines, f"\n  >>> Lattice L = {L_perc} (V = {L_perc**4}, plaqs = {6*L_perc**4}, n_cfg = {n_p}) <<<")
        log(lines, f"  {'beta':>5s} | {'<W_p>':>7s} {'<minW>':>8s} | {'P(>0)':>8s} {'P(>0.5)':>8s} {'P(>0.7)':>8s} {'P(all>0)':>8s} | "
                   f"{'p_neg':>9s} {'badSite':>8s} {'Cmax/V':>8s} {'P(wrap)':>8s}")
        log(lines, "  " + "-" * 108)
        for beta in betas:
            if L_perc == 4:
                cfgs = ensembles_l4[beta]
            else:
                U6 = rng.standard_normal((L_perc, L_perc, L_perc, L_perc, 4, 4))
                U6 /= np.linalg.norm(U6, axis=-1, keepdims=True)
                U6 = np.ascontiguousarray(U6, dtype=np.float64)
                lib_l.su2_hb_c(U6.ctypes.data_as(_dp), L_perc, beta, 100, 3, seed); seed += 1
                cfgs = []
                for _ in range(n_p):
                    lib_l.su2_hb_c(U6.ctypes.data_as(_dp), L_perc, beta, 10, 3, seed); seed += 1
                    cfgs.append(U6.copy())
            stats = [su2_plaquette_stats_and_percolation(Uc, L_perc) for Uc in cfgs]
            log(lines, f"  {beta:5.1f} | {np.mean([s['mean_w'] for s in stats]):7.4f} {np.mean([s['min_w'] for s in stats]):+8.4f} | "
                       f"{100*np.mean([s['p_gt0'] for s in stats]):7.3f}% {100*np.mean([s['p_gt05'] for s in stats]):7.3f}% "
                       f"{100*np.mean([s['p_gt07'] for s in stats]):7.3f}% {100*np.mean([s['all_pos'] for s in stats]):7.1f}% | "
                       f"{np.mean([s['p_neg'] for s in stats]):9.6f} {100*np.mean([s['p_bad_site'] for s in stats]):7.3f}% "
                       f"{100*np.mean([s['cmax_frac'] for s in stats]):7.3f}% {100*np.mean([s['wrapped'] for s in stats]):7.1f}%")

    log(lines, f"\nCompleted Middle-Window beta_UV Shrinkage & Rebalancing Probe in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
