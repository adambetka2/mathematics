#!/usr/bin/env python3

import math
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "yang-mills" / "experiments" / "archive"))
import fast_bindings as yf

OUT_PATH = ROOT / "yang-mills" / "data" / "middle_rg.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def solve_sd6_with_jk(Gs, rhss, n_blk=8):
    n = len(Gs)
    G_tot = np.mean(Gs, axis=0)
    r_tot = np.mean(rhss, axis=0)
    c_full = np.linalg.solve(G_tot, r_tot)
    b1_full = r_tot[0] / G_tot[0, 0]

    bsz = max(1, n // n_blk)
    c_jk = []
    for b in range(n_blk):
        mask = np.ones(n, dtype=bool)
        mask[b * bsz:(b + 1) * bsz] = False
        Gb = np.mean(Gs[mask], axis=0)
        rb = np.mean(rhss[mask], axis=0)
        c_jk.append(np.linalg.solve(Gb, rb))
    c_jk = np.array(c_jk)
    c_se = np.sqrt((len(c_jk) - 1.0) / len(c_jk) * np.sum((c_jk - np.mean(c_jk, axis=0)) ** 2, axis=0))

    mult = np.array([1.0, 2.0, 8.0, 8.0 / 3.0, 1.0, 1.0])
    eps_raw = float(np.sum(np.abs(c_full[1:])) / max(1e-12, abs(c_full[0])))
    eps_wgt = float(np.sum(mult[1:] * np.abs(c_full[1:])) / max(1e-12, abs(c_full[0])))
    return c_full, c_se, b1_full, eps_raw, eps_wgt


def worker_sd6_blocking(args):
    group, beta, L_bare, n_steps_block, kernel_cfg, n_cfg, seed = args
    name, n_ape, alpha, t_flow, n_flw = kernel_cfg
    t0 = time.time()
    rng = np.random.default_rng(seed)

    if group == "SU2":
        U = yf.su2_random(L_bare, rng, cold=False)
        yf.su2_heatbath(U, beta, n_hb=100, n_or=3, seed=seed * 19 + 1)
    else:
        U = yf.u1_random(L_bare, rng, cold=False)
        yf.u1_metropolis(U, beta, n_sweeps=160, eps=0.85, seed=seed * 19 + 1)

    levels = list(range(1, n_steps_block + 1))
    Gs = {k: np.empty((n_cfg, 6, 6)) for k in levels}
    rs = {k: np.empty((n_cfg, 6)) for k in levels}
    ps = {k: np.empty(n_cfg) for k in levels}

    for i in range(n_cfg):
        if group == "SU2":
            yf.su2_heatbath(U, beta, n_hb=4, n_or=3, seed=seed * 1000 + i * 7 + 2)
        else:
            yf.u1_metropolis(U, beta, n_sweeps=14, eps=0.85, seed=seed * 1000 + i * 7 + 2)
        cur = U
        for k in levels:
            if group == "SU2":
                cur = yf.su2_block_2x(cur, n_ape=n_ape, alpha=alpha, t_flow=t_flow, n_flow_steps=n_flw)
                vals, G, rhs = yf.su2_sd6(cur)
            else:
                cur = yf.u1_block_2x(cur, n_ape=n_ape, alpha=alpha, t_flow=t_flow, n_flow_steps=n_flw)
                vals, G, rhs = yf.u1_sd6(cur)
            Lk = cur.shape[0]
            ps[k][i] = vals[0] / (6.0 * Lk ** 4)
            Gs[k][i] = G
            rs[k][i] = rhs

    out = {}
    for k in levels:
        c, cse, b1, eraw, ewgt = solve_sd6_with_jk(Gs[k], rs[k])
        out[k] = (L_bare // (2 ** k), float(np.mean(ps[k])), c, cse, b1, eraw, ewgt)
    elapsed = time.time() - t0
    return (group, beta, L_bare, name, elapsed, out)


def worker_pinned_gap(args):
    beta, L, block_b, n_traj, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)
    U = yf.su2_random(L, rng, cold=False)
    yf.su2_heatbath(U, beta, n_hb=100, n_or=3, seed=seed * 23 + 1)

    dt = 0.01
    tau_grid = [0.0, 0.05, 0.10, 0.20, 0.40, 0.70, 1.10, 1.70, 2.50, 3.60]
    steps = [int(round(t / dt)) for t in tau_grid]
    n_steps = steps[-1]
    actual_taus = np.array([s * dt for s in steps])

    P_arr = np.empty((n_traj, len(steps)), dtype=np.float64)
    for i in range(n_traj):
        yf.su2_heatbath(U, beta, n_hb=4, n_or=3, seed=seed * 1000 + i * 7 + 2)
        P_arr[i] = yf.su2_pinned_block_langevin(U, beta, block_b, dt, n_steps, steps, seed=seed * 1000 + i * 7 + 3)

    D = 0.5 * np.mean((P_arr - P_arr[:, :1]) ** 2, axis=0)
    D_inf = max(1e-18, D[-1])
    rho_c = np.maximum(0.0, 1.0 - D / D_inf)
    mask = (actual_taus > 0.0) & (rho_c > 0.08) & (rho_c < 0.80)
    if np.sum(mask) >= 2:
        tf = actual_taus[mask]
        yf_log = np.log(rho_c[mask])
        mt, my = np.mean(tf), np.mean(yf_log)
        lam_tau = -np.sum((tf - mt) * (yf_log - my)) / max(1e-15, np.sum((tf - mt) ** 2))
    else:
        lam_tau = -math.log(max(1e-6, rho_c[2])) / actual_taus[2]
    gamma_fluct = beta * lam_tau
    elapsed = time.time() - t0
    return (beta, L, block_b, elapsed, lam_tau, gamma_fluct, D_inf / (6.0 * L ** 4), rho_c[2], rho_c[5], rho_c[-2])


def main():
    t_start = time.time()
    lines = []
    log(lines, "=" * 112)
    log(lines, "EXPERIMENT 3 (WALL B): CRACKING THE NARROW MIDDLE WINDOW beta_eff in [0.90, 5.0]")
    log(lines, "  (3A) Exact 6-Operator Schwinger-Dyson Effective Action on L = 8, 12, 16 (SU2 vs U1)")
    log(lines, "  (3B) Variational Near-Perfect Blocking Kernel Optimizer (minimizing non-local couplings)")
    log(lines, "  (3C) Conditional Pinned-Block Fluctuation Langevin Gap gamma_fluct(beta | V)")
    log(lines, "=" * 112)
    log(lines, "")

    kernels = [
        ("Straight(a=0)",      0, 0.00, 0.00, 0),
        ("APE1(a=0.25)",       1, 0.25, 0.00, 0),
        ("APE1(a=0.45)",       1, 0.45, 0.00, 0),
        ("APE2(a=0.35)",       2, 0.35, 0.00, 0),
        ("APE3(a=0.45)",       3, 0.45, 0.00, 0),
        ("WFlow(t=0.08)",      0, 0.00, 0.08, 4),
        ("WFlow(t=0.16)",      0, 0.00, 0.16, 6),
        ("WFlow(t=0.24)",      0, 0.00, 0.24, 8),
        ("WFlow(t=0.36)",      0, 0.00, 0.36, 10),
        ("WFlow16+APE1(0.3)",  1, 0.30, 0.16, 6),
    ]

    opt_jobs = []
    s = 2000
    for beta in [2.45, 2.80]:
        for kcfg in kernels:
            opt_jobs.append(("SU2", beta, 8, 1, kcfg, 80, s)); s += 1

    with ProcessPoolExecutor(max_workers=5) as ex:
        opt_res = list(ex.map(worker_sd6_blocking, opt_jobs))

    log(lines, "=" * 112)
    log(lines, "TABLE 3B (VARIATIONAL SOLVER): BLOCKING KERNEL OPTIMIZATION ON 4D SU(2) L=8 -> 4 (MIDDLE WINDOW)")
    log(lines, "  Goal: minimize non-local ratio eps_nl = sum_{a=1..5} |c_a| / |c_{1x1}| while driving beta_eff down!")
    log(lines, "=" * 112)
    for beta in [2.45, 2.80]:
        log(lines, f"\n--- 4D SU(2) bare beta = {beta:.2f} (L=8 -> 4, k=1 step) ---")
        log(lines, f"  {'Kernel':>18s} | {'<p_c>':>6s} {'c_1x1':>7s} {'c_rect':>7s} {'c_chr':>7s} {'c_twst':>7s} {'c_adj':>7s} {'c_2x2':>7s} | {'eps_raw':>7s} {'eps_wgt':>7s}")
        log(lines, "  " + "-" * 104)
        sub = [r for r in opt_res if r[1] == beta]
        sub.sort(key=lambda x: x[5][1][5])
        for r in sub:
            _, _, _, kname, el, out = r
            Lc, pc, c, cse, b1, eraw, ewgt = out[1]
            log(lines, f"  {kname:>18s} | {pc:6.4f} {c[0]:+7.4f} {c[1]:+7.4f} {c[2]:+7.4f} {c[3]:+7.4f} {c[4]:+7.4f} {c[5]:+7.4f} | {eraw:7.4f} {ewgt:7.4f}")

    best_kname = sorted([r for r in opt_res if r[1] == 2.45], key=lambda x: x[5][1][5])[0][3]
    best_kcfg = [k for k in kernels if k[0] == best_kname][0]
    log(lines, f"\n  ==> Optimal near-perfect kernel selected by solver: {best_kname}\n")

    flow_jobs = []
    for beta in [2.30, 2.45, 2.65, 2.95]:
        flow_jobs.append(("SU2", beta, 16, 2, best_kcfg, 24, s)); s += 1
    for beta in [2.15, 2.30, 2.45, 2.65, 2.95, 3.30]:
        flow_jobs.append(("SU2", beta, 8, 1, best_kcfg, 80, s)); s += 1
    for beta in [1.01, 1.10, 1.25, 1.50]:
        flow_jobs.append(("U1", beta, 16, 2, best_kcfg, 24, s)); s += 1
    flow_jobs.append(("U1", 1.02, 16, 2, kernels[0], 24, s)); s += 1
    flow_jobs.append(("U1", 1.25, 16, 2, kernels[0], 24, s)); s += 1

    with ProcessPoolExecutor(max_workers=5) as ex:
        flow_res = list(ex.map(worker_sd6_blocking, flow_jobs))

    log(lines, "=" * 112)
    log(lines, f"TABLE 3A: EXACT 6-OPERATOR SCHWINGER-DYSON RG FLOW ACROSS THE MIDDLE WINDOW ({best_kname})")
    log(lines, "  Closed-surface 4D KP basin target: c_1x1 <= 0.90 (beta_eff) with small non-local eps_raw / eps_wgt!")
    log(lines, "=" * 112)
    for grp in ["SU2", "U1"]:
        log(lines, f"\n--- 4D {grp} ---")
        log(lines, f"  {'beta':>5s} {'L0->Lc':>8s} {'k':>1s} {'Kernel':>15s} | {'<p_c>':>6s} {'c_1x1':>8s} {'+/-':>5s} {'c_rect':>7s} {'c_chr':>7s} {'c_twst':>7s} {'c_adj':>7s} {'c_2x2':>7s} | {'eps_raw':>7s} {'eps_wgt':>7s}")
        log(lines, "  " + "-" * 114)
        sub = sorted([r for r in flow_res if r[0] == grp], key=lambda x: (x[3], x[1], -x[2]))
        for r in sub:
            _, beta, L0, kname, el, out = r
            for k, (Lc, pc, c, cse, b1, eraw, ewgt) in sorted(out.items()):
                log(lines, f"  {beta:5.2f} {L0:2d}->{Lc:<4d} {k:1d} {kname:>15s} | {pc:6.4f} {c[0]:+8.4f} {cse[0]:5.3f} "
                           f"{c[1]:+7.4f} {c[2]:+7.4f} {c[3]:+7.4f} {c[4]:+7.4f} {c[5]:+7.4f} | {eraw:7.4f} {ewgt:7.4f}")

    pin_jobs = []
    for beta in [1.00, 1.80, 2.15, 2.35, 2.55, 3.00, 4.00]:
        for L, bb in [(6, 2), (8, 2)]:
            pin_jobs.append((beta, L, bb, 80 if L == 6 else 48, s)); s += 1
    for beta in [2.35, 3.00]:
        pin_jobs.append((beta, 6, 3, 64, s)); s += 1

    with ProcessPoolExecutor(max_workers=5) as ex:
        pin_res = list(ex.map(worker_pinned_gap, pin_jobs))

    log(lines, "")
    log(lines, "=" * 112)
    log(lines, "TABLE 3C: CONDITIONAL PINNED-BLOCK FLUCTUATION LANGEVIN GAP gamma_fluct(beta | boundary V)")
    log(lines, "  Tests the two-scale Langevin-Poincare recursion: gamma_fluct ~ O(beta / b^2) UNIFORMLY IN L!")
    log(lines, "=" * 112)
    log(lines, f"  {'beta':>5s} {'L':>2s} {'blk b':>5s} | {'lam_tau':>8s} {'gamma_fluct':>11s} {'gamma/beta':>10s} | {'rho(0.10)':>9s} {'rho(0.70)':>9s} {'rho(2.50)':>9s}")
    log(lines, "  " + "-" * 86)
    for (beta, L, bb, el, lt, gf, var_p, r1, r2, r3) in sorted(pin_res, key=lambda x: (x[2], x[0], x[1])):
        log(lines, f"  {beta:5.2f} {L:2d} {bb:5d} | {lt:8.4f} {gf:11.4f} {gf/beta:10.4f} | {r1:9.4f} {r2:9.4f} {r3:9.4f}")

    total_t = time.time() - t_start
    log(lines, f"\nCompleted Experiment 3 in {total_t:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"\nSaved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
