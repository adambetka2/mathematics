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

OUT_PATH = ROOT / "yang-mills" / "data" / "langevin_screening.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def fit_decay_and_t90(taus, rho, rho_se=None):
    taus = np.asarray(taus, dtype=np.float64)
    rho = np.asarray(rho, dtype=np.float64)
    int_t = 0.0
    for i in range(1, len(taus)):
        if rho[i] <= 0.02:
            if rho[i - 1] > 0.02 and rho[i - 1] > rho[i]:
                frac = (rho[i - 1] - 0.02) / (rho[i - 1] - rho[i])
                int_t += 0.5 * (taus[i] - taus[i - 1]) * frac * (rho[i - 1] + 0.02)
            break
        int_t += 0.5 * (taus[i] - taus[i - 1]) * (rho[i - 1] + rho[i])

    t90 = float("inf")
    for i in range(1, len(taus)):
        if rho[i] <= 0.10:
            if rho[i - 1] > 0.10:
                frac = (rho[i - 1] - 0.10) / max(1e-12, rho[i - 1] - rho[i])
                tau_c = taus[i - 1] + frac * (taus[i] - taus[i - 1])
            else:
                tau_c = taus[i]
            t90 = 0.5 * tau_c
            break

    mask = (taus > 0.0) & (rho > 0.08) & (rho < 0.78)
    if rho_se is not None:
        mask = mask & (rho > 2.0 * np.asarray(rho_se))
    if np.sum(mask) >= 2:
        t_fit = taus[mask]
        y_fit = np.log(rho[mask])
        w = rho[mask] ** 2
        W = np.sum(w)
        mt = np.sum(w * t_fit) / W
        my = np.sum(w * y_fit) / W
        denom = np.sum(w * (t_fit - mt) ** 2)
        lam = -np.sum(w * (t_fit - mt) * (y_fit - my)) / max(1e-15, denom)
    else:
        lam = float("nan")
        for i in range(1, len(taus)):
            if 0.05 < rho[i] < 0.95:
                lam = -math.log(rho[i]) / taus[i]
                break
        if math.isnan(lam) and len(taus) > 1 and rho[1] > 0.0:
            lam = -math.log(max(1e-6, rho[1])) / taus[1]
    return t90, lam, int_t


def compute_corr_jackknife(X0, Xt, n_blk=8):
    n = len(X0)
    v0 = float(np.var(X0, ddof=1))
    if v0 < 1e-18:
        return 0.0, 0.0
    c_full = float(np.cov(X0, Xt, ddof=1)[0, 1]) / v0
    bsz = max(1, n // n_blk)
    jk = []
    for b in range(n_blk):
        mask = np.ones(n, dtype=bool)
        mask[b * bsz:(b + 1) * bsz] = False
        if np.sum(mask) < 4:
            continue
        vb = float(np.var(X0[mask], ddof=1))
        cb = float(np.cov(X0[mask], Xt[mask], ddof=1)[0, 1])
        jk.append(cb / max(1e-18, vb))
    jk = np.array(jk)
    se = float(np.sqrt((len(jk) - 1.0) / max(1, len(jk)) * np.sum((jk - np.mean(jk)) ** 2)))
    return c_full, se


def worker_gauge4d(args):
    group, beta, L, n_traj, tau_max, dt, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)

    tau_grid = [0.0, 0.12, 0.24, 0.48, 0.72, 1.08, 1.56, 2.28, 3.24, 4.56, 6.48, 9.0, 12.6, tau_max]
    tau_grid = sorted(set([t for t in tau_grid if t <= tau_max + 1e-9]))
    steps = [int(round(t / dt)) for t in tau_grid]
    n_steps = steps[-1]
    actual_taus = [s * dt for s in steps]
    n_chk = len(steps)

    if group == "SU2":
        U = yf.su2_random(L, rng, cold=False)
        yf.su2_heatbath(U, beta, n_hb=120, n_or=3, seed=seed * 17 + 1)
    else:
        U = yf.u1_random(L, rng, cold=False)
        yf.u1_metropolis(U, beta, n_sweeps=200, eps=0.85, seed=seed * 17 + 1)

    obs = np.empty((n_traj, n_chk, 8), dtype=np.float64)
    for i in range(n_traj):
        if group == "SU2":
            yf.su2_heatbath(U, beta, n_hb=4, n_or=3, seed=seed * 1000 + i * 7 + 2)
            obs[i] = yf.su2_langevin_gevp(U, beta, dt, n_steps, steps, seed=seed * 1000 + i * 7 + 3)
        else:
            yf.u1_metropolis(U, beta, n_sweeps=15, eps=0.85, seed=seed * 1000 + i * 7 + 2)
            obs[i] = yf.u1_langevin_gevp(U, beta, dt, n_steps, steps, seed=seed * 1000 + i * 7 + 3)

    ch_stats = {}
    for name, idx in [("P_bulk", 0), ("0++_flw", 5), ("0++_k1", 7), ("Poly_k0", 2), ("2++_shr", 6)]:
        rhos, ses = [], []
        for k in range(n_chk):
            r, se = compute_corr_jackknife(obs[:, 0, idx], obs[:, k, idx])
            rhos.append(r); ses.append(se)
        t90, lam, itau = fit_decay_and_t90(actual_taus, rhos, ses)
        ch_stats[name] = (t90, lam, beta * lam, itau, rhos, ses)

    sub = obs[:, :, [0, 4, 5]]
    sub0 = sub[:, 0, :] - np.mean(sub[:, 0, :], axis=0, keepdims=True)
    subr = sub[:, 3, :] - np.mean(sub[:, 3, :], axis=0, keepdims=True)
    C0 = (sub0.T @ sub0) / (n_traj - 1)
    Cr = 0.5 * ((sub0.T @ subr) + (subr.T @ sub0)) / (n_traj - 1)
    evals0, evecs0 = np.linalg.eigh(C0)
    keep = evals0 > 1e-10 * np.max(evals0)
    W = evecs0[:, keep] / np.sqrt(evals0[keep])[None, :]
    M = W.T @ Cr @ W
    gevals, gevecs = np.linalg.eigh(M)
    v_slow = W @ gevecs[:, -1]
    h_slow = np.einsum("tka,a->tk", sub, v_slow)
    rhos_g, ses_g = [], []
    for k in range(n_chk):
        r, se = compute_corr_jackknife(h_slow[:, 0], h_slow[:, k])
        rhos_g.append(r); ses_g.append(se)
    t90_g, lam_g, itau_g = fit_decay_and_t90(actual_taus, rhos_g, ses_g)
    ch_stats["GEVP_0++"] = (t90_g, lam_g, beta * lam_g, itau_g, rhos_g, ses_g)

    p_mean = float(np.mean(obs[:, 0, 0])) / (6.0 * L ** 4)
    p_end = float(np.mean(obs[:, -1, 0])) / (6.0 * L ** 4)
    elapsed = time.time() - t0
    return (group, beta, L, elapsed, p_mean, p_end, actual_taus, ch_stats)


def worker_on2d(args):
    model, d, beta, L, n_traj, tau_max, dt, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)

    tau_grid = [0.0, 0.2, 0.5, 1.0, 2.0, 4.0, 8.0, 14.0, 22.0, 32.0, tau_max]
    tau_grid = sorted(set([t for t in tau_grid if t <= tau_max + 1e-9]))
    steps = [int(round(t / dt)) for t in tau_grid]
    n_steps = steps[-1]
    actual_taus = [s * dt for s in steps]
    n_chk = len(steps)

    S = yf.on2d_random(L, d, rng)
    yf.on2d_wolff(S, beta, n_clusters=400, seed=seed * 31 + 1)

    obs = np.empty((n_traj, n_chk, 6), dtype=np.float64)
    for i in range(n_traj):
        yf.on2d_wolff(S, beta, n_clusters=15, seed=seed * 1000 + i * 7 + 2)
        obs[i] = yf.on2d_langevin_gevp(S, beta, dt, n_steps, steps, seed=seed * 1000 + i * 7 + 3)

    ch_stats = {}
    rhos_e, ses_e = [], []
    for k in range(n_chk):
        r, se = compute_corr_jackknife(obs[:, 0, 0], obs[:, k, 0])
        rhos_e.append(r); ses_e.append(se)
    ch_stats["E_bulk"] = (*fit_decay_and_t90(actual_taus, rhos_e, ses_e), rhos_e, ses_e)
    t90, lam, itau = fit_decay_and_t90(actual_taus, rhos_e, ses_e)
    ch_stats["E_bulk"] = (t90, lam, beta * lam, itau, rhos_e, ses_e)

    M0 = obs[:, 0, 1:1 + d]
    vM = float(np.mean(np.sum(M0 * M0, axis=1)))
    rhos_m, ses_m = [], []
    n_blk = 8
    bsz = max(1, n_traj // n_blk)
    for k in range(n_chk):
        Mk = obs[:, k, 1:1 + d]
        dots = np.sum(M0 * Mk, axis=1)
        r = float(np.mean(dots)) / max(1e-18, vM)
        jk = []
        for b in range(n_blk):
            mask = np.ones(n_traj, dtype=bool)
            mask[b * bsz:(b + 1) * bsz] = False
            jk.append(float(np.mean(dots[mask])) / max(1e-18, float(np.mean(np.sum(M0[mask] ** 2, axis=1)))))
        jk = np.array(jk)
        se = float(np.sqrt((len(jk) - 1.0) / len(jk) * np.sum((jk - np.mean(jk)) ** 2)))
        rhos_m.append(r); ses_m.append(se)
    t90_m, lam_m, itau_m = fit_decay_and_t90(actual_taus, rhos_m, ses_m)
    ch_stats["M_k0"] = (t90_m, lam_m, beta * lam_m, itau_m, rhos_m, ses_m)

    W0 = obs[:, 0, 4:6]
    vW = float(np.mean(np.sum(W0 * W0, axis=1)))
    rhos_w, ses_w = [], []
    for k in range(n_chk):
        Wk = obs[:, k, 4:6]
        dots = np.sum(W0 * Wk, axis=1)
        r = float(np.mean(dots)) / max(1e-18, vW)
        jk = []
        for b in range(n_blk):
            mask = np.ones(n_traj, dtype=bool)
            mask[b * bsz:(b + 1) * bsz] = False
            jk.append(float(np.mean(dots[mask])) / max(1e-18, float(np.mean(np.sum(W0[mask] ** 2, axis=1)))))
        jk = np.array(jk)
        se = float(np.sqrt((len(jk) - 1.0) / len(jk) * np.sum((jk - np.mean(jk)) ** 2)))
        rhos_w.append(r); ses_w.append(se)
    t90_w, lam_w, itau_w = fit_decay_and_t90(actual_taus, rhos_w, ses_w)
    ch_stats["M_k1"] = (t90_w, lam_w, beta * lam_w, itau_w, rhos_w, ses_w)

    chi = vM / (L * L)
    e0 = float(np.mean(obs[:, 0, 0])) / (2.0 * L * L)
    e1 = float(np.mean(obs[:, -1, 0])) / (2.0 * L * L)
    elapsed = time.time() - t0
    return (model, beta, L, elapsed, e0, e1, chi, actual_taus, ch_stats)


def fmt_t90(v):
    return f"{v:6.2f}" if math.isfinite(v) else " >max "


def main():
    t_start = time.time()
    lines = []
    log(lines, "=" * 108)
    log(lines, "EXPERIMENT 1 (WALL A): FINITE-SIZE SCALING OF DIFFUSIVE LANGEVIN SCREENING ACROSS ALL 4 MODELS")
    log(lines, "  4D SU(2) [Ric=2, gapped]  vs  4D U(1) [Ric=0, Gate 1]")
    log(lines, "  2D O(3)  [Ric=1, Gate 2+] vs  2D O(2) [Ric=0, Gate 2- BKT]")
    log(lines, "=" * 108)
    log(lines, "")

    gauge_jobs = []
    seed_ctr = 100
    for beta in [1.80, 2.15, 2.30, 2.45, 2.60]:
        for L, n_tr in [(4, 160), (6, 96), (8, 56)]:
            gauge_jobs.append(("SU2", beta, L, n_tr, 18.0, 0.015, seed_ctr))
            seed_ctr += 1
    for beta in [2.30, 2.45]:
        gauge_jobs.append(("SU2", beta, 10, 32, 18.0, 0.015, seed_ctr))
        seed_ctr += 1

    for beta in [0.95, 1.01, 1.02, 1.15, 1.35]:
        for L, n_tr in [(4, 160), (6, 96), (8, 56)]:
            gauge_jobs.append(("U1", beta, L, n_tr, 18.0, 0.015, seed_ctr))
            seed_ctr += 1
    for beta in [1.01, 1.25]:
        gauge_jobs.append(("U1", beta, 10, 32, 18.0, 0.015, seed_ctr))
        seed_ctr += 1

    with ProcessPoolExecutor(max_workers=10) as ex:
        gauge_res = list(ex.map(worker_gauge4d, gauge_jobs))

    log(lines, "=" * 108)
    log(lines, "PART A: 4D SU(2) YANG-MILLS (Ric = 2) vs. 4D U(1) MAXWELL (Ric = 0)  [tau_max = 18.0]")
    log(lines, "  T_90 = diffusive flow time T where rho(2T) <= 0.10 (i.e. R2_full_diff(T) >= 90%)")
    log(lines, "  f_1 = beta * lam_tau = Langevin spectral gap of L_beta = -Delta - beta <grad P, grad .>")
    log(lines, "=" * 108)
    for grp in ["SU2", "U1"]:
        log(lines, f"\n--- 4D {grp} ---")
        log(lines, f"  {'beta':>5s} {'L':>2s} | {'<p0>':>6s} {'drft':>6s} | "
                   f"{'T90(P)':>6s} {'f1(P)':>6s} | {'T90(0++)':>8s} {'f1(0++)':>7s} {'tau_i':>5s} | "
                   f"{'T90(k1)':>7s} {'f1(k1)':>6s} | {'T90(Pol)':>8s} {'f1(Pol)':>7s} {'rhoPol(18)':>10s}")
        log(lines, "  " + "-" * 104)
        sub = [r for r in gauge_res if r[0] == grp]
        sub.sort(key=lambda x: (x[1], x[2]))
        for (_, beta, L, el, p0, p1, taus, ch) in sub:
            tP, _, fP, _, _, _ = ch["P_bulk"]
            tG, _, fG, iG, _, _ = ch["GEVP_0++"]
            tK, _, fK, _, _, _ = ch["0++_k1"]
            tPo, _, fPo, _, rPo, _ = ch["Poly_k0"]
            log(lines, f"  {beta:5.2f} {L:2d} | {p0:6.4f} {p1-p0:+6.3f} | "
                       f"{fmt_t90(tP)} {fP:6.2f} | {fmt_t90(tG):>8s} {fG:7.3f} {iG:5.2f} | "
                       f"{fmt_t90(tK):>7s} {fK:6.2f} | {fmt_t90(tPo):>8s} {fPo:7.3f} {rPo[-1]:+10.4f}")

    on_jobs = []
    for beta in [1.00, 1.30, 1.50, 1.70]:
        for L in [8, 16, 32, 64]:
            n_tr = 240 if L <= 32 else 120
            on_jobs.append(("O3", 3, beta, L, n_tr, 40.0, 0.02, seed_ctr))
            seed_ctr += 1
    for beta in [0.85, 1.12, 1.35, 1.60]:
        for L in [8, 16, 32, 64]:
            n_tr = 240 if L <= 32 else 120
            on_jobs.append(("O2", 2, beta, L, n_tr, 40.0, 0.02, seed_ctr))
            seed_ctr += 1

    with ProcessPoolExecutor(max_workers=10) as ex:
        on_res = list(ex.map(worker_on2d, on_jobs))

    log(lines, "")
    log(lines, "=" * 108)
    log(lines, "PART B: 2D O(3) (S^2, Ric = 1, Gapped) vs. 2D O(2) (S^1, Ric = 0, BKT Gapless >= 1.12)  [tau_max = 40]")
    log(lines, "=" * 108)
    for mod in ["O3", "O2"]:
        log(lines, f"\n--- 2D {mod} ---")
        log(lines, f"  {'beta':>5s} {'L':>2s} | {'<e0>':>6s} {'chi':>8s} | "
                   f"{'T90(E)':>6s} {'f1(E)':>6s} | {'T90(M0)':>7s} {'f1(M0)':>8s} {'tau_M0':>6s} {'rhoM0(40)':>9s} | "
                   f"{'T90(Mk1)':>8s} {'f1(Mk1)':>7s}")
        log(lines, "  " + "-" * 100)
        sub = [r for r in on_res if r[0] == mod]
        sub.sort(key=lambda x: (x[1], x[2]))
        for (_, beta, L, el, e0, e1, chi, taus, ch) in sub:
            tE, _, fE, _, _, _ = ch["E_bulk"]
            tM, _, fM, iM, rM, _ = ch["M_k0"]
            tW, _, fW, _, _, _ = ch["M_k1"]
            log(lines, f"  {beta:5.2f} {L:2d} | {e0:6.4f} {chi:8.2f} | "
                       f"{fmt_t90(tE)} {fE:6.2f} | {fmt_t90(tM):>7s} {fM:8.4f} {iM:6.2f} {rM[-1]:+9.4f} | "
                       f"{fmt_t90(tW):>8s} {fW:7.4f}")

    log(lines, "")
    log(lines, "=" * 108)
    log(lines, "PART C: ASYMPTOTIC-FREEDOM STRAIN CHECK  c_eff = -Delta log f_1 / (2 Delta beta)")
    log(lines, "  4D SU(2) theoretical AF ceiling: c_AF = 6 pi^2 / 11 = 5.3834")
    log(lines, "  2D O(3)  theoretical AF ceiling: c_AF = 2 pi        = 6.2832")
    log(lines, "=" * 108)
    o3_64 = sorted([r for r in on_res if r[0] == "O3" and r[2] == 64], key=lambda x: x[1])
    log(lines, "\n  2D O(3) (L=64, M_k0 exact Langevin gap f_1):")
    for i in range(len(o3_64) - 1):
        b1, f1 = o3_64[i][1], o3_64[i][8]["M_k0"][2]
        b2, f2 = o3_64[i + 1][1], o3_64[i + 1][8]["M_k0"][2]
        if f1 > 0 and f2 > 0:
            ceff = -(math.log(f2) - math.log(f1)) / (2.0 * (b2 - b1))
            log(lines, f"    beta {b1:.2f} -> {b2:.2f}: f_1 = {f1:.5f} -> {f2:.5f}  ==>  c_eff = {ceff:+.3f}  (2pi = 6.283)")

    su2_8 = sorted([r for r in gauge_res if r[0] == "SU2" and r[2] == 8], key=lambda x: x[1])
    log(lines, "\n  4D SU(2) (L=8, GEVP_0++ & Poly_k0 Langevin gap f_1):")
    for i in range(len(su2_8) - 1):
        b1, b2 = su2_8[i][1], su2_8[i + 1][1]
        fg1, fg2 = su2_8[i][7]["GEVP_0++"][2], su2_8[i + 1][7]["GEVP_0++"][2]
        fp1, fp2 = su2_8[i][7]["Poly_k0"][2], su2_8[i + 1][7]["Poly_k0"][2]
        cg = -(math.log(fg2) - math.log(fg1)) / (2.0 * (b2 - b1)) if (fg1 > 0 and fg2 > 0) else float("nan")
        cp = -(math.log(fp2) - math.log(fp1)) / (2.0 * (b2 - b1)) if (fp1 > 0 and fp2 > 0) else float("nan")
        log(lines, f"    beta {b1:.2f} -> {b2:.2f}: f1(0++)={fg1:.3f}->{fg2:.3f} (c={cg:+.2f}),  f1(Pol)={fp1:.4f}->{fp2:.4f} (c={cp:+.2f})  (6pi^2/11=5.38)")

    total_t = time.time() - t_start
    log(lines, f"\nCompleted Experiment 1 across all 4 models in {total_t:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"\nSaved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
