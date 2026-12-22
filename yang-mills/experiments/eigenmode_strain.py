#!/usr/bin/env python3

import math
import pathlib
import sys
import time
import numpy as np
import torch

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "yang-mills" / "experiments" / "archive"))
import fast_bindings as yf

OUT_PATH = ROOT / "yang-mills" / "data" / "eigenmode_strain.txt"
DEV = torch.device("mps" if torch.backends.mps.is_available() else "cpu")


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)



def qmul(a, b):
    return torch.stack([
        a[..., 0]*b[..., 0] - a[..., 1]*b[..., 1] - a[..., 2]*b[..., 2] - a[..., 3]*b[..., 3],
        a[..., 0]*b[..., 1] + a[..., 1]*b[..., 0] + a[..., 2]*b[..., 3] - a[..., 3]*b[..., 2],
        a[..., 0]*b[..., 2] - a[..., 1]*b[..., 3] + a[..., 2]*b[..., 0] + a[..., 3]*b[..., 1],
        a[..., 0]*b[..., 3] + a[..., 1]*b[..., 2] - a[..., 2]*b[..., 1] + a[..., 3]*b[..., 0],
    ], dim=-1)


def qconj(a):
    return torch.stack([a[..., 0], -a[..., 1], -a[..., 2], -a[..., 3]], dim=-1)


def qexp_im(v):
    n = torch.linalg.norm(v, dim=-1, keepdim=True)
    safe = torch.where(n > 1e-6, n, torch.ones_like(n))
    sinc = torch.where(n > 1e-6, torch.sin(safe) / safe, 1.0 - n * n / 6.0)
    return torch.cat([torch.cos(n), sinc * v], dim=-1)


def su2_plaq_and_grad_gpu(U):
    grads = []
    P = torch.zeros(U.shape[0], device=U.device, dtype=U.dtype)
    for mu in range(4):
        U_mu = U[..., mu, :]
        V = torch.zeros_like(U_mu)
        for nu in range(4):
            if nu == mu:
                continue
            U_nu = U[..., nu, :]
            sf = qmul(qmul(torch.roll(U_nu, -1, dims=mu + 1), qconj(torch.roll(U_mu, -1, dims=nu + 1))), qconj(U_nu))
            sb = qmul(qmul(qconj(torch.roll(torch.roll(U_nu, -1, dims=mu + 1), 1, dims=nu + 1)),
                           qconj(torch.roll(U_mu, 1, dims=nu + 1))),
                      torch.roll(U_nu, 1, dims=nu + 1))
            V = V + sf + sb
        wu = qmul(V, U_mu)
        P = P + wu[..., 0].sum(dim=(1, 2, 3, 4))
        grads.append(-wu[..., 1:])
    return 0.25 * P, torch.stack(grads, dim=-2)


def su2_wilson_flow_gpu(U, t_end, n_steps):
    dt = t_end / n_steps
    cur = U
    for _ in range(n_steps):
        _, g = su2_plaq_and_grad_gpu(cur)
        cur = qmul(cur, qexp_im(dt * g))
        cur = cur / torch.linalg.norm(cur, dim=-1, keepdim=True)
    return cur


def su2_obs_and_left_grad_gpu(U, obs_name):
    B, L = U.shape[0], U.shape[1]
    a = torch.zeros((B, L, L, L, L, 4, 3), device=U.device, dtype=U.dtype, requires_grad=True)
    Ue = qmul(U, qexp_im(a))

    if obs_name == "Poly_k0":
        W = Ue[:, 0, :, :, :, 0, :]
        for t in range(1, L):
            W = qmul(W, Ue[:, t, :, :, :, 0, :])
        h = W[..., 0].sum(dim=(1, 2, 3))
    elif obs_name == "Glue0++":
        Uf = su2_wilson_flow_gpu(Ue, 0.36, 6)
        h, _ = su2_plaq_and_grad_gpu(Uf)
    elif obs_name == "Shear2++":
        Uf = su2_wilson_flow_gpu(Ue, 0.36, 6)
        def plaq_plane(U_in, mu, nu):
            Um = U_in[..., mu, :]
            Un = U_in[..., nu, :]
            w = qmul(qmul(Um, torch.roll(Un, -1, dims=mu + 1)),
                     qmul(qconj(torch.roll(Um, -1, dims=nu + 1)), qconj(Un)))
            return w[..., 0].sum(dim=(1, 2, 3, 4))
        h = plaq_plane(Uf, 1, 2) - plaq_plane(Uf, 1, 3)
    elif obs_name == "Loop2x2":
        h = torch.zeros(B, device=U.device, dtype=U.dtype)
        for mu in range(4):
            Um = Ue[..., mu, :]
            Um2 = qmul(Um, torch.roll(Um, -1, dims=mu + 1))
            for nu in range(mu + 1, 4):
                Un = Ue[..., nu, :]
                Un2 = qmul(Un, torch.roll(Un, -1, dims=nu + 1))
                w = qmul(qmul(Um2, torch.roll(Un2, -2, dims=mu + 1)),
                         qmul(qconj(torch.roll(Um2, -2, dims=nu + 1)), qconj(Un2)))
                h = h + w[..., 0].sum(dim=(1, 2, 3, 4))
    else:
        raise ValueError(obs_name)

    grad_a = torch.autograd.grad(h.sum(), a, create_graph=False)[0]
    return h.detach(), grad_a.detach()


def u1_plaq_and_grad_gpu(th):
    grads = []
    P = torch.zeros(th.shape[0], device=th.device, dtype=th.dtype)
    for mu in range(4):
        tm = th[..., mu]
        g = torch.zeros_like(tm)
        for nu in range(4):
            if nu == mu:
                continue
            tn = th[..., nu]
            pf = tm + torch.roll(tn, -1, dims=mu + 1) - torch.roll(tm, -1, dims=nu + 1) - tn
            pb = tm - torch.roll(torch.roll(tn, -1, dims=mu + 1), 1, dims=nu + 1) \
                 - torch.roll(tm, 1, dims=nu + 1) + torch.roll(tn, 1, dims=nu + 1)
            P = P + (torch.cos(pf) + torch.cos(pb)).sum(dim=(1, 2, 3, 4))
            g = g - (torch.sin(pf) + torch.sin(pb))
        grads.append(g)
    return 0.25 * P, torch.stack(grads, dim=-1)


def u1_wilson_flow_gpu(th, t_end, n_steps):
    dt = t_end / n_steps
    cur = th
    for _ in range(n_steps):
        _, g = u1_plaq_and_grad_gpu(cur)
        cur = cur + dt * g
    return cur


def u1_obs_and_grad_gpu(th, obs_name):
    a = torch.zeros_like(th, requires_grad=True)
    te = th + a
    if obs_name == "Poly_k0":
        ang = te[..., 0].sum(dim=1)
        h = torch.cos(ang).sum(dim=(1, 2, 3))
    elif obs_name == "Glue0++":
        tf = u1_wilson_flow_gpu(te, 0.36, 6)
        h, _ = u1_plaq_and_grad_gpu(tf)
    elif obs_name == "Shear2++":
        tf = u1_wilson_flow_gpu(te, 0.36, 6)
        def pp(t_in, mu, nu):
            tm, tn = t_in[..., mu], t_in[..., nu]
            a_p = tm + torch.roll(tn, -1, dims=mu + 1) - torch.roll(tm, -1, dims=nu + 1) - tn
            return torch.cos(a_p).sum(dim=(1, 2, 3, 4))
        h = pp(tf, 1, 2) - pp(tf, 1, 3)
    else:
        raise ValueError(obs_name)
    ga = torch.autograd.grad(h.sum(), a, create_graph=False)[0]
    return h.detach(), ga.detach()


@torch.no_grad()
def run_gpu_true_eigenmode_strain(group, beta, L, B_batch, obs_names, T_list, dt, n_noise, seed):
    t0 = time.time()
    rng = np.random.default_rng(seed)

    if group == "SU2":
        U_np = np.empty((B_batch, L, L, L, L, 4, 4), dtype=np.float32)
        U_cur = yf.su2_random(L, rng, cold=False)
        yf.su2_heatbath(U_cur, beta, n_hb=120, n_or=3, seed=seed * 17 + 1)
        for b in range(B_batch):
            yf.su2_heatbath(U_cur, beta, n_hb=6, n_or=3, seed=seed * 1000 + b * 7 + 2)
            U_np[b] = U_cur.astype(np.float32)
        U_gpu = torch.from_numpy(U_np).to(DEV)
        P0_gpu, _ = su2_plaq_and_grad_gpu(U_gpu)
    else:
        th_np = np.empty((B_batch, L, L, L, L, 4), dtype=np.float32)
        th_cur = yf.u1_random(L, rng, cold=False)
        yf.u1_metropolis(th_cur, beta, n_sweeps=200, eps=0.85, seed=seed * 17 + 1)
        for b in range(B_batch):
            yf.u1_metropolis(th_cur, beta, n_sweeps=18, eps=0.85, seed=seed * 1000 + b * 7 + 2)
            th_np[b] = th_cur.astype(np.float32)
        U_gpu = torch.from_numpy(th_np).to(DEV)
        P0_gpu, _ = u1_plaq_and_grad_gpu(U_gpu)

    P0 = P0_gpu.cpu().numpy().astype(np.float64)
    P0_c = P0 - np.mean(P0)

    obs_data = {}
    with torch.enable_grad():
        for oname in obs_names:
            if group == "SU2":
                h_t, g_t = su2_obs_and_left_grad_gpu(U_gpu, oname)
            else:
                h_t, g_t = u1_obs_and_grad_gpu(U_gpu, oname)
            h_np = h_t.cpu().numpy().astype(np.float64)
            hc = h_np - np.mean(h_np)
            var_h = float(np.var(hc, ddof=1))
            g_sq = (g_t * g_t).sum(dim=tuple(range(1, g_t.ndim))).cpu().numpy().astype(np.float64)
            f_ray = float(np.mean(g_sq)) / max(1e-18, var_h)
            g_norm = torch.sqrt((g_t * g_t).sum(dim=tuple(range(1, g_t.ndim)), keepdim=True).clamp(min=1e-18))
            g_hat = g_t / g_norm
            Q_h = g_sq - f_ray * (hc ** 2)
            c_tot = float(np.cov(Q_h, P0_c, ddof=1)[0, 1]) / max(1e-18, 2.0 * f_ray * var_h)
            obs_data[oname] = (hc, var_h, g_sq, f_ray, Q_h, c_tot, g_hat)

    max_T = max(T_list)
    n_steps = int(round(max_T / dt))
    dt_eff = max_T / n_steps
    check_steps = {int(round(T / dt_eff)): T for T in T_list}
    sig = math.sqrt(2.0 * dt_eff / beta)

    P_T_acc = {T: np.zeros(B_batch, dtype=np.float64) for T in T_list}
    strain_acc = {oname: {T: np.zeros(B_batch, dtype=np.float64) for T in T_list} for oname in obs_names}

    eps = 0.08 if L == 4 else 0.12

    n_obs = len(obs_names)
    n_copies = 1 + 2 * n_obs
    torch.manual_seed(seed * 997 + 1)

    for k_noise in range(n_noise):
        copies = [U_gpu.clone()]
        for oname in obs_names:
            gh = obs_data[oname][6]
            if group == "SU2":
                Up = qmul(U_gpu, qexp_im(eps * gh))
                Um = qmul(U_gpu, qexp_im(-eps * gh))
                Up = Up / torch.linalg.norm(Up, dim=-1, keepdim=True)
                Um = Um / torch.linalg.norm(Um, dim=-1, keepdim=True)
            else:
                Up = U_gpu + eps * gh
                Um = U_gpu - eps * gh
            copies.append(Up)
            copies.append(Um)
        U_all = torch.cat(copies, dim=0)

        if group == "SU2":
            P_all, g1 = su2_plaq_and_grad_gpu(U_all)
        else:
            P_all, g1 = u1_plaq_and_grad_gpu(U_all)

        P_np = P_all.view(n_copies, B_batch).cpu().numpy().astype(np.float64)
        d2_prev = {obs_names[i]: (P_np[1 + 2 * i] - 2.0 * P_np[0] + P_np[2 + 2 * i]) / (eps * eps)
                   for i in range(n_obs)}
        int_d2 = {oname: np.zeros(B_batch, dtype=np.float64) for oname in obs_names}

        for step in range(1, n_steps + 1):
            if group == "SU2":
                xi_base = sig * torch.randn((B_batch, L, L, L, L, 4, 3), device=DEV, dtype=torch.float32)
                xi = xi_base.repeat(n_copies, 1, 1, 1, 1, 1, 1)
                Ut = qmul(U_all, qexp_im(dt_eff * g1 + xi))
                Ut = Ut / torch.linalg.norm(Ut, dim=-1, keepdim=True)
                _, g2 = su2_plaq_and_grad_gpu(Ut)
                U_all = qmul(U_all, qexp_im(0.5 * dt_eff * (g1 + g2) + xi))
                U_all = U_all / torch.linalg.norm(U_all, dim=-1, keepdim=True)
                P_all, g1 = su2_plaq_and_grad_gpu(U_all)
            else:
                xi_base = sig * torch.randn((B_batch, L, L, L, L, 4), device=DEV, dtype=torch.float32)
                xi = xi_base.repeat(n_copies, 1, 1, 1, 1, 1)
                tt = U_all + dt_eff * g1 + xi
                _, g2 = u1_plaq_and_grad_gpu(tt)
                U_all = U_all + 0.5 * dt_eff * (g1 + g2) + xi
                P_all, g1 = u1_plaq_and_grad_gpu(U_all)

            P_np = P_all.view(n_copies, B_batch).cpu().numpy().astype(np.float64)
            for i, oname in enumerate(obs_names):
                d2_cur = (P_np[1 + 2 * i] - 2.0 * P_np[0] + P_np[2 + 2 * i]) / (eps * eps)
                int_d2[oname] += 0.5 * dt_eff * (d2_prev[oname] + d2_cur)
                d2_prev[oname] = d2_cur

            if step in check_steps:
                T = check_steps[step]
                P_T_acc[T] += P_np[0] / n_noise
                for oname in obs_names:
                    g_sq = obs_data[oname][2]
                    strain_acc[oname][T] += (int_d2[oname] * g_sq / beta) / n_noise

    summary = {}
    for oname in obs_names:
        hc, var_h, g_sq, f_ray, Q_h, c_tot, _ = obs_data[oname]
        Eg2 = float(np.mean(g_sq))
        rows = {}
        for T in T_list:
            s_arr = strain_acc[oname][T]
            c_str = float(np.mean(s_arr)) / max(1e-18, Eg2)
            c_str_se = float(np.std(s_arr, ddof=1) / math.sqrt(B_batch)) / max(1e-18, Eg2)
            PT_c = P_T_acc[T] - np.mean(P_T_acc[T])
            c_tail = float(np.cov(Q_h, PT_c, ddof=1)[0, 1]) / max(1e-18, 2.0 * f_ray * var_h)
            n_blk = 8
            bsz = B_batch // n_blk
            jk_t, jk_tot = [], []
            for bk in range(n_blk):
                m = np.ones(B_batch, dtype=bool)
                m[bk * bsz:(bk + 1) * bsz] = False
                jk_t.append(float(np.cov(Q_h[m], PT_c[m], ddof=1)[0, 1]) / max(1e-18, 2.0 * f_ray * var_h))
                jk_tot.append(float(np.cov(Q_h[m], P0_c[m], ddof=1)[0, 1]) / max(1e-18, 2.0 * f_ray * var_h))
            c_tail_se = float(np.sqrt((n_blk - 1.0) / n_blk * np.sum((np.array(jk_t) - np.mean(jk_t)) ** 2)))
            c_tot_se = float(np.sqrt((n_blk - 1.0) / n_blk * np.sum((np.array(jk_tot) - np.mean(jk_tot)) ** 2)))
            rows[T] = (c_str, c_str_se, c_tail, c_tail_se, c_str + c_tail)
        summary[oname] = (f_ray, c_tot, c_tot_se, rows)

    if DEV.type == "mps":
        torch.mps.synchronize()
    elapsed = time.time() - t0
    return elapsed, summary


def main():
    t_start = time.time()
    lines = []
    log(lines, "=" * 110)
    log(lines, f"EXPERIMENT 4 (METAL GPU / PyTorch {DEV}): EXACT TRUE-EIGENMODE DIFFUSIVE STRAIN & TAIL AUDIT")
    log(lines, "  Verifying exact Lean identity:  c_tot = -f'/(2f) = c_strain(T) + c_tail(T)")
    log(lines, "  4D SU(2) asymptotic-freedom stretching ceiling:  c_AF = 6 pi^2 / 11 = +5.383")
    log(lines, "=" * 110)
    log(lines, "")

    obs_list = ["Poly_k0", "Glue0++", "Shear2++"]
    T_list = [0.24, 0.64, 1.28]

    runs = [
        ("SU2", 1.80, 4, 64, 3, 401),
        ("SU2", 2.15, 4, 64, 3, 402),
        ("SU2", 2.30, 4, 64, 3, 403),
        ("SU2", 2.45, 4, 64, 3, 404),
        ("SU2", 2.60, 4, 64, 3, 405),
        ("SU2", 2.30, 6, 48, 2, 406),
        ("SU2", 2.45, 6, 48, 2, 407),
        ("U1",  1.01, 4, 64, 3, 501),
        ("U1",  1.02, 4, 64, 3, 502),
        ("U1",  1.25, 4, 64, 3, 503),
        ("U1",  1.25, 6, 48, 2, 504),
    ]

    for (grp, beta, L, B_batch, n_noise, seed) in runs:
        el, summ = run_gpu_true_eigenmode_strain(grp, beta, L, B_batch, obs_list, T_list, dt=0.016, n_noise=n_noise, seed=seed)
        log(lines, f"  4D {grp:3s} beta = {beta:.2f}, L = {L} (GPU batch B={B_batch}, n_noise={n_noise}, {el:.1f}s):")
        log(lines, f"    {'Obs':>8s} {'f_Ray':>7s} {'c_tot (exact)':>16s} | {'T':>4s} | {'c_strain(T)':>16s} | {'c_tail(T)':>16s} | {'sum(str+tail)':>13s}")
        log(lines, "    " + "-" * 96)
        for oname in obs_list:
            f_ray, c_tot, c_tot_se, rows = summ[oname]
            for idx_t, T in enumerate(T_list):
                cs, cs_se, ct, ct_se, sm = rows[T]
                head = f"{oname:>8s} {f_ray:7.3f} {c_tot:+7.3f}+/-{c_tot_se:6.3f}" if idx_t == 0 else f"{'':>8s} {'':>7s} {'':>16s}"
                log(lines, f"    {head} | {T:4.2f} | {cs:+7.3f}+/-{cs_se:6.3f} | {ct:+7.3f}+/-{ct_se:6.3f} | {sm:+13.3f}")
        log(lines, "")

    total_t = time.time() - t_start
    log(lines, f"Completed Experiment 4 (Metal GPU true-eigenmode diffusive strain) in {total_t:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"\nSaved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
