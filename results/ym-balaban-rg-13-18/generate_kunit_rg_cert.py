#!/usr/bin/env python3
"""Reproducible ymcore audit for Unit-Projected Balaban 2^4 Spanning-Tree + 8-Bridge Kernel K_lambda^{unit}(U', V)
(constant Z_0(lam) = 2 I_1(lam)/lam, zero 1/Z_pin denominator, 100% coarse gauge-covariant)
across beta = 1.30, 1.50, 1.80, 2.00, 2.25, 2.50, 3.00, 3.50, 4.00 for 4D SU(2) vs Gate-1 4D U(1).

Writes: results/ym-balaban-rg-13-18/kunit_rg_and_cond_audit.json
"""
import json
import math
import pathlib
import sys
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "ymcore" / "python"))
import ymcore
ymcore.init(0)


def qmul(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)


def qinv(a):
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def sample_su2_kp(alpha, rng):
    alpha = np.asarray(alpha, dtype=np.float64)
    shape = alpha.shape
    a_flat = alpha.ravel()
    n = a_flat.size
    x0 = np.empty(n, dtype=np.float64)
    small = a_flat < 0.5
    if np.any(small):
        idx = np.where(small)[0]
        a_s = a_flat[idx]
        todo = np.arange(idx.size)
        while todo.size > 0:
            g = rng.standard_normal((todo.size, 4))
            g /= np.linalg.norm(g, axis=1, keepdims=True)
            cand = g[:, 0]
            acc = rng.random(todo.size) < np.exp(a_s[todo] * (cand - 1.0))
            x0[idx[todo[acc]]] = cand[acc]
            todo = todo[~acc]
    big = ~small
    if np.any(big):
        idx = np.where(big)[0]
        a_b = a_flat[idx]
        todo = np.arange(idx.size)
        while todo.size > 0:
            m = todo.size
            r1 = np.maximum(rng.random(m), 1e-15)
            r2 = np.maximum(rng.random(m), 1e-15)
            r3 = rng.random(m)
            lam2 = -(np.log(r1) + np.cos(2.0 * math.pi * r3) ** 2 * np.log(r2)) / (2.0 * a_b[todo])
            ok1 = lam2 <= 1.0
            r4 = rng.random(m)
            acc = ok1 & (r4 * r4 <= 1.0 - lam2)
            x0[idx[todo[acc]]] = 1.0 - 2.0 * lam2[acc]
            todo = todo[~acc]
    v = rng.standard_normal((n, 3))
    v /= np.maximum(np.linalg.norm(v, axis=1, keepdims=True), 1e-15)
    rad = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))
    Q = np.empty((n, 4), dtype=np.float64)
    Q[:, 0] = x0
    Q[:, 1:] = v * rad[:, None]
    return Q.reshape(shape + (4,))


def block_kunit_su2(U_flat, L, lam, rng):
    U = U_flat.reshape(L, L, L, L, 4, 4)
    Lc = L // 2
    G = np.zeros((Lc, Lc, Lc, Lc, 2, 2, 2, 2, 4), dtype=np.float64)
    G[..., 0] = 1.0
    ev = slice(0, L, 2)
    G[:, :, :, :, 1, 0, 0, 0] = U[ev, ev, ev, ev, 0]
    for r0 in (0, 1):
        s0 = slice(r0, L, 2)
        G[:, :, :, :, r0, 1, 0, 0] = qmul(G[:, :, :, :, r0, 0, 0, 0], U[s0, ev, ev, ev, 1])
    for r0 in (0, 1):
        s0 = slice(r0, L, 2)
        for r1 in (0, 1):
            s1 = slice(r1, L, 2)
            G[:, :, :, :, r0, r1, 1, 0] = qmul(G[:, :, :, :, r0, r1, 0, 0], U[s0, s1, ev, ev, 2])
    for r0 in (0, 1):
        s0 = slice(r0, L, 2)
        for r1 in (0, 1):
            s1 = slice(r1, L, 2)
            for r2 in (0, 1):
                s2 = slice(r2, L, 2)
                G[:, :, :, :, r0, r1, r2, 1] = qmul(G[:, :, :, :, r0, r1, r2, 0], U[s0, s1, s2, ev, 3])
    V = np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    for mu in range(4):
        S = np.zeros((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
        for r0 in (0, 1):
            for r1 in (0, 1):
                for r2 in (0, 1):
                    for r3 in (0, 1):
                        r = [r0, r1, r2, r3]
                        if r[mu] != 1: continue
                        r_dest = list(r); r_dest[mu] = 0
                        g_src = G[:, :, :, :, r[0], r[1], r[2], r[3]]
                        g_dst = np.roll(G[:, :, :, :, r_dest[0], r_dest[1], r_dest[2], r_dest[3]], -1, axis=mu)
                        sl = tuple(slice(r[k], L, 2) for k in range(4)) + (mu,)
                        S += qmul(qmul(g_src, U[sl]), qinv(g_dst))
        R = np.linalg.norm(S, axis=-1, keepdims=True)
        Shat = S / np.maximum(R, 1e-12)
        q_rel = sample_su2_kp(np.full((Lc, Lc, Lc, Lc), lam), rng)
        V[..., mu, :] = qmul(q_rel, Shat)
    return V.reshape(Lc**4 * 4, 4)


def block_kunit_u1(th_flat, L, lam, rng):
    th = th_flat.reshape(L, L, L, L, 4)
    Lc = L // 2
    G = np.zeros((Lc, Lc, Lc, Lc, 2, 2, 2, 2), dtype=np.float64)
    ev = slice(0, L, 2)
    G[:, :, :, :, 1, 0, 0, 0] = th[ev, ev, ev, ev, 0]
    for r0 in (0, 1):
        s0 = slice(r0, L, 2)
        G[:, :, :, :, r0, 1, 0, 0] = G[:, :, :, :, r0, 0, 0, 0] + th[s0, ev, ev, ev, 1]
    for r0 in (0, 1):
        s0 = slice(r0, L, 2)
        for r1 in (0, 1):
            s1 = slice(r1, L, 2)
            G[:, :, :, :, r0, r1, 1, 0] = G[:, :, :, :, r0, r1, 0, 0] + th[s0, s1, ev, ev, 2]
    for r0 in (0, 1):
        s0 = slice(r0, L, 2)
        for r1 in (0, 1):
            s1 = slice(r1, L, 2)
            for r2 in (0, 1):
                s2 = slice(r2, L, 2)
                G[:, :, :, :, r0, r1, r2, 1] = G[:, :, :, :, r0, r1, r2, 0] + th[s0, s1, s2, ev, 3]
    Vc = np.zeros((Lc, Lc, Lc, Lc, 4))
    for mu in range(4):
        cx = np.zeros((Lc, Lc, Lc, Lc))
        sx = np.zeros((Lc, Lc, Lc, Lc))
        for r0 in (0, 1):
            for r1 in (0, 1):
                for r2 in (0, 1):
                    for r3 in (0, 1):
                        r = [r0, r1, r2, r3]
                        if r[mu] != 1: continue
                        r_dest = list(r); r_dest[mu] = 0
                        g_src = G[:, :, :, :, r[0], r[1], r[2], r[3]]
                        g_dst = np.roll(G[:, :, :, :, r_dest[0], r_dest[1], r_dest[2], r_dest[3]], -1, axis=mu)
                        sl = tuple(slice(r[k], L, 2) for k in range(4)) + (mu,)
                        ang = g_src + th[sl] - g_dst
                        cx += np.cos(ang); sx += np.sin(ang)
        Vc[..., mu] = rng.vonmises(np.arctan2(sx, cx), lam)
    return Vc.reshape(Lc**4 * 4)


def schwinger_dyson_su2(V_list, Lc):
    G = np.zeros((2, 2), dtype=np.float64)
    b = np.zeros(2, dtype=np.float64)
    for V_flat in V_list:
        V = V_flat.reshape(Lc, Lc, Lc, Lc, 4, 4)
        for mu in range(4):
            Vl = V[..., mu, :]
            st1 = np.zeros_like(Vl); st2 = np.zeros_like(Vl)
            for nu in range(4):
                if nu == mu: continue
                U_mu = V[..., mu, :]; U_nu = V[..., nu, :]
                u_x_nu = U_nu; u_xnu_mu = np.roll(U_mu, -1, axis=nu); u_xmu_nu = np.roll(U_nu, -1, axis=mu)
                st1 += qmul(qmul(u_x_nu, u_xnu_mu), qinv(u_xmu_nu))
                u_mnu_nu = np.roll(U_nu, 1, axis=nu); u_mnu_mu = np.roll(U_mu, 1, axis=nu); u_mnumu_nu = np.roll(u_mnu_nu, -1, axis=mu)
                st1 += qmul(qmul(qinv(u_mnu_nu), u_mnu_mu), u_mnumu_nu)
                u_xnu_nu = np.roll(U_nu, -1, axis=nu); u_x2nu_mu = np.roll(U_mu, -2, axis=nu); u_xmunu_nu = np.roll(u_xmu_nu, -1, axis=nu)
                st2 += qmul(qmul(qmul(u_x_nu, u_xnu_nu), u_x2nu_mu), qinv(qmul(u_xmu_nu, u_xmunu_nu)))
                u_m2nu_nu = np.roll(U_nu, 2, axis=nu); u_m2nu_mu = np.roll(U_mu, 2, axis=nu); u_m2numu_nu = np.roll(u_m2nu_nu, -1, axis=mu)
                st2 += qmul(qmul(qinv(qmul(u_m2nu_nu, u_mnu_nu)), u_m2nu_mu), qmul(u_m2numu_nu, u_mnumu_nu))
                u_xmu_mu = np.roll(U_mu, -1, axis=mu); u_xmunu_mu = np.roll(u_xnu_mu, -1, axis=mu); u_x2mu_nu = np.roll(U_nu, -2, axis=mu)
                st2 += qmul(qmul(qmul(u_x_nu, u_xnu_mu), u_xmunu_mu), qinv(qmul(u_xmu_mu, u_x2mu_nu)))
                u_mmu_mu = np.roll(U_mu, 1, axis=mu); u_mmu_nu = np.roll(U_nu, 1, axis=mu); u_mmunu_mu = np.roll(u_mmu_mu, -1, axis=nu)
                st2 += qmul(qmul(qinv(u_mmu_mu), qmul(u_mmu_nu, u_mmunu_mu)), qmul(u_xnu_mu, qinv(u_xmu_nu)))
                u_mnumu_mu = np.roll(u_mnu_mu, -1, axis=mu); u_mnu2mu_nu = np.roll(u_mnu_nu, -2, axis=mu)
                st2 += qmul(qmul(qinv(u_mnu_nu), qmul(u_mnu_mu, u_mnumu_mu)), qmul(u_mnu2mu_nu, qinv(u_xmu_mu)))
                u_mmumnu_nu = np.roll(u_mnu_nu, 1, axis=mu); u_mmumnu_mu = np.roll(u_mnu_mu, 1, axis=mu)
                st2 += qmul(qinv(qmul(u_mmumnu_nu, u_mmu_mu)), qmul(qmul(u_mmumnu_mu, u_mnu_mu), u_mnumu_nu))
            Q1 = qmul(Vl, qinv(st1)); Q2 = qmul(Vl, qinv(st2))
            b[0] += 3.0 * float(np.mean(Q1[..., 0])); b[1] += 3.0 * float(np.mean(Q2[..., 0]))
            G[0, 0] += float(np.mean(np.sum(Q1[..., 1:] * Q1[..., 1:], axis=-1)))
            G[0, 1] += float(np.mean(np.sum(Q1[..., 1:] * Q2[..., 1:], axis=-1)))
            G[1, 0] += float(np.mean(np.sum(Q2[..., 1:] * Q1[..., 1:], axis=-1)))
            G[1, 1] += float(np.mean(np.sum(Q2[..., 1:] * Q2[..., 1:], axis=-1)))
    c_full = np.linalg.solve(G, b)
    return float(b[0] / G[0, 0]), float(c_full[0]), float(c_full[1])


def is_tree_link(r, mu):
    if r[mu] != 0: return False
    for k in range(mu + 1, 4):
        if r[k] != 0: return False
    return True


def staples_mu_slice(U, mu, r, L):
    Lc = L // 2
    st = np.zeros((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    sl_base = tuple(slice(r[k], L, 2) for k in range(4))
    def get_s(ax, step, ld):
        sl = list(sl_base); ra = 0; nv = r[ax] + step
        if nv == 2: sl[ax] = slice(0, L, 2); ra = -1
        elif nv == -1: sl[ax] = slice(1, L, 2); ra = 1
        else: sl[ax] = slice(nv, L, 2)
        arr = U[tuple(sl) + (ld,)]
        return np.roll(arr, ra, axis=ax) if ra != 0 else arr
    def get_s2(a1, s1, a2, s2, ld):
        sl = list(sl_base); rolls = []
        for (ax, step) in ((a1, s1), (a2, s2)):
            nv = r[ax] + step
            if nv == 2: sl[ax] = slice(0, L, 2); rolls.append((ax, -1))
            elif nv == -1: sl[ax] = slice(1, L, 2); rolls.append((ax, 1))
            else: sl[ax] = slice(nv, L, 2)
        arr = U[tuple(sl) + (ld,)]
        for (ax, amt) in rolls: arr = np.roll(arr, amt, axis=ax)
        return arr
    for nu in range(4):
        if nu == mu: continue
        u1 = U[sl_base + (nu,)]; u2 = get_s(nu, +1, mu); u3 = get_s(mu, +1, nu)
        st += qmul(qmul(u1, u2), qinv(u3))
        v1 = get_s(nu, -1, nu); v2 = get_s(nu, -1, mu); v3 = get_s2(mu, +1, nu, -1, nu)
        st += qmul(qmul(qinv(v1), v2), v3)
    return st


def run_kunit_cond_sim(beta, lam, V_mode="cold", L=8, n_therm=60, n_meas=80, seed=42):
    rng = np.random.default_rng(seed)
    Lc = L // 2
    V = np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    if V_mode == "cold":
        V[..., 0] = 1.0
    elif V_mode == "hot":
        g = rng.standard_normal((Lc, Lc, Lc, Lc, 4, 4)); V = g / np.linalg.norm(g, axis=-1, keepdims=True)
    elif V_mode == "piflux":
        V[..., 0] = 1.0; V[1::2, :, :, :, 1, 0] = -1.0; V[:, :, 1::2, :, 3, 0] = -1.0
    g = rng.standard_normal((L, L, L, L, 4, 4))
    U = g / np.linalg.norm(g, axis=-1, keepdims=True)
    int_specs, br_specs = [], []
    for mu in range(4):
        for r0 in (0, 1):
            for r1 in (0, 1):
                for r2 in (0, 1):
                    for r3 in (0, 1):
                        r = (r0, r1, r2, r3)
                        sl = (slice(r0, L, 2), slice(r1, L, 2), slice(r2, L, 2), slice(r3, L, 2))
                        if r[mu] == 1: br_specs.append((mu, r, sl))
                        elif is_tree_link(r, mu): U[sl + (mu,)] = np.array([1.0, 0.0, 0.0, 0.0])
                        else: int_specs.append((mu, r, sl))
    S = np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    for (mu, r, sl) in br_specs:
        S[..., mu, :] += U[sl + (mu,)]

    def sweep():
        for (mu, r, sl) in int_specs:
            st = staples_mu_slice(U, mu, r, L)
            nrm = np.linalg.norm(st, axis=-1)
            q_rel = sample_su2_kp(beta * nrm, rng)
            U[sl + (mu,)] = qmul(q_rel, st / np.maximum(nrm[..., None], 1e-12))
        acc_tot = 0.0
        for (mu, r, sl) in br_specs:
            old_u = U[sl + (mu,)].copy()
            st = staples_mu_slice(U, mu, r, L)
            nrm = np.linalg.norm(st, axis=-1)
            q_rel = sample_su2_kp(beta * nrm, rng)
            new_u = qmul(q_rel, st / np.maximum(nrm[..., None], 1e-12))
            S_old = S[..., mu, :]; S_new = S_old + (new_u - old_u)
            R_old = np.maximum(np.linalg.norm(S_old, axis=-1), 1e-12)
            R_new = np.maximum(np.linalg.norm(S_new, axis=-1), 1e-12)
            dlog = lam * (np.sum(V[..., mu, :] * S_new, axis=-1) / R_new - np.sum(V[..., mu, :] * S_old, axis=-1) / R_old)
            accept = (dlog >= 0.0) | (rng.random(R_old.shape) < np.exp(np.minimum(dlog, 0.0)))
            mask = accept[..., None]
            U[sl + (mu,)] = np.where(mask, new_u, old_u)
            S[..., mu, :] = np.where(mask, S_new, S_old)
            acc_tot += float(np.mean(accept))
        return acc_tot / len(br_specs)

    for _ in range(n_therm):
        sweep()
    O_int = np.zeros((n_meas, Lc, Lc, Lc, Lc))
    O_tr = np.zeros((n_meas, Lc, Lc, Lc, Lc))
    accs = []
    for t in range(n_meas):
        accs.append(sweep())
        psum = np.zeros((Lc, Lc, Lc, Lc))
        for mu in range(4):
            for nu in range(mu + 1, 4):
                other = [k for k in range(4) if k != mu and k != nu]
                for a in (0, 1):
                    for b in (0, 1):
                        off = [0, 0, 0, 0]; off[other[0]] = a; off[other[1]] = b
                        sl = tuple(slice(off[k], L, 2) for k in range(4))
                        om = list(off); om[mu] = 1; slm = tuple(slice(om[k], L, 2) for k in range(4))
                        on = list(off); on[nu] = 1; sln = tuple(slice(on[k], L, 2) for k in range(4))
                        pl = qmul(qmul(U[sl+(mu,)], U[slm+(nu,)]), qinv(qmul(U[sl+(nu,)], U[sln+(mu,)])))
                        psum += pl[..., 0]
        O_int[t] = psum / 24.0
        O_tr[t] = np.mean(np.linalg.norm(S, axis=-1) / 8.0, axis=-1)

    def stats(H):
        dH = H - np.mean(H, axis=0, keepdims=True)
        c0 = float(np.mean(dH * dH))
        c1 = float(np.mean([np.mean(dH * np.roll(dH, 1, axis=ax)) for ax in (1, 2, 3, 4)])) / max(c0, 1e-15)
        c2 = float(np.mean([np.mean(dH * np.roll(dH, 2, axis=ax)) for ax in (1, 2, 3, 4)])) / max(c0, 1e-15)
        tot = np.sum(dH, axis=(1, 2, 3, 4))
        chi = float(np.mean(tot * tot) / max(c0 * (Lc ** 4), 1e-15))
        return round(c1, 5), round(c2, 5), round(chi, 3)

    r1i, r2i, chii = stats(O_int)
    r1t, r2t, chit = stats(O_tr)
    return dict(acc=round(float(np.mean(accs)), 3), r1_int=r1i, r2_int=r2i, chi_int=chii,
                r1_tr=r1t, r2_tr=r2t, chi_tr=chit)


def main():
    t0 = time.time()
    out_path = pathlib.Path(__file__).resolve().parent / "kunit_rg_and_cond_audit.json"
    cal_betas = [0.05, 0.30, 0.60, 0.90, 1.05, 1.25, 1.50, 1.80, 2.20, 2.70, 3.50, 4.50]
    lat8 = ymcore.Lattice4D(8, 8, 8, 8)
    u1_cal = []
    for idx, b in enumerate(cal_betas):
        th = lat8.u1_cold()
        lat8.u1_metropolis(th, b, n_sweeps=35, n_or=2, seed=50+idx)
        u1_cal.append(lat8.u1_wilson_loops(th, [(1, 1)])[(1, 1)])

    lat16 = ymcore.Lattice4D(16, 16, 16, 16)
    lat4 = ymcore.Lattice4D(4, 4, 4, 4)
    rng = np.random.default_rng(20261221)

    rg_rows = []
    lam = 16.0
    for idx, b in enumerate([1.30, 1.50, 1.80, 2.00, 2.25, 2.50, 3.00, 3.50, 4.00]):
        U = lat16.su2_cold()
        lat16.su2_heatbath(U, b, n_hb=25, n_or=2, seed=100+idx, use_metal=True)
        V1_list, V2_list = [], []
        for k in range(6):
            lat16.su2_heatbath(U, b, n_hb=4, n_or=2, seed=200+10*idx+k, use_metal=True)
            v1 = block_kunit_su2(U, 16, lam, rng)
            v2 = block_kunit_su2(v1, 8, lam, rng)
            V1_list.append(v1); V2_list.append(v2)
        s1_1p, s1_b11, s1_b12 = schwinger_dyson_su2(V1_list, 8)
        s2_1p, s2_b11, s2_b12 = schwinger_dyson_su2(V2_list, 4)

        th = lat16.u1_cold()
        lat16.u1_metropolis(th, b, n_sweeps=35, n_or=2, seed=300+idx)
        p1u, p2u = [], []
        for k in range(6):
            lat16.u1_metropolis(th, b, n_sweeps=4, n_or=2, seed=400+10*idx+k)
            t1 = block_kunit_u1(th, 16, lam, rng)
            t2 = block_kunit_u1(t1, 8, lam, rng)
            p1u.append(lat8.u1_wilson_loops(t1, [(1, 1)])[(1, 1)])
            p2u.append(lat4.u1_wilson_loops(t2, [(1, 1)])[(1, 1)])
        u1_b1 = float(np.interp(float(np.mean(p1u)), u1_cal, cal_betas))
        u1_b2 = float(np.interp(float(np.mean(p2u)), u1_cal, cal_betas))
        steps_to_ir = 1 if s1_b11 < 1.0 else (2 if s2_b11 < 1.0 else 3)
        gate1_pass = (steps_to_ir == 1 and u1_b1 > 1.011133) or (steps_to_ir == 2 and u1_b1 > 1.011133 and u1_b2 > 1.011133)
        row = {
            "beta": b, "lambda": lam,
            "step1_8_4": {"sd_1param": round(s1_1p, 4), "beta_11": round(s1_b11, 4), "beta_12": round(s1_b12, 4), "u1_beta_eff": round(u1_b1, 4)},
            "step2_4_4": {"sd_1param": round(s2_1p, 4), "beta_11": round(s2_b11, 4), "beta_12": round(s2_b12, 4), "u1_beta_eff": round(u1_b2, 4)},
            "steps_to_certified_ir_basin": steps_to_ir,
            "gate1_u1_coulomb_pass": gate1_pass,
        }
        rg_rows.append(row)
        print(f"  beta={b:4.2f} | step1: b11={s1_b11:6.4f} b12={s1_b12:+7.4f} U1={u1_b1:5.3f} | "
              f"step2: b11={s2_b11:6.4f} b12={s2_b12:+7.4f} U1={u1_b2:5.3f} | K={steps_to_ir} G1={gate1_pass}", flush=True)

    lat16.close(); lat8.close(); lat4.close()

    cond_rows = []
    for idx, b in enumerate([1.30, 1.50, 1.80, 2.00, 2.25]):
        for vm in ("cold", "hot", "piflux"):
            res = run_kunit_cond_sim(b, lam, V_mode=vm, L=8, n_therm=60, n_meas=80, seed=700+10*idx+(0 if vm=="cold" else 1 if vm=="hot" else 2))
            res.update({"beta": b, "lambda": lam, "V_mode": vm})
            cond_rows.append(res)
            print(f"  cond beta={b:4.2f} {vm:>6s}: r1_int={res['r1_int']:+.4f} chi_int={res['chi_int']:.2f} r1_tr={res['r1_tr']:+.4f} chi_tr={res['chi_tr']:.2f}", flush=True)

    payload = {
        "engine": "ymcore.Lattice4D + Schwinger-Dyson 2-operator inversion + K_lambda^{unit} conditional audit",
        "kernel": "Balaban 2^4 canonical spanning-tree + 8-bridge unit-projected K_lambda^{unit} (constant Z_0(lam) = 2 I_1(lam)/lam)",
        "certified_ir_basin_ref": "results/ym-frontier-push/rg_handoff_and_slack.json (beta_IR=1.00:+8.13%, 0.80:+102.52%, 0.50:+319.46%)",
        "rg_flow_16_8_4": rg_rows,
        "conditional_fluctuation_8_4": cond_rows,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
