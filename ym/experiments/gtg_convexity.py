#!/usr/bin/env -S uv run python

import math
import numpy as np
from numpy.polynomial.chebyshev import chebgauss

rng = np.random.default_rng(20261219)


def part1_riccati_commutator_tax():
    print("=" * 100)
    print("PART 1: EXACT RICCATI-BOCHNER ANTISYMMETRIC-COMMUTATOR TAX ON 1-PLAQUETTE SU(2) vs U(1)")
    print("=" * 100)
    print("  Exact Lie-frame Riccati-Bochner conservation law (for ANY compact Lie group & any V_B):")
    print("    E[||Hess_sym(ell)||_HS^2] + (C_A / 4) E[|grad ell|^2] = E[Lap(V_B)]")
    print("  Commutator tax fraction: tau_comm = ((C_A / 4) E[|grad ell|^2]) / E[Lap(V_B)]")
    print("  (On U(1), C_A = 0 => tau_comm = 0% identically! On SU(N), C_A = N > 0 locks part of")
    print("   the vacuum's Hessian budget inside the antisymmetric Lie commutator 1/4 |[X,X] ell|^2!)")
    print()


    M = 60
    Nq = 400
    xq, wq = chebgauss(Nq)
    th = np.arccos(xq)
    dth = wq

    ns = np.arange(1, M + 1)[:, None]
    Phi = np.sqrt(2.0 / np.pi) * np.sin(ns * th[None, :])
    dPhi = np.sqrt(2.0 / np.pi) * ns * np.cos(ns * th[None, :])
    d2Phi = -np.sqrt(2.0 / np.pi) * (ns ** 2) * np.sin(ns * th[None, :])

    Mu = 50
    ku = np.arange(0, Mu)[:, None]
    CosB = np.sqrt(2.0 / np.pi) * np.cos(ku * th[None, :])
    CosB[0, :] = np.sqrt(1.0 / np.pi)
    dCosB = -np.sqrt(2.0 / np.pi) * ku * np.sin(ku * th[None, :])
    d2CosB = -np.sqrt(2.0 / np.pi) * (ku ** 2) * np.cos(ku * th[None, :])
    SinB = np.sqrt(2.0 / np.pi) * np.sin(np.arange(1, Mu + 1)[:, None] * th[None, :])

    print(f"  {'Model':>16s} | {'b':>5s} | {'Delta':>7s} | {'E[|H_s|^2]':>10s} | {'(CA/4)|dl|^2':>12s} | {'E[Lap V_B]':>10s} | {'RelErr':>9s} | {'Tax %':>7s} | {'V_conv':>8s}")
    print("  " + "-" * 102)

    for model in ["SU(2) 1-well", "SU(2) 2-well", "U(1) 1-well"]:
        for b in [0.5, 2.0, 6.0, 15.0]:
            if model.startswith("SU(2)"):
                if model == "SU(2) 1-well":
                    VB = b * (1.0 - np.cos(th))
                    LapVB = b * 0.75 * np.cos(th)
                else:
                    VB = b * (1.0 - np.cos(th) ** 2)
                    LapVB = b * (2.0 * np.cos(th) ** 2 - 0.5)
                Tmat = np.diag((np.arange(1, M + 1) ** 2 - 1.0) / 8.0)
                Vmat = (Phi * (VB * dth)[None, :]) @ Phi.T
                evals, evecs = np.linalg.eigh(Tmat + Vmat)
                delta = evals[1] - evals[0]
                u0 = evecs[:, 0] @ Phi
                du0 = evecs[:, 0] @ dPhi
                d2u0 = evecs[:, 0] @ d2Phi
                if u0[Nq // 2] < 0:
                    u0, du0, d2u0 = -u0, -du0, -d2u0
                w_prob = (u0 ** 2) * dth
                mask = u0 > 1e-12
                cot_t = np.cos(th[mask]) / np.sin(th[mask])
                csc2_t = 1.0 / (np.sin(th[mask]) ** 2)
                r1 = du0[mask] / u0[mask]
                r2 = d2u0[mask] / u0[mask]
                ell_th = r1 - cot_t
                ell_thth = r2 - r1 ** 2 + csc2_t
                ell_p = 0.5 * ell_th
                ell_pp = 0.25 * ell_thth
                hess_sym_sq = ell_pp ** 2 + 0.5 * (cot_t ** 2) * (ell_p ** 2)
                grad_sq = ell_p ** 2

                E_hess_sym = float(np.sum(w_prob[mask] * hess_sym_sq))
                E_comm_tax = float(0.5 * np.sum(w_prob[mask] * grad_sq))
                E_lap_VB = float(np.sum(w_prob * LapVB))
                rel_err = abs((E_hess_sym + E_comm_tax) - E_lap_VB) / max(abs(E_lap_VB), 1e-12)
                tax_pct = 100.0 * E_comm_tax / max(abs(E_lap_VB), 1e-12)

                u1 = evecs[:, 1] @ Phi
                du1 = evecs[:, 1] @ dPhi
                df1_th = (du1[mask] * u0[mask] - u1[mask] * du0[mask]) / (u0[mask] ** 2)
                df1_p = 0.5 * df1_th
                M1 = float(np.sum(w_prob[mask] * (df1_p ** 2)))
                V_conv = float(2.0 * np.sum(w_prob[mask] * ell_pp * (df1_p ** 2)) / M1)
                print(f"  {model:>16s} | {b:5.1f} | {delta:7.4f} | {E_hess_sym:10.5f} | {E_comm_tax:12.5f} | {E_lap_VB:10.5f} | {rel_err:9.2e} | {tax_pct:6.2f}% | {V_conv:+8.4f}")
            else:
                VB = b * (1.0 - np.cos(th))
                LapVB = b * np.cos(th)
                T_even = np.diag(0.5 * (np.arange(0, Mu) ** 2))
                V_even = (CosB * (VB * dth)[None, :]) @ CosB.T
                e_ev, v_ev = np.linalg.eigh(T_even + V_even)
                T_odd = np.diag(0.5 * (np.arange(1, Mu + 1) ** 2))
                V_odd = (SinB * (VB * dth)[None, :]) @ SinB.T
                e_od, v_od = np.linalg.eigh(T_odd + V_odd)
                delta = e_od[0] - e_ev[0]
                psi0 = v_ev[:, 0] @ CosB
                dpsi0 = v_ev[:, 0] @ dCosB
                d2psi0 = v_ev[:, 0] @ d2CosB
                if psi0[0] < 0:
                    psi0, dpsi0, d2psi0 = -psi0, -dpsi0, -d2psi0
                w_prob = (psi0 ** 2) * dth
                mask = psi0 > 1e-12
                ell_t = dpsi0[mask] / psi0[mask]
                ell_tt = d2psi0[mask] / psi0[mask] - ell_t ** 2
                E_hess_sym = float(np.sum(w_prob[mask] * (ell_tt ** 2)))
                E_comm_tax = 0.0
                E_lap_VB = float(np.sum(w_prob * LapVB))
                rel_err = abs(E_hess_sym - E_lap_VB) / max(abs(E_lap_VB), 1e-12)
                psi1 = v_od[:, 0] @ SinB
                dSinB = np.sqrt(2.0 / np.pi) * np.arange(1, Mu + 1)[:, None] * np.cos(np.arange(1, Mu + 1)[:, None] * th[None, :])
                dpsi1 = v_od[:, 0] @ dSinB
                df1 = (dpsi1[mask] * psi0[mask] - psi1[mask] * dpsi0[mask]) / (psi0[mask] ** 2)
                M1 = float(np.sum(w_prob[mask] * (df1 ** 2)))
                V_conv = float(2.0 * np.sum(w_prob[mask] * ell_tt * (df1 ** 2)) / M1)
                print(f"  {model:>16s} | {b:5.1f} | {delta:7.4f} | {E_hess_sym:10.5f} | {E_comm_tax:12.5f} | {E_lap_VB:10.5f} | {rel_err:9.2e} | {0.0:6.2f}% | {V_conv:+8.4f}")
        print()


def project_su_n(M):
    q, r = np.linalg.qr(M)
    diag = np.diagonal(r, axis1=-2, axis2=-1)
    ph = diag / np.where(np.abs(diag) > 1e-15, np.abs(diag), 1.0)
    q = q * ph[..., None, :]
    det = np.linalg.det(q)
    n = M.shape[-1]
    return q / (det[..., None, None] ** (1.0 / n))


def random_small_su_n(n, shape, eps):
    a = rng.standard_normal(shape + (n, n)) + 1j * rng.standard_normal(shape + (n, n))
    h = 0.5 * (a + np.swapaxes(a.conj(), -1, -2))
    tr = np.trace(h, axis1=-2, axis2=-1) / n
    h = h - tr[..., None, None] * np.eye(n, dtype=complex)
    m = np.eye(n, dtype=complex) + 1j * eps * h - 0.5 * (eps ** 2) * (h @ h)
    return project_su_n(m)


def metropolis_sweep_4d(U, beta, eps, n_hits=3, is_u1=False):
    L = U.shape[0]
    coords = np.indices((L, L, L, L))
    parity = np.sum(coords, axis=0) % 2
    acc_tot = 0
    prop_tot = 0
    if is_u1:
        for mu in range(4):
            for par in (0, 1):
                mask = (parity == par)
                staple = np.zeros((L, L, L, L), dtype=complex)
                for nu in range(4):
                    if nu == mu:
                        continue
                    t_fwd = np.roll(U[..., nu], -1, axis=mu) - np.roll(U[..., mu], -1, axis=nu) - U[..., nu]
                    t_bwd = (
                        -np.roll(np.roll(U[..., nu], -1, axis=mu), 1, axis=nu)
                        - np.roll(U[..., mu], 1, axis=nu)
                        + np.roll(U[..., nu], 1, axis=nu)
                    )
                    staple += np.exp(1j * t_fwd) + np.exp(1j * t_bwd)
                cur = U[..., mu]
                for _ in range(n_hits):
                    prop = cur + rng.uniform(-eps, eps, size=cur.shape)
                    dS = beta * (np.real(np.exp(1j * prop) * staple) - np.real(np.exp(1j * cur) * staple))
                    acc = mask & ((dS >= 0) | (rng.random(cur.shape) < np.exp(np.minimum(dS, 0.0))))
                    acc_tot += int(np.sum(acc))
                    prop_tot += int(np.sum(mask))
                    cur = np.where(acc, prop, cur)
                U[..., mu] = (cur + np.pi) % (2 * np.pi) - np.pi
        return U, acc_tot / max(prop_tot, 1)

    n = U.shape[-1]
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            staple = np.zeros((L, L, L, L, n, n), dtype=complex)
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu_xpmu = np.roll(U[..., nu, :, :], -1, axis=mu)
                U_mu_xpnu_d = np.swapaxes(np.roll(U[..., mu, :, :], -1, axis=nu).conj(), -1, -2)
                U_nu_x_d = np.swapaxes(U[..., nu, :, :].conj(), -1, -2)
                staple += U_nu_xpmu @ U_mu_xpnu_d @ U_nu_x_d

                U_nu_xpmumnu_d = np.swapaxes(np.roll(np.roll(U[..., nu, :, :], -1, axis=mu), 1, axis=nu).conj(), -1, -2)
                U_mu_xmnu_d = np.swapaxes(np.roll(U[..., mu, :, :], 1, axis=nu).conj(), -1, -2)
                U_nu_xmnu = np.roll(U[..., nu, :, :], 1, axis=nu)
                staple += U_nu_xpmumnu_d @ U_mu_xmnu_d @ U_nu_xmnu
            cur = U[..., mu, :, :]
            cur_tr = np.real(np.einsum("...ij,...ji->...", cur, staple)) / n
            for _ in range(n_hits):
                delta = random_small_su_n(n, (L, L, L, L), eps)
                prop = delta @ cur
                prop_tr = np.real(np.einsum("...ij,...ji->...", prop, staple)) / n
                dS = beta * (prop_tr - cur_tr)
                acc = mask & ((dS >= 0) | (rng.random((L, L, L, L)) < np.exp(np.minimum(dS, 0.0))))
                acc_tot += int(np.sum(acc))
                prop_tot += int(np.sum(mask))
                cur = np.where(acc[..., None, None], prop, cur)
                cur_tr = np.where(acc, prop_tr, cur_tr)
            U[..., mu, :, :] = cur
    return project_su_n(U), acc_tot / max(prop_tot, 1)


def ape_smear_4d(U, alpha=0.5, n_steps=1, is_u1=False):
    V = U.copy()
    for _ in range(n_steps):
        Vnew = np.empty_like(V)
        if is_u1:
            for mu in range(4):
                z = (1.0 - alpha) * np.exp(1j * V[..., mu])
                for nu in range(4):
                    if nu == mu:
                        continue
                    sf = V[..., nu] + np.roll(V[..., mu], -1, axis=nu) - np.roll(V[..., nu], -1, axis=mu)
                    sb = -np.roll(V[..., nu], 1, axis=nu) + np.roll(V[..., mu], 1, axis=nu) + np.roll(np.roll(V[..., nu], -1, axis=mu), 1, axis=nu)
                    z += (alpha / 6.0) * (np.exp(1j * sf) + np.exp(1j * sb))
                Vnew[..., mu] = np.angle(z)
        else:
            def dag(A): return np.swapaxes(A.conj(), -1, -2)
            for mu in range(4):
                S = (1.0 - alpha) * V[..., mu, :, :]
                for nu in range(4):
                    if nu == mu:
                        continue
                    sf = V[..., nu, :, :] @ np.roll(V[..., mu, :, :], -1, axis=nu) @ dag(np.roll(V[..., nu, :, :], -1, axis=mu))
                    sb = dag(np.roll(V[..., nu, :, :], 1, axis=nu)) @ np.roll(V[..., mu, :, :], 1, axis=nu) @ np.roll(np.roll(V[..., nu, :, :], -1, axis=mu), 1, axis=nu)
                    S += (alpha / 6.0) * (sf + sb)
                Vnew[..., mu, :, :] = project_su_n(S)
        V = Vnew
    return V


def rg_block_2x_4d(U, is_u1=False):
    Vs = ape_smear_4d(U, alpha=0.5, n_steps=1, is_u1=is_u1)
    L = U.shape[0]
    assert L % 2 == 0
    if is_u1:
        Ub = np.empty((L // 2, L // 2, L // 2, L // 2, 4), dtype=float)
        for mu in range(4):
            two = Vs[..., mu] + np.roll(Vs[..., mu], -1, axis=mu)
            Ub[..., mu] = (two[::2, ::2, ::2, ::2] + np.pi) % (2 * np.pi) - np.pi
        return Ub
    n = U.shape[-1]
    Ub = np.empty((L // 2, L // 2, L // 2, L // 2, 4, n, n), dtype=complex)
    for mu in range(4):
        two = Vs[..., mu, :, :] @ np.roll(Vs[..., mu, :, :], -1, axis=mu)
        Ub[..., mu, :, :] = project_su_n(two[::2, ::2, ::2, ::2])
    return Ub


def measure_unit_cubes_4d(U, is_u1=False):
    if is_u1:
        Lx, Ly, Lz = U[..., 0], U[..., 1], U[..., 2]
        X00, X10, X01 = Lx, np.roll(Lx, -1, axis=1), np.roll(Lx, -1, axis=2)
        X11 = np.roll(X10, -1, axis=2)
        Y00, Y10, Y01 = Ly, np.roll(Ly, -1, axis=0), np.roll(Ly, -1, axis=2)
        Y11 = np.roll(Y10, -1, axis=2)
        Z00, Z10, Z01 = Lz, np.roll(Lz, -1, axis=0), np.roll(Lz, -1, axis=1)
        Z11 = np.roll(Z10, -1, axis=1)
        Fz0 = X00 + Y10 - X10 - Y00
        Fy0 = Z00 + X01 - Z10 - X00
        Fx0 = Y00 + Z01 - Y01 - Z00
        Fx1 = Z10 + Y11 - Z11 - Y10
        Fz1 = Y01 + X11 - Y11 - X01
        Fy1 = X10 + Z11 - X11 - Z01
        err = float(np.max(np.abs(np.exp(1j * (Fz0 + Fy1 + Fx0 + Fz1 + Fy0 + Fx1)) - 1.0)))
        D = float(np.mean([1.0 - np.cos(f) for f in [Fz0, Fy1, Fx0, Fz1, Fy0, Fx1]]))
        return err, D, 0.0

    def dag(A): return np.swapaxes(A.conj(), -1, -2)
    Lx, Ly, Lz = U[..., 0, :, :], U[..., 1, :, :], U[..., 2, :, :]
    X00, X10, X01 = Lx, np.roll(Lx, -1, axis=1), np.roll(Lx, -1, axis=2)
    X11 = np.roll(X10, -1, axis=2)
    Y00, Y10, Y01 = Ly, np.roll(Ly, -1, axis=0), np.roll(Ly, -1, axis=2)
    Y11 = np.roll(Y10, -1, axis=2)
    Z00, Z10, Z01 = Lz, np.roll(Lz, -1, axis=0), np.roll(Lz, -1, axis=1)
    Z11 = np.roll(Z10, -1, axis=1)
    Fz0 = X00 @ Y10 @ dag(X10) @ dag(Y00)
    Fy0 = Z00 @ X01 @ dag(Z10) @ dag(X00)
    Fx0 = Y00 @ Z01 @ dag(Y01) @ dag(Z00)
    Fx1 = X00 @ (Z10 @ Y11 @ dag(Z11) @ dag(Y10)) @ dag(X00)
    Fz1 = Z00 @ (Y01 @ X11 @ dag(Y11) @ dag(X01)) @ dag(Z00)
    Fy1 = Y00 @ (X10 @ Z11 @ dag(X11) @ dag(Z01)) @ dag(Y00)
    prod = Fz0 @ Fy1 @ Fx0 @ Fz1 @ Fy0 @ Fx1
    n = U.shape[-1]
    err = float(np.max(np.linalg.norm(prod - np.eye(n, dtype=complex), axis=(-2, -1))))
    faces = [Fz0, Fy1, Fx0, Fz1, Fy0, Fx1]
    D = float(np.mean([1.0 - np.real(np.trace(f, axis1=-2, axis2=-1)) / n for f in faces]))
    comms = []
    for i in range(6):
        for j in range(i + 1, 6):
            cm = faces[i] @ faces[j] @ dag(faces[i]) @ dag(faces[j])
            comms.append(np.mean(1.0 - np.real(np.trace(cm, axis1=-2, axis2=-1)) / n))
    return err, D, float(np.mean(comms))


def part2_fat_link_rg_doubling():
    print("=" * 104)
    print("PART 2: REAL 4D GAUGE-COVARIANT RG BLOCKING (6^4 -> 3^4 FAT-LINK DOUBLING) — U(1) vs SU(2), SU(3), SU(4)")
    print("=" * 104)
    print("  Comparison at MATCHED UV smoothness (1-step APE smear at R=1 vs 2x RG-blocked super-links at R=2):")
    print("  If thin-loop UV noise were responsible, BOTH U(1) and SU(N) would behave identically.")
    print("  Instead, watch the RG doubling step on D_fat(1)->D_fat(2), C_fat(1)->C_fat(2), and")
    print("  the linear GTG RG coordinate: Delta(1/sqrt(C)) = 1/sqrt(C_fat(1)) - 1/sqrt(C_fat(2))!")
    print()
    print(f"  {'Group':>6s} | {'beta':>5s} | {'acc':>4s} | {'D_fat(1)':>8s} | {'D_fat(2)':>8s} | {'D2/D1':>6s} | {'C_fat(1)':>9s} | {'C_fat(2)':>9s} | {'C2/C1':>6s} | {'Delta(1/sqrt C)':>15s}")
    print("  " + "-" * 104)

    L = 6
    configs = [
        ("U(1)",  1, True,   2.0, 0.70),
        ("U(1)",  1, True,   3.0, 0.55),
        ("SU(2)", 2, False,  2.5, 0.50),
        ("SU(2)", 2, False,  4.0, 0.38),
        ("SU(3)", 3, False,  6.0, 0.30),
        ("SU(3)", 3, False, 10.0, 0.22),
        ("SU(4)", 4, False, 11.0, 0.16),
        ("SU(4)", 4, False, 18.0, 0.11),
    ]

    for grp, n, is_u1, beta, eps in configs:
        if is_u1:
            U = np.zeros((L, L, L, L, 4), dtype=float)
        else:
            U = np.broadcast_to(np.eye(n, dtype=complex), (L, L, L, L, 4, n, n)).copy()

        cur_eps = eps
        for sw in range(26):
            U, acc = metropolis_sweep_4d(U, beta, cur_eps, n_hits=3, is_u1=is_u1)
            if sw < 14:
                if acc < 0.38: cur_eps *= 0.82
                elif acc > 0.62: cur_eps = min(cur_eps * 1.18, np.pi if is_u1 else 1.5)

        d1_l, d2_l, c1_l, c2_l, acc_l = [], [], [], [], []
        for _ in range(12):
            for _s in range(2):
                U, acc = metropolis_sweep_4d(U, beta, cur_eps, n_hits=3, is_u1=is_u1)
                acc_l.append(acc)
            U_s1 = ape_smear_4d(U, alpha=0.5, n_steps=1, is_u1=is_u1)
            U_b2 = ape_smear_4d(rg_block_2x_4d(U, is_u1=is_u1), alpha=0.5, n_steps=1, is_u1=is_u1)
            e1, d1, c1 = measure_unit_cubes_4d(U_s1, is_u1=is_u1)
            e2, d2, c2 = measure_unit_cubes_4d(U_b2, is_u1=is_u1)
            assert e1 < 1e-12 and e2 < 1e-12
            d1_l.append(d1); d2_l.append(d2)
            c1_l.append(c1); c2_l.append(c2)

        D1, D2 = float(np.mean(d1_l)), float(np.mean(d2_l))
        C1, C2 = float(np.mean(c1_l)), float(np.mean(c2_l))
        if is_u1:
            delta_str = "   0 (Abelian)"
            c_ratio = "   ---"
        else:
            dec = 1.0 / math.sqrt(C1) - 1.0 / math.sqrt(C2)
            delta_str = f"{dec:+15.5f}"
            c_ratio = f"{C2 / C1:6.2f}"
        print(f"  {grp:>6s} | {beta:5.1f} | {np.mean(acc_l):4.2f} | {D1:8.5f} | {D2:8.5f} | {D2/D1:6.2f} | {C1:9.6f} | {C2:9.6f} | {c_ratio} | {delta_str}")


if __name__ == "__main__":
    part1_riccati_commutator_tax()
    part2_fat_link_rg_doubling()
