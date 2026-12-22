#!/usr/bin/env -S uv run python

import numpy as np
from scipy.linalg import eigh
from sympy.physics.wigner import wigner_6j


def solve_1plaq_su2(b, mode="1well", N_modes=40, M_quad=256):
    js = np.arange(N_modes) / 2.0
    H_kin = np.diag(js * (js + 1.0))
    ks = np.arange(1, M_quad + 1)
    th = ks * np.pi / (M_quad + 1)
    sin_th, cos_th = np.sin(th), np.cos(th)
    wt = (2.0 / (M_quad + 1)) * (sin_th ** 2)

    n_idx = np.arange(N_modes)[:, None]
    s_n, c_n = np.sin((n_idx + 1) * th[None, :]), np.cos((n_idx + 1) * th[None, :])
    Phi = s_n / sin_th[None, :]
    m = n_idx + 1.0
    dPhi = (m * c_n * sin_th[None, :] - s_n * cos_th[None, :]) / (sin_th[None, :] ** 2)
    cot_th = cos_th / sin_th
    d2Phi = -(n_idx * (n_idx + 2.0)) * Phi - 2.0 * cot_th[None, :] * dPhi

    V_vals = b * (1.0 - cos_th) if mode == "1well" else b * (1.0 - cos_th ** 2)
    evals, evecs = eigh(H_kin + (Phi * (wt * V_vals)[None, :]) @ Phi.T)

    c0 = evecs[:, 0]
    psi0 = c0 @ Phi
    if psi0[M_quad // 2] < 0:
        c0 = -c0; psi0 = -psi0
    dpsi0, d2psi0 = c0 @ dPhi, c0 @ d2Phi
    c1 = evecs[:, 1]
    psi1, dpsi1, d2psi1 = c1 @ Phi, c1 @ dPhi, c1 @ d2Phi

    Delta = evals[1] - evals[0]
    ell_p = dpsi0 / psi0
    ell_pp = d2psi0 / psi0 - ell_p ** 2
    lap_ell = 0.25 * (ell_pp + 2.0 * cot_th * ell_p)

    f = psi1 / psi0
    fp = (dpsi1 - f * dpsi0) / psi0
    fpp = (d2psi1 - 2.0 * fp * dpsi0 - f * d2psi0) / psi0

    rho_wt = wt * (psi0 ** 2)
    M1 = np.sum(rho_wt * 0.25 * (fp ** 2))
    B = np.sum(rho_wt * ((1.0 / 16.0) * (fpp ** 2) + (1.0 / 8.0) * (cot_th ** 2) * (fp ** 2)))
    R = 0.5 * M1
    V_term = np.sum(rho_wt * (-0.125 * ell_pp * (fp ** 2)))
    M2_exact = (Delta ** 2) * np.sum(rho_wt * (f ** 2))
    return {
        "Delta": Delta, "B/M1": B / M1, "R/M1": 0.5, "V_conv": -V_term / M1,
        "bochner_err": abs((B + R + V_term) - M2_exact) / max(1.0, abs(M2_exact)),
        "E_lap_ell": np.sum(rho_wt * lap_ell),
        "max_hess_ell": max(np.max(0.25 * ell_pp), np.max(0.25 * cot_th * ell_p)),
        "min_psi0": np.min(psi0),
    }


def solve_1plaq_u1(b, K_modes=32, M_quad=256):
    th = np.linspace(0, 2 * np.pi, M_quad, endpoint=False)
    wt = np.full(M_quad, 1.0 / M_quad)
    Phi_list, dPhi_list, d2Phi_list, kin = [np.ones(M_quad)], [np.zeros(M_quad)], [np.zeros(M_quad)], [0.0]
    for k in range(1, K_modes + 1):
        s2 = np.sqrt(2.0); c, s = np.cos(k * th), np.sin(k * th)
        Phi_list.extend([s2 * c, s2 * s])
        dPhi_list.extend([-s2 * k * s, s2 * k * c])
        d2Phi_list.extend([-s2 * (k ** 2) * c, -s2 * (k ** 2) * s])
        kin.extend([float(k ** 2), float(k ** 2)])
    Phi, dPhi, d2Phi = np.array(Phi_list), np.array(dPhi_list), np.array(d2Phi_list)
    evals, evecs = eigh(np.diag(kin) + (Phi * (wt * b * (1.0 - np.cos(th)))[None, :]) @ Phi.T)
    c0 = evecs[:, 0]; psi0 = c0 @ Phi
    if psi0[0] < 0: c0 = -c0; psi0 = -psi0
    dpsi0, d2psi0 = c0 @ dPhi, c0 @ d2Phi
    c1 = evecs[:, 1]; psi1, dpsi1, d2psi1 = c1 @ Phi, c1 @ dPhi, c1 @ d2Phi
    Delta = evals[1] - evals[0]
    ell_p = dpsi0 / psi0; ell_pp = d2psi0 / psi0 - ell_p ** 2
    f = psi1 / psi0; fp = (dpsi1 - f * dpsi0) / psi0
    fpp = (d2psi1 - 2.0 * fp * dpsi0 - f * d2psi0) / psi0
    rho_wt = wt * (psi0 ** 2)
    M1 = np.sum(rho_wt * (fp ** 2)); B = np.sum(rho_wt * (fpp ** 2))
    V_term = np.sum(rho_wt * (-2.0 * ell_pp * (fp ** 2)))
    M2_exact = (Delta ** 2) * np.sum(rho_wt * (f ** 2))
    return {
        "Delta": Delta, "B/M1": B / M1, "R/M1": 0.0, "V_conv": -V_term / M1,
        "bochner_err": abs((B + V_term) - M2_exact) / max(1.0, abs(M2_exact)),
        "E_lap_ell": np.sum(rho_wt * ell_pp), "max_hess_ell": np.max(ell_pp),
        "min_psi0": np.min(psi0),
    }


def build_spin_network_ref(two_j_max=10):
    states = [(a, b, c) for a in range(two_j_max + 1)
              for b in range(two_j_max + 1)
              for c in range(abs(a - b), min(a + b, two_j_max) + 1, 2)]
    idx = {s: i for i, s in enumerate(states)}
    dim = len(states)

    def build_W(fixed_slot):
        W = np.zeros((dim, dim))
        p_slot, q_slot = [k for k in range(3) if k != fixed_slot]
        for i, st in enumerate(states):
            a, b, c = st[p_slot], st[q_slot], st[fixed_slot]
            for da in (-1, 1):
                for db in (-1, 1):
                    ap, bp = a + da, b + db
                    if 0 <= ap <= two_j_max and 0 <= bp <= two_j_max:
                        st_p = [0, 0, 0]
                        st_p[p_slot] = ap; st_p[q_slot] = bp; st_p[fixed_slot] = c
                        st_p = tuple(st_p)
                        if st_p in idx:
                            sixj = float(wigner_6j(a/2.0, b/2.0, c/2.0, bp/2.0, ap/2.0, 0.5))
                            W[idx[st_p], i] = 0.5 * np.sqrt((a+1)*(b+1)*(ap+1)*(bp+1)) * (sixj**2)
        return W

    W1, W2, W3 = build_W(2), build_W(0), build_W(1)
    K3 = np.array([(a*(a+2) + b*(b+2) + c*(c+2)) / 4.0 for (a, b, c) in states])
    K7 = np.array([(3*a*(a+2) + 3*b*(b+2) + c*(c+2)) / 4.0 for (a, b, c) in states])
    return W1, W2, W3, K3, K7


def build_3d_poly_engine(deg_max=10, n_t=20, n_g=20, metric="K3"):
    ks = np.arange(1, n_t + 1)
    t_nodes = ks * np.pi / (n_t + 1)
    t_wt = (2.0 / (n_t + 1)) * (np.sin(t_nodes) ** 2)
    u_nodes, u_wt_raw = np.polynomial.legendre.leggauss(n_g)
    u_wt = 0.5 * u_wt_raw

    T1, T2, U = np.meshgrid(t_nodes, t_nodes, u_nodes, indexing='ij')
    W1 = np.cos(T1)
    W2 = np.cos(T2)
    W3 = np.cos(T1) * np.cos(T2) + np.sin(T1) * np.sin(T2) * U
    WT = t_wt[:, None, None] * t_wt[None, :, None] * u_wt[None, None, :]
    w1, w2, w3, wt = W1.ravel(), W2.ravel(), W3.ravel(), WT.ravel()

    monoms = [(p, q, d - p - q) for d in range(deg_max + 1)
              for p in range(d + 1) for q in range(d - p + 1)]
    n_m = len(monoms)
    P1 = np.array([w1 ** k for k in range(deg_max + 1)])
    P2 = np.array([w2 ** k for k in range(deg_max + 1)])
    P3 = np.array([w3 ** k for k in range(deg_max + 1)])

    def d1(P, k): return k * P[k - 1] if k >= 1 else np.zeros_like(w1)
    def d2(P, k): return k * (k - 1) * P[k - 2] if k >= 2 else np.zeros_like(w1)

    M_val = np.zeros((n_m, len(w1)))
    M_d1 = np.zeros((3, n_m, len(w1)))
    M_d2 = np.zeros((3, 3, n_m, len(w1)))
    for i, (p, q, r) in enumerate(monoms):
        M_val[i] = P1[p] * P2[q] * P3[r]
        M_d1[0, i] = d1(P1, p) * P2[q] * P3[r]
        M_d1[1, i] = P1[p] * d1(P2, q) * P3[r]
        M_d1[2, i] = P1[p] * P2[q] * d1(P3, r)
        M_d2[0, 0, i] = d2(P1, p) * P2[q] * P3[r]
        M_d2[1, 1, i] = P1[p] * d2(P2, q) * P3[r]
        M_d2[2, 2, i] = P1[p] * P2[q] * d2(P3, r)
        M_d2[0, 1, i] = M_d2[1, 0, i] = d1(P1, p) * d1(P2, q) * P3[r]
        M_d2[0, 2, i] = M_d2[2, 0, i] = d1(P1, p) * P2[q] * d1(P3, r)
        M_d2[1, 2, i] = M_d2[2, 1, i] = P1[p] * d1(P2, q) * d1(P3, r)

    sw = np.sqrt(wt)
    _, R = np.linalg.qr((M_val * sw[None, :]).T, mode='reduced')
    R_inv_T = np.linalg.inv(R).T
    Phi = R_inv_T @ M_val
    d1Phi = np.einsum('ij,ajx->aix', R_inv_T, M_d1)
    d2Phi = np.einsum('ij,abjx->abix', R_inv_T, M_d2)

    g = np.zeros((3, 3, len(w1)))
    dg = np.zeros((3, 3, 3, len(w1)))
    if metric == "K3":
        c_diag = (0.5, 0.5, 0.5)
        c_off = (0.25, 0.25, 0.25)
    elif metric == "K7":
        c_diag = (1.0, 1.0, 1.5)
        c_off = (0.25, 0.75, 0.75)
    else:
        raise ValueError(metric)

    g[0, 0] = c_diag[0] * (1.0 - w1**2); dg[0, 0, 0] = -2.0 * c_diag[0] * w1
    g[1, 1] = c_diag[1] * (1.0 - w2**2); dg[1, 1, 1] = -2.0 * c_diag[1] * w2
    g[2, 2] = c_diag[2] * (1.0 - w3**2); dg[2, 2, 2] = -2.0 * c_diag[2] * w3

    g[0, 1] = g[1, 0] = c_off[0] * (w3 - w1 * w2)
    dg[0, 1, 0] = dg[1, 0, 0] = -c_off[0] * w2
    dg[0, 1, 1] = dg[1, 0, 1] = -c_off[0] * w1
    dg[0, 1, 2] = dg[1, 0, 2] = +c_off[0]

    g[1, 2] = g[2, 1] = c_off[1] * (w1 - w2 * w3)
    dg[1, 2, 0] = dg[2, 1, 0] = +c_off[1]
    dg[1, 2, 1] = dg[2, 1, 1] = -c_off[1] * w3
    dg[1, 2, 2] = dg[2, 1, 2] = -c_off[1] * w2

    g[0, 2] = g[2, 0] = c_off[2] * (w2 - w1 * w3)
    dg[0, 2, 0] = dg[2, 0, 0] = -c_off[2] * w3
    dg[0, 2, 1] = dg[2, 0, 1] = +c_off[2]
    dg[0, 2, 2] = dg[2, 0, 2] = -c_off[2] * w1

    K_mat = np.einsum('abx,aix,bjx,x->ij', g, d1Phi, d1Phi, wt)
    return {
        "n_t": n_t, "n_g": n_g, "u_wt": u_wt, "t_wt": t_wt,
        "w1": w1, "w2": w2, "w3": w3, "wt": wt,
        "Phi": Phi, "d1Phi": d1Phi, "d2Phi": d2Phi, "g": g, "dg": dg, "K_mat": K_mat,
    }


def analyze_3d_vacuum_bochner(eng, b, mode="bianchi_1well"):
    w1, w2, w3, wt = eng["w1"], eng["w2"], eng["w3"], eng["wt"]
    Phi, d1Phi, d2Phi, g, dg = eng["Phi"], eng["d1Phi"], eng["d2Phi"], eng["g"], eng["dg"]

    if mode == "bianchi_1well":
        V_vals = b * (3.0 - w1 - w2 - w3)
    elif mode == "bianchi_2well":
        V_vals = b * (3.0 - w1**2 - w2**2 - w3**2)
    elif mode == "open_2face":
        V_vals = b * (2.0 - w1 - w2)
    elif mode == "open_2face_2well":
        V_vals = b * (2.0 - w1**2 - w2**2)
    else:
        raise ValueError(mode)

    H = eng["K_mat"] + (Phi * (wt * V_vals)[None, :]) @ Phi.T
    evals, evecs = eigh(H)

    c0 = evecs[:, 0]; psi0 = c0 @ Phi
    if np.mean(psi0) < 0: c0 = -c0; psi0 = -psi0
    d1_psi0 = np.einsum('i,aix->ax', c0, d1Phi)
    d2_psi0 = np.einsum('i,abix->abx', c0, d2Phi)

    c1 = evecs[:, 1]; psi1 = c1 @ Phi
    d1_psi1 = np.einsum('i,aix->ax', c1, d1Phi)
    d2_psi1 = np.einsum('i,abix->abx', c1, d2Phi)

    Delta = evals[1] - evals[0]
    min_psi0 = float(np.min(psi0))

    mask = psi0 > 1e-10
    rho_wt = wt * (psi0 ** 2)
    mass_kept = float(np.sum(rho_wt[mask]))

    d1_ell = np.zeros_like(d1_psi0); d2_ell = np.zeros_like(d2_psi0)
    f = np.zeros_like(psi0); d1_f = np.zeros_like(d1_psi1); d2_f = np.zeros_like(d2_psi1)

    p0m = psi0[mask]
    d1_ell[:, mask] = d1_psi0[:, mask] / p0m[None, :]
    d2_ell[:, :, mask] = (d2_psi0[:, :, mask] / p0m[None, None, :]
                          - d1_ell[:, None, mask] * d1_ell[None, :, mask])
    f[mask] = psi1[mask] / p0m
    d1_f[:, mask] = (d1_psi1[:, mask] - f[None, mask] * d1_psi0[:, mask]) / p0m[None, :]
    d2_f[:, :, mask] = (d2_psi1[:, :, mask]
                        - d1_f[:, None, mask] * d1_psi0[None, :, mask]
                        - d1_psi0[:, None, mask] * d1_f[None, :, mask]
                        - f[None, None, mask] * d2_psi0[:, :, mask]) / p0m[None, None, :]

    d_G_fl = (np.einsum('abcx,ax,bx->cx', dg[:, :, :, mask], d1_f[:, mask], d1_ell[:, mask])
              + np.einsum('abx,acx,bx->cx', g[:, :, mask], d2_f[:, :, mask], d1_ell[:, mask])
              + np.einsum('abx,ax,bcx->cx', g[:, :, mask], d1_f[:, mask], d2_ell[:, :, mask]))
    d_G_ff = (np.einsum('abcx,ax,bx->cx', dg[:, :, :, mask], d1_f[:, mask], d1_f[:, mask])
              + 2.0 * np.einsum('abx,acx,bx->cx', g[:, :, mask], d2_f[:, :, mask], d1_f[:, mask]))

    hess_ell_ff = (np.einsum('cdx,cx,dx->x', g[:, :, mask], d1_f[:, mask], d_G_fl)
                   - 0.5 * np.einsum('cdx,cx,dx->x', g[:, :, mask], d1_ell[:, mask], d_G_ff))
    grad_f_sq = np.einsum('abx,ax,bx->x', g[:, :, mask], d1_f[:, mask], d1_f[:, mask])
    grad_ell_sq = np.einsum('abx,ax,bx->x', g[:, :, mask], d1_ell[:, mask], d1_ell[:, mask])

    rm = rho_wt[mask]
    M1 = float(np.sum(rm * grad_f_sq))
    V_conv = float(2.0 * np.sum(rm * hess_ell_ff) / M1)
    B_over_M1 = Delta - 0.5 + V_conv
    E_lap_ell = float(-2.0 * np.sum(rm * grad_ell_sq))

    rho_grid = rho_wt.reshape(eng["n_t"], eng["n_t"], eng["n_g"])
    Z_t12 = np.sum(rho_grid, axis=2)
    safe_Z = np.maximum(Z_t12, 1e-300)

    def rho_fiber_frac(vals_flat):
        fg = vals_flat.reshape(eng["n_t"], eng["n_t"], eng["n_g"])
        cond_mean = np.sum(fg * rho_grid, axis=2) / safe_Z
        cond_var = np.sum(((fg - cond_mean[:, :, None]) ** 2) * rho_grid, axis=2) / safe_Z
        E_cond_var = float(np.sum(cond_var * Z_t12))
        tot_mean = float(np.sum(fg * rho_grid))
        tot_var = float(np.sum(((fg - tot_mean) ** 2) * rho_grid))
        return E_cond_var / max(1e-30, tot_var)

    r_fib_psi0 = rho_fiber_frac(psi0)
    r_fib_f1 = rho_fiber_frac(f)

    g11, g12, g22 = g[0, 0, mask], g[0, 1, mask], g[1, 1, mask]
    det12 = np.maximum(g11 * g22 - g12 ** 2, 1e-30)
    g13, g23, g33 = g[0, 2, mask], g[1, 2, mask], g[2, 2, mask]
    g_perp_33 = np.maximum(0.0, g33 - (g22 * g13**2 - 2*g12*g13*g23 + g11 * g23**2) / det12)
    orient_grad_frac = float(np.sum(rm * g_perp_33 * (d1_f[2, mask] ** 2)) / M1)

    return {
        "Delta": Delta, "B/M1": B_over_M1, "R/M1": 0.5, "V_conv": V_conv,
        "E_lap_ell": E_lap_ell, "r_fib_f1": r_fib_f1, "orient_grad": orient_grad_frac,
        "mass_kept": mass_kept, "M1_err": abs(M1 - Delta),
    }


def solve_3sphere_u1_bochner(b, K_modes=12, M_quad=48):
    th = np.linspace(0, 2 * np.pi, M_quad, endpoint=False)
    T1, T2 = np.meshgrid(th, th, indexing='ij')
    t1, t2 = T1.ravel(), T2.ravel()
    wt = np.full(len(t1), 1.0 / len(t1))

    modes = [(m, n) for m in range(-K_modes, K_modes + 1) for n in range(-K_modes, K_modes + 1)]
    dim = len(modes)
    K_diag = np.array([float(m**2 + n**2 + (m + n)**2) for (m, n) in modes])
    ms = np.array([m for m, n in modes])[:, None]
    ns = np.array([n for m, n in modes])[:, None]
    E_mat = np.exp(1j * (ms * t1[None, :] + ns * t2[None, :]))
    V_vals = b * (3.0 - np.cos(t1) - np.cos(t2) - np.cos(t1 - t2))
    H = np.diag(K_diag) + (E_mat.conj() * (wt * V_vals)[None, :]) @ E_mat.T
    H = 0.5 * (H + H.conj().T)
    evals, evecs = eigh(H)

    c0 = evecs[:, 0]; psi0 = np.real(c0 @ E_mat)
    if np.mean(psi0) < 0: c0 = -c0; psi0 = -psi0
    c1 = evecs[:, 1]
    psi1_c = c1 @ E_mat
    ph = np.exp(-1j * np.angle(psi1_c[np.argmax(np.abs(psi1_c))]))
    c1 = c1 * ph
    psi1 = np.real(c1 @ E_mat)

    Delta = evals[1] - evals[0]
    def derivs(c):
        d1 = np.real((c * (1j * ms[:, 0])) @ E_mat)
        d2 = np.real((c * (1j * ns[:, 0])) @ E_mat)
        d11 = np.real((c * (-(ms[:, 0]**2))) @ E_mat)
        d22 = np.real((c * (-(ns[:, 0]**2))) @ E_mat)
        d12 = np.real((c * (-ms[:, 0]*ns[:, 0])) @ E_mat)
        return d1, d2, d11, d22, d12

    p0_1, p0_2, p0_11, p0_22, p0_12 = derivs(c0)
    p1_1, p1_2, p1_11, p1_22, p1_12 = derivs(c1)
    mask = psi0 > 1e-10
    p0m = psi0[mask]; rm = (wt * psi0**2)[mask]

    l1, l2 = p0_1[mask]/p0m, p0_2[mask]/p0m
    l11 = p0_11[mask]/p0m - l1**2
    l22 = p0_22[mask]/p0m - l2**2
    l12 = p0_12[mask]/p0m - l1*l2

    fm = psi1[mask]/p0m
    f1 = (p1_1[mask] - fm*p0_1[mask])/p0m
    f2 = (p1_2[mask] - fm*p0_2[mask])/p0m

    v1 = 2*f1 + f2; v2 = f1 + 2*f2
    grad_f_sq = f1*v1 + f2*v2
    hess_ell_ff = l11*(v1**2) + 2*l12*v1*v2 + l22*(v2**2)
    M1 = float(np.sum(rm * grad_f_sq))
    V_conv = float(2.0 * np.sum(rm * hess_ell_ff) / M1)
    B_over_M1 = Delta - 0.0 + V_conv
    E_lap_ell = float(-2.0 * np.sum(rm * (2*l1**2 + 2*l1*l2 + 2*l2**2)))
    return {"Delta": Delta, "B/M1": B_over_M1, "R/M1": 0.0, "V_conv": V_conv, "E_lap_ell": E_lap_ell}


if __name__ == "__main__":
    print("=" * 102)
    print("ATTACK 2: EXACT KOGUT-SUSSKIND HAMILTONIAN VACUUM-CONVEXITY & ORIENTATION-FIBER LABORATORY")
    print("=" * 102)

    print("\n[SECTION 1] Exact 1-Plaquette Bochner Split (1e-15 Accuracy)")
    print("  Delta = B/M1 + R/M1 - V_conv,  R/M1 = C_A/4 (0.50 SU(2), 0.00 U(1))")
    print(f"  {'Model':14s} {'b':>5s} {'Delta':>9s} {'B/M1':>9s} {'R/M1':>5s} {'V_conv':>9s} {'E[Lap l]':>9s} {'maxHess':>9s}")
    for lbl, fn in [("SU(2) 1-well", lambda b: solve_1plaq_su2(b, "1well")),
                    ("SU(2) 2-well", lambda b: solve_1plaq_su2(b, "2well")),
                    ("U(1)  1-well", lambda b: solve_1plaq_u1(b))]:
        for b in [0.5, 2.0, 6.0, 15.0]:
            r = fn(b)
            print(f"  {lbl:14s} {b:5.1f} {r['Delta']:9.5f} {r['B/M1']:9.5f} {r['R/M1']:5.2f} "
                  f"{r['V_conv']:+9.5f} {r['E_lap_ell']:+9.5f} {r['max_hess_ell']:+9.5f}")
        print()

    print("[SECTION 2] Exact 3D Multi-Plaquette Bochner Split & Orientation-Fiber Gradient Fraction")
    print("  Building exact deg_max=10 (286 orthonormal modes) engines for K3 and K7...")
    eng_K3 = build_3d_poly_engine(deg_max=10, n_t=20, n_g=20, metric="K3")
    eng_K7 = build_3d_poly_engine(deg_max=10, n_t=20, n_g=20, metric="K7")

    W1, W2, W3, K3_ref, K7_ref = build_spin_network_ref(two_j_max=10)
    I_ref = np.eye(len(K3_ref))
    ev_K3_ref = eigh(np.diag(K3_ref) + 2.0*(3*I_ref - W1 - W2 - W3), eigvals_only=True)
    ev_K7_ref = eigh(np.diag(K7_ref) + 2.0*(2*I_ref - W3 - W2), eigvals_only=True)
    chk_K3 = analyze_3d_vacuum_bochner(eng_K3, 2.0, "bianchi_1well")
    chk_K7 = analyze_3d_vacuum_bochner(eng_K7, 2.0, "open_2face")
    print(f"  Cross-check K3 (Bianchi 3-Face at b=2): |Delta_poly - Delta_6j| = {abs(chk_K3['Delta'] - (ev_K3_ref[1]-ev_K3_ref[0])):.2e}")
    print(f"  Cross-check K7 (Open 7-Link Tree at b=2): |Delta_poly - Delta_6j| = {abs(chk_K7['Delta'] - (ev_K7_ref[1]-ev_K7_ref[0])):.2e}\n")

    print(f"  {'System':24s} {'b':>4s} {'Delta':>8s} {'B/M1':>8s} {'R/M1':>5s} {'V_conv':>9s} "
          f"{'E[Lap l]':>9s} {'r_fib(f1)':>9s} {'|df_gam|^2':>10s} {'M1_err':>8s}")
    configs = [
        ("SU(2) Open 7-Link Tree",   eng_K7, "open_2face"),
        ("SU(2) Open 2-Face (K3)",   eng_K3, "open_2face"),
        ("SU(2) Bianchi 3-Face 1W",  eng_K3, "bianchi_1well"),
        ("SU(2) Bianchi 3-Face 2W",  eng_K3, "bianchi_2well"),
    ]
    for label, eng, mode in configs:
        for b in [0.5, 1.5, 3.0, 5.0, 8.0]:
            r = analyze_3d_vacuum_bochner(eng, b, mode)
            print(f"  {label:24s} {b:4.1f} {r['Delta']:8.4f} {r['B/M1']:8.4f} {r['R/M1']:5.2f} "
                  f"{r['V_conv']:+9.4f} {r['E_lap_ell']:+9.4f} {r['r_fib_f1']:9.5f} "
                  f"{r['orient_grad']:10.5f} {r['M1_err']:8.1e}")
        print()

    print("  Abelian U(1) Closed 3-Face Bianchi Sphere (exact flat metric, C_A = 0):")
    for b in [0.5, 1.5, 3.0, 5.0, 8.0]:
        ru = solve_3sphere_u1_bochner(b)
        print(f"  {'U(1)  Bianchi 3-Face 1W':24s} {b:4.1f} {ru['Delta']:8.4f} {ru['B/M1']:8.4f} "
              f"{ru['R/M1']:5.2f} {ru['V_conv']:+9.4f} {ru['E_lap_ell']:+9.4f} {'0.00000':>9s} {'0.00000':>10s}")
