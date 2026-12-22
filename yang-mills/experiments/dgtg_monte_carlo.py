#!/usr/bin/env -S uv run python

import math
import pathlib
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "yang-mills" / "data" / "dgtg_monte_carlo.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)



def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], axis=-1)


def qconj(a):
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def qad(h, v):
    vq = np.concatenate([np.zeros_like(v[..., :1]), v], axis=-1)
    return qmul(qmul(h, vq), qconj(h))[..., 1:]


def qexp_im(v):
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    sinc = np.where(n > 1e-7, np.sin(n) / np.where(n > 1e-7, n, 1.0),
                    1.0 - n**2 / 6.0 + n**4 / 120.0)
    return np.concatenate([np.cos(n), sinc * v], axis=-1)


def su2_heatbath_update(V_staple, beta, rng):
    shape = V_staple.shape[:-1]
    Vm = V_staple.reshape(-1, 4)
    k_norm = np.linalg.norm(Vm, axis=-1)
    alpha = beta * k_norm
    n_sites = len(alpha)
    x0 = np.empty(n_sites)
    done = alpha < 1e-10
    if np.any(done):
        u4 = rng.standard_normal((int(np.sum(done)), 4))
        u4 /= np.linalg.norm(u4, axis=-1, keepdims=True)
        x0[done] = u4[:, 0]
    while not np.all(done):
        idx = np.where(~done)[0]
        a = alpha[idx]
        m = len(idx)
        r1 = np.maximum(rng.random(m), 1e-15)
        r2 = np.maximum(rng.random(m), 1e-15)
        r3 = rng.random(m)
        lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r3) ** 2) * np.log(r2)) / (2.0 * a)
        r4 = rng.random(m)
        acc = (r4 ** 2 <= 1.0 - lam2) & (lam2 <= 1.0)
        x0[idx[acc]] = 1.0 - 2.0 * lam2[acc]
        done[idx[acc]] = True
    v3 = rng.standard_normal((n_sites, 3))
    v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
    rad = np.sqrt(np.maximum(1.0 - x0 ** 2, 0.0))
    X_q = np.concatenate([x0[:, None], rad[:, None] * v3], axis=-1)
    V_hat = Vm / np.where(k_norm[:, None] > 1e-12, k_norm[:, None], 1.0)
    U_new = qmul(X_q, qconj(V_hat))
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return U_new.reshape(shape + (4,))


def su2_overrelax_update(U_old, V_staple):
    k_norm = np.linalg.norm(V_staple, axis=-1, keepdims=True)
    V_hat = V_staple / np.where(k_norm > 1e-12, k_norm, 1.0)
    Vh_c = qconj(V_hat)
    U_new = qmul(qmul(Vh_c, qconj(U_old)), Vh_c)
    U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
    return np.where(k_norm > 1e-12, U_new, U_old)


def su2_staples_4d(U, mu):
    V = np.zeros(U.shape[:4] + (4,), dtype=np.float64)
    U_mu = U[..., mu, :]
    for nu in range(4):
        if nu == mu:
            continue
        U_nu = U[..., nu, :]
        V += qmul(qmul(np.roll(U_nu, -1, axis=mu), qconj(np.roll(U_mu, -1, axis=nu))), qconj(U_nu))
        V += qmul(qmul(qconj(np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu)),
                       qconj(np.roll(U_mu, +1, axis=nu))),
                  np.roll(U_nu, +1, axis=nu))
    return V


def su2_sweep(U, beta, rng, overrelax=False):
    T, L = U.shape[0], U.shape[1]
    coords = np.indices((T, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            V = su2_staples_4d(U, mu)
            if overrelax:
                U[mask, mu, :] = su2_overrelax_update(U[mask, mu, :], V[mask])
            else:
                U[mask, mu, :] = su2_heatbath_update(V[mask], beta, rng)


def su2_3d_wilson_flow_slices(X_slices, t_flow, n_steps=12):
    if t_flow <= 0.0:
        return X_slices.copy()
    dt = t_flow / n_steps
    X = X_slices.copy()

    def force_3d(Xcur):
        Z = np.zeros(Xcur.shape[:-1] + (3,), dtype=np.float64)
        for i in range(3):
            ax_i = i + 1
            Xi = Xcur[..., i, :]
            S = np.zeros_like(Xi)
            for j in range(3):
                if j == i:
                    continue
                ax_j = j + 1
                Xj = Xcur[..., j, :]
                S += qmul(qmul(np.roll(Xj, -1, axis=ax_i), qconj(np.roll(Xi, -1, axis=ax_j))), qconj(Xj))
                S += qmul(qmul(qconj(np.roll(np.roll(Xj, -1, axis=ax_i), +1, axis=ax_j)),
                               qconj(np.roll(Xi, +1, axis=ax_j))),
                          np.roll(Xj, +1, axis=ax_j))
            Z[..., i, :] = -qmul(Xi, S)[..., 1:]
        return Z

    for _ in range(n_steps):
        Z0 = dt * force_3d(X)
        W1 = qmul(qexp_im(0.25 * Z0), X)
        Z1 = dt * force_3d(W1)
        W2 = qmul(qexp_im((8.0/9.0)*Z1 - (17.0/36.0)*Z0), W1)
        Z2 = dt * force_3d(W2)
        X = qmul(qexp_im(0.75*Z2 - (8.0/9.0)*Z1 + (17.0/36.0)*Z0), W2)
        X /= np.linalg.norm(X, axis=-1, keepdims=True)
    return X


def su2_clover_3d(X_slices):
    pairs = [(1, 2), (2, 0), (0, 1)]
    B = np.empty(X_slices.shape[:4] + (3, 3), dtype=np.float64)
    for k, (mu, nu) in enumerate(pairs):
        ax_m, ax_n = mu + 1, nu + 1
        Um = X_slices[..., mu, :]
        Un = X_slices[..., nu, :]
        Q_pp = qmul(qmul(Um, np.roll(Un, -1, axis=ax_m)),
                    qmul(qconj(np.roll(Um, -1, axis=ax_n)), qconj(Un)))
        Um_bm = np.roll(Um, +1, axis=ax_m)
        Un_bm = np.roll(Un, +1, axis=ax_m)
        Q_np = qmul(qmul(Un, qconj(np.roll(Um_bm, -1, axis=ax_n))),
                    qmul(qconj(Un_bm), Um_bm))
        Un_bn = np.roll(Un, +1, axis=ax_n)
        Um_bn = np.roll(Um, +1, axis=ax_n)
        Q_nn = qmul(qmul(qconj(Um_bm), qconj(np.roll(Un_bm, +1, axis=ax_n))),
                    qmul(np.roll(Um_bm, +1, axis=ax_n), Un_bn))
        Q_pn = qmul(qmul(qconj(Un_bn), Um_bn),
                    qmul(np.roll(Un_bn, -1, axis=ax_m), qconj(Um)))
        B[..., k, :] = 0.25 * (Q_pp[..., 1:] + Q_np[..., 1:] + Q_nn[..., 1:] + Q_pn[..., 1:])
    return B


def su2_clover_4d_EB(U):
    B = su2_clover_3d(U[..., 1:4, :])
    E = np.empty(U.shape[:4] + (3, 3), dtype=np.float64)
    U0 = U[..., 0, :]
    for k in range(3):
        nu = k + 1
        Un = U[..., nu, :]
        Q_pp = qmul(qmul(U0, np.roll(Un, -1, axis=0)),
                    qmul(qconj(np.roll(U0, -1, axis=nu)), qconj(Un)))
        U0_bm = np.roll(U0, +1, axis=0)
        Un_bm = np.roll(Un, +1, axis=0)
        Q_np = qmul(qmul(Un, qconj(np.roll(U0_bm, -1, axis=nu))),
                    qmul(qconj(Un_bm), U0_bm))
        Un_bn = np.roll(Un, +1, axis=nu)
        U0_bn = np.roll(U0, +1, axis=nu)
        Q_nn = qmul(qmul(qconj(U0_bm), qconj(np.roll(Un_bm, +1, axis=nu))),
                    qmul(np.roll(U0_bm, +1, axis=nu), Un_bn))
        Q_pn = qmul(qmul(qconj(Un_bn), U0_bn),
                    qmul(np.roll(Un_bn, -1, axis=0), qconj(U0)))
        E[..., k, :] = 0.25 * (Q_pp[..., 1:] + Q_np[..., 1:] + Q_nn[..., 1:] + Q_pn[..., 1:])
    return E, B


def su2_slice_invariants(X_slices):
    B = su2_clover_3d(X_slices)
    B0, B1, B2 = B[..., 0, :], B[..., 1, :], B[..., 2, :]

    act = np.sum(B * B, axis=(-2, -1))
    c01 = np.cross(B0, B1)
    c12 = np.cross(B1, B2)
    c20 = np.cross(B2, B0)
    comm = np.sum(c01*c01 + c12*c12 + c20*c20, axis=-1)
    vframe = np.sum(B0 * c12, axis=-1)

    tcomm1 = np.zeros_like(act)
    tcomm2 = np.zeros_like(act)
    divB = np.zeros(X_slices.shape[:4] + (3,), dtype=np.float64)
    for d in range(3):
        ax = d + 1
        U1 = X_slices[..., d, :]
        B_shift1 = np.roll(B, -1, axis=ax)
        B_tr1 = np.stack([qad(U1, B_shift1[..., c, :]) for c in range(3)], axis=-2)
        divB += B_tr1[..., d, :] - B[..., d, :]
        for a in range(3):
            for b in range(3):
                cr = np.cross(B[..., a, :], B_tr1[..., b, :])
                tcomm1 += np.sum(cr * cr, axis=-1)
        U2 = qmul(U1, np.roll(U1, -1, axis=ax))
        B_shift2 = np.roll(B, -2, axis=ax)
        B_tr2 = np.stack([qad(U2, B_shift2[..., c, :]) for c in range(3)], axis=-2)
        for a in range(3):
            for b in range(3):
                cr = np.cross(B[..., a, :], B_tr2[..., b, :])
                tcomm2 += np.sum(cr * cr, axis=-1)

    tcomm1 /= 27.0
    tcomm2 /= 27.0
    bianchi = np.sum(divB * divB, axis=-1)

    eps = 1e-18
    rho_comm = 3.0 * comm / np.maximum(act * act, eps)
    rho_frame = (3.0 * math.sqrt(3.0)) * np.abs(vframe) / np.maximum(act ** 1.5, eps)
    return {
        "act": act,
        "vframe": vframe,
        "comm": comm,
        "tcomm1": tcomm1,
        "tcomm2": tcomm2,
        "bianchi": bianchi,
        "rho_comm": rho_comm,
        "rho_frame": rho_frame,
    }


def su2_clover_shear_fields(U):
    E, B = su2_clover_4d_EB(U)
    T_clover = np.empty(U.shape[:4] + (3,), dtype=np.float64)
    T_dgtg = np.empty(U.shape[:4] + (3,), dtype=np.float64)
    for k in range(3):
        l1, l2 = (k + 1) % 3, (k + 2) % 3
        T_clover[..., k] = 0.5 * (
            np.sum(E[..., l1, :] * B[..., l2, :], axis=-1)
            - np.sum(E[..., l2, :] * B[..., l1, :], axis=-1)
        )
        T_dgtg[..., k] = 0.5 * (
            np.sum(E[..., l1, :] * np.cross(B[..., k, :], B[..., l1, :]), axis=-1)
            + np.sum(E[..., l2, :] * np.cross(B[..., k, :], B[..., l2, :]), axis=-1)
        )
    return T_clover, T_dgtg



def su3_embed_su2(q, i, j):
    M = np.zeros(q.shape[:-1] + (3, 3), dtype=np.complex128)
    M[..., 0, 0] = 1.0
    M[..., 1, 1] = 1.0
    M[..., 2, 2] = 1.0
    a0, a1, a2, a3 = q[..., 0], q[..., 1], q[..., 2], q[..., 3]
    M[..., i, i] = a0 + 1j * a3
    M[..., i, j] = a2 + 1j * a1
    M[..., j, i] = -a2 + 1j * a1
    M[..., j, j] = a0 - 1j * a3
    return M


def su3_extract_su2_staple(W, i, j):
    w_ii, w_ij, w_ji, w_jj = W[..., i, i], W[..., i, j], W[..., j, i], W[..., j, j]
    return np.stack([
        (w_ii + w_jj).real,
        (w_ji + w_ij).imag,
        (w_ij - w_ji).real,
        (w_ii - w_jj).imag,
    ], axis=-1)


def su3_project(M):
    r0 = M[..., 0, :]
    r0 = r0 / np.linalg.norm(r0, axis=-1, keepdims=True)
    r1 = M[..., 1, :]
    r1 = r1 - np.sum(np.conj(r0) * r1, axis=-1, keepdims=True) * r0
    r1 = r1 / np.linalg.norm(r1, axis=-1, keepdims=True)
    r2 = np.conj(np.cross(r0, r1))
    return np.stack([r0, r1, r2], axis=-2)


def su3_staples_4d(U, mu):
    V = np.zeros(U.shape[:4] + (3, 3), dtype=np.complex128)
    U_mu = U[..., mu, :, :]
    for nu in range(4):
        if nu == mu:
            continue
        U_nu = U[..., nu, :, :]
        U_nu_m = np.roll(U_nu, -1, axis=mu)
        U_mu_n = np.roll(U_mu, -1, axis=nu)
        V += U_nu_m @ np.conj(np.swapaxes(U_mu_n, -1, -2)) @ np.conj(np.swapaxes(U_nu, -1, -2))
        U_nu_mn = np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu)
        U_mu_bn = np.roll(U_mu, +1, axis=nu)
        U_nu_bn = np.roll(U_nu, +1, axis=nu)
        V += (np.conj(np.swapaxes(U_nu_mn, -1, -2))
              @ np.conj(np.swapaxes(U_mu_bn, -1, -2))
              @ U_nu_bn)
    return V


def su3_sweep(U, beta, rng):
    T, L = U.shape[0], U.shape[1]
    coords = np.indices((T, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    beta_eff = beta / 3.0
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            S = su3_staples_4d(U, mu)[mask]
            Um = U[mask, mu, :, :]
            for (i, j) in ((0, 1), (0, 2), (1, 2)):
                W = Um @ S
                V_q = su3_extract_su2_staple(W, i, j)
                R_q = su2_heatbath_update(V_q, beta_eff, rng)
                Um = su3_embed_su2(R_q, i, j) @ Um
            U[mask, mu, :, :] = su3_project(Um)


def su3_ah_traceless(M):
    H = (M - np.conj(np.swapaxes(M, -1, -2))) / (2.0j)
    tr = np.trace(H, axis1=-2, axis2=-1) / 3.0
    H[..., 0, 0] -= tr
    H[..., 1, 1] -= tr
    H[..., 2, 2] -= tr
    return H


def su3_exp_ih(H):
    w, v = np.linalg.eigh(H)
    ew = np.exp(1j * w)
    return np.einsum("...ik,...k,...jk->...ij", v, ew, np.conj(v))


def su3_3d_wilson_flow_slices(X_slices, t_flow, n_steps=8):
    if t_flow <= 0.0:
        return X_slices.copy()
    dt = t_flow / n_steps
    X = X_slices.copy()

    def force_3d(Xcur):
        Z = np.zeros_like(Xcur)
        for i in range(3):
            ax_i = i + 1
            Xi = Xcur[..., i, :, :]
            S = np.zeros_like(Xi)
            for j in range(3):
                if j == i:
                    continue
                ax_j = j + 1
                Xj = Xcur[..., j, :, :]
                S += (np.roll(Xj, -1, axis=ax_i)
                      @ np.conj(np.swapaxes(np.roll(Xi, -1, axis=ax_j), -1, -2))
                      @ np.conj(np.swapaxes(Xj, -1, -2)))
                S += (np.conj(np.swapaxes(np.roll(np.roll(Xj, -1, axis=ax_i), +1, axis=ax_j), -1, -2))
                      @ np.conj(np.swapaxes(np.roll(Xi, +1, axis=ax_j), -1, -2))
                      @ np.roll(Xj, +1, axis=ax_j))
            Z[..., i, :, :] = -su3_ah_traceless(Xi @ S)
        return Z

    for _ in range(n_steps):
        Z0 = dt * force_3d(X)
        W1 = su3_exp_ih(0.25 * Z0) @ X
        Z1 = dt * force_3d(W1)
        W2 = su3_exp_ih((8.0/9.0)*Z1 - (17.0/36.0)*Z0) @ W1
        Z2 = dt * force_3d(W2)
        X = su3_project(su3_exp_ih(0.75*Z2 - (8.0/9.0)*Z1 + (17.0/36.0)*Z0) @ W2)
    return X


def su3_clover_3d(X_slices):
    pairs = [(1, 2), (2, 0), (0, 1)]
    B = np.empty(X_slices.shape[:4] + (3, 3, 3), dtype=np.complex128)
    for k, (mu, nu) in enumerate(pairs):
        ax_m, ax_n = mu + 1, nu + 1
        Um = X_slices[..., mu, :, :]
        Un = X_slices[..., nu, :, :]
        dag = lambda M: np.conj(np.swapaxes(M, -1, -2))
        Q_pp = Um @ np.roll(Un, -1, axis=ax_m) @ dag(np.roll(Um, -1, axis=ax_n)) @ dag(Un)
        Um_bm = np.roll(Um, +1, axis=ax_m)
        Un_bm = np.roll(Un, +1, axis=ax_m)
        Q_np = Un @ dag(np.roll(Um_bm, -1, axis=ax_n)) @ dag(Un_bm) @ Um_bm
        Un_bn = np.roll(Un, +1, axis=ax_n)
        Um_bn = np.roll(Um, +1, axis=ax_n)
        Q_nn = dag(Um_bm) @ dag(np.roll(Un_bm, +1, axis=ax_n)) @ np.roll(Um_bm, +1, axis=ax_n) @ Un_bn
        Q_pn = dag(Un_bn) @ Um_bn @ np.roll(Un_bn, -1, axis=ax_m) @ dag(Um)
        B[..., k, :, :] = 0.25 * (su3_ah_traceless(Q_pp) + su3_ah_traceless(Q_np)
                                  + su3_ah_traceless(Q_nn) + su3_ah_traceless(Q_pn))
    return B


def su3_clover_4d_EB(U):
    B = su3_clover_3d(U[..., 1:4, :, :])
    E = np.empty(U.shape[:4] + (3, 3, 3), dtype=np.complex128)
    U0 = U[..., 0, :, :]
    dag = lambda M: np.conj(np.swapaxes(M, -1, -2))
    for k in range(3):
        nu = k + 1
        Un = U[..., nu, :, :]
        Q_pp = U0 @ np.roll(Un, -1, axis=0) @ dag(np.roll(U0, -1, axis=nu)) @ dag(Un)
        U0_bm = np.roll(U0, +1, axis=0)
        Un_bm = np.roll(Un, +1, axis=0)
        Q_np = Un @ dag(np.roll(U0_bm, -1, axis=nu)) @ dag(Un_bm) @ U0_bm
        Un_bn = np.roll(Un, +1, axis=nu)
        U0_bn = np.roll(U0, +1, axis=nu)
        Q_nn = dag(U0_bm) @ dag(np.roll(Un_bm, +1, axis=nu)) @ np.roll(U0_bm, +1, axis=nu) @ Un_bn
        Q_pn = dag(Un_bn) @ U0_bn @ np.roll(Un_bn, -1, axis=0) @ dag(U0)
        E[..., k, :, :] = 0.25 * (su3_ah_traceless(Q_pp) + su3_ah_traceless(Q_np)
                                  + su3_ah_traceless(Q_nn) + su3_ah_traceless(Q_pn))
    return E, B


def su3_slice_invariants(X_slices):
    B = su3_clover_3d(X_slices)
    B0, B1, B2 = B[..., 0, :, :], B[..., 1, :, :], B[..., 2, :, :]
    tr2 = lambda A, C: np.real(np.einsum("...ij,...ji->...", A, C))
    comm_m = lambda A, C: 1j * (A @ C - C @ A)

    act = 0.5 * (tr2(B0, B0) + tr2(B1, B1) + tr2(B2, B2))
    c01, c12, c20 = comm_m(B0, B1), comm_m(B1, B2), comm_m(B2, B0)
    comm = 0.5 * (tr2(c01, c01) + tr2(c12, c12) + tr2(c20, c20))
    vframe = 0.5 * tr2(B0, c12)

    tcomm1 = np.zeros_like(act)
    divB = np.zeros(X_slices.shape[:4] + (3, 3), dtype=np.complex128)
    dag = lambda M: np.conj(np.swapaxes(M, -1, -2))
    for d in range(3):
        ax = d + 1
        U1 = X_slices[..., d, :, :]
        U1d = dag(U1)
        B_shift1 = np.roll(B, -1, axis=ax)
        B_tr1 = np.stack([U1 @ B_shift1[..., c, :, :] @ U1d for c in range(3)], axis=-3)
        divB += B_tr1[..., d, :, :] - B[..., d, :, :]
        for a in range(3):
            for b in range(3):
                cr = comm_m(B[..., a, :, :], B_tr1[..., b, :, :])
                tcomm1 += 0.5 * tr2(cr, cr)
    tcomm1 /= 27.0
    bianchi = 0.5 * tr2(divB, divB)
    return {
        "act": act,
        "vframe": vframe,
        "comm": comm,
        "tcomm1": tcomm1,
        "bianchi": bianchi,
    }


def su3_clover_shear_fields(U):
    E, B = su3_clover_4d_EB(U)
    tr2 = lambda A, C: np.real(np.einsum("...ij,...ji->...", A, C))
    comm_m = lambda A, C: 1j * (A @ C - C @ A)
    T_clover = np.empty(U.shape[:4] + (3,), dtype=np.float64)
    T_dgtg = np.empty(U.shape[:4] + (3,), dtype=np.float64)
    for k in range(3):
        l1, l2 = (k + 1) % 3, (k + 2) % 3
        T_clover[..., k] = 0.25 * (tr2(E[..., l1, :, :], B[..., l2, :, :])
                                   - tr2(E[..., l2, :, :], B[..., l1, :, :]))
        T_dgtg[..., k] = 0.25 * (tr2(E[..., l1, :, :], comm_m(B[..., k, :, :], B[..., l1, :, :]))
                                 + tr2(E[..., l2, :, :], comm_m(B[..., k, :, :], B[..., l2, :, :])))
    return T_clover, T_dgtg



def u1_sweep(theta, beta, rng):
    T, L = theta.shape[0], theta.shape[1]
    coords = np.indices((T, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            tm = theta[..., mu]
            c_sum = np.zeros_like(tm)
            s_sum = np.zeros_like(tm)
            for nu in range(4):
                if nu == mu:
                    continue
                tn = theta[..., nu]
                a1 = np.roll(tn, -1, axis=mu) - np.roll(tm, -1, axis=nu) - tn
                a2 = -np.roll(np.roll(tn, -1, axis=mu), +1, axis=nu) - np.roll(tm, +1, axis=nu) + np.roll(tn, +1, axis=nu)
                c_sum += np.cos(a1) + np.cos(a2)
                s_sum += np.sin(a1) + np.sin(a2)
            R = np.hypot(c_sum[mask], s_sum[mask])
            phi = np.arctan2(s_sum[mask], c_sum[mask])
            kappa = beta * R
            theta[mask, mu] = rng.vonmises(-phi, np.maximum(kappa, 1e-12))


def u1_3d_wilson_flow_slices(X_th, t_flow, n_steps=12):
    if t_flow <= 0.0:
        return X_th.copy()
    dt = t_flow / n_steps
    X = X_th.copy()

    def force(Xc):
        F = np.zeros_like(Xc)
        for i in range(3):
            ax_i = i + 1
            ti = Xc[..., i]
            s = np.zeros_like(ti)
            for j in range(3):
                if j == i:
                    continue
                ax_j = j + 1
                tj = Xc[..., j]
                p1 = ti + np.roll(tj, -1, axis=ax_i) - np.roll(ti, -1, axis=ax_j) - tj
                p2 = ti - np.roll(np.roll(tj, -1, axis=ax_i), +1, axis=ax_j) - np.roll(ti, +1, axis=ax_j) + np.roll(tj, +1, axis=ax_j)
                s += -np.sin(p1) - np.sin(p2)
            F[..., i] = s
        return F

    for _ in range(n_steps):
        Z0 = dt * force(X)
        W1 = X + 0.25 * Z0
        Z1 = dt * force(W1)
        W2 = W1 + (8.0/9.0)*Z1 - (17.0/36.0)*Z0
        Z2 = dt * force(W2)
        X = W2 + 0.75*Z2 - (8.0/9.0)*Z1 + (17.0/36.0)*Z0
    return X


def u1_clover_3d(X_th):
    pairs = [(1, 2), (2, 0), (0, 1)]
    B = np.empty(X_th.shape[:4] + (3,), dtype=np.float64)
    for k, (mu, nu) in enumerate(pairs):
        ax_m, ax_n = mu + 1, nu + 1
        tm, tn = X_th[..., mu], X_th[..., nu]
        q_pp = tm + np.roll(tn, -1, axis=ax_m) - np.roll(tm, -1, axis=ax_n) - tn
        tm_bm, tn_bm = np.roll(tm, +1, axis=ax_m), np.roll(tn, +1, axis=ax_m)
        q_np = tn - np.roll(tm_bm, -1, axis=ax_n) - tn_bm + tm_bm
        tn_bn, tm_bn = np.roll(tn, +1, axis=ax_n), np.roll(tm, +1, axis=ax_n)
        q_nn = -tm_bm - np.roll(tn_bm, +1, axis=ax_n) + np.roll(tm_bm, +1, axis=ax_n) + tn_bn
        q_pn = -tn_bn + tm_bn + np.roll(tn_bn, -1, axis=ax_m) - tm
        B[..., k] = 0.25 * (np.sin(q_pp) + np.sin(q_np) + np.sin(q_nn) + np.sin(q_pn))
    return B


def u1_slice_invariants(X_th):
    B = u1_clover_3d(X_th)
    act = np.sum(B * B, axis=-1)
    divB = sum(np.roll(B[..., d], -1, axis=d + 1) - B[..., d] for d in range(3))
    bianchi = divB * divB
    z = np.zeros_like(act)
    return {
        "act": act,
        "vframe": z,
        "comm": z,
        "tcomm1": z,
        "tcomm2": z,
        "bianchi": bianchi,
        "rho_comm": z,
        "rho_frame": z,
    }


def u1_clover_shear_fields(theta):
    B = u1_clover_3d(theta[..., 1:4])
    E = np.empty(theta.shape[:4] + (3,), dtype=np.float64)
    t0 = theta[..., 0]
    for k in range(3):
        nu = k + 1
        tn = theta[..., nu]
        q_pp = t0 + np.roll(tn, -1, axis=0) - np.roll(t0, -1, axis=nu) - tn
        t0_bm, tn_bm = np.roll(t0, +1, axis=0), np.roll(tn, +1, axis=0)
        q_np = tn - np.roll(t0_bm, -1, axis=nu) - tn_bm + t0_bm
        tn_bn, t0_bn = np.roll(tn, +1, axis=nu), np.roll(t0, +1, axis=nu)
        q_nn = -t0_bm - np.roll(tn_bm, +1, axis=nu) + np.roll(t0_bm, +1, axis=nu) + tn_bn
        q_pn = -tn_bn + t0_bn + np.roll(tn_bn, -1, axis=0) - t0
        E[..., k] = 0.25 * (np.sin(q_pp) + np.sin(q_np) + np.sin(q_nn) + np.sin(q_pn))
    T_clover = np.empty(theta.shape[:4] + (3,), dtype=np.float64)
    for k in range(3):
        l1, l2 = (k + 1) % 3, (k + 2) % 3
        T_clover[..., k] = 0.5 * (E[..., l1] * B[..., l2] - E[..., l2] * B[..., l1])
    return T_clover, np.zeros_like(T_clover)



def run_self_tests(lines):
    log(lines, "=" * 80)
    log(lines, "PART A. MACHINE-PRECISION ALGEBRAIC & STRUCTURAL SELF-TESTS")
    log(lines, "=" * 80)
    rng = np.random.default_rng(20261220)

    d = 12
    M = rng.uniform(0.2, 1.5, size=(d, d))
    M = 0.5 * (M + M.T)
    M = M @ M
    row = M.sum(axis=1)
    pi = row / row.sum()
    P_mat = M / row[:, None]
    sqpi = np.sqrt(pi)
    T_op = (sqpi[:, None] * P_mat) / sqpi[None, :]
    evals, evecs = np.linalg.eigh(T_op)
    assert np.all(evals >= -1e-13) and abs(evals[-1] - 1.0) < 1e-13
    h, t_s = 2, 4
    P_2h = np.linalg.matrix_power(P_mat, 2 * h)
    P_ts_h = np.linalg.matrix_power(P_mat, t_s - h)
    P_ts = np.linalg.matrix_power(P_mat, t_s)
    mu_2h = pi[:, None] * P_2h
    assert abs(mu_2h.sum() - 1.0) < 1e-14 and np.max(np.abs(mu_2h - mu_2h.T)) < 1e-14

    psi = rng.standard_normal(d)
    psi -= np.sum(pi * psi)
    g = P_ts_h @ psi
    B_tsh = float(np.sum(pi * (g ** 2)))
    B_ts = float(np.sum(pi * ((P_ts @ psi) ** 2)))
    exact_drop = B_tsh - B_ts

    I_minus_P2h = np.eye(d) - P_2h
    E2h = lambda f1, f2: float(np.sum(pi * f1 * (I_minus_P2h @ f2)))
    Delta_h = lambda f: f[None, :] - f[:, None]
    inner_2h = lambda W1, W2: float(np.sum(mu_2h * W1 * W2))

    f1, f2 = rng.standard_normal(d), rng.standard_normal(d)
    iso_err = abs(inner_2h(Delta_h(f1), Delta_h(f2)) - 2.0 * E2h(f1, f2))

    pairs_idx = [(x, y) for x in range(d) for y in range(x + 1, d)]
    n_odd = len(pairs_idx)
    w_odd = np.array([math.sqrt(2.0 * mu_2h[x, y]) for (x, y) in pairs_idx])
    g_add_vec = np.array([g[y] - g[x] for (x, y) in pairs_idx]) * w_odd
    A_cols = []
    for k in range(d - 1):
        ek = np.zeros(d); ek[k] = 1.0
        v = np.array([ek[y] - ek[x] for (x, y) in pairs_idx]) * w_odd
        A_cols.append(v)
    A_mat = np.column_stack(A_cols)
    Q_add, _ = np.linalg.qr(A_mat, mode="reduced")
    Q_full, _ = np.linalg.qr(np.hstack([Q_add, rng.standard_normal((n_odd, n_odd - (d - 1)))]))
    Q_ent = Q_full[:, d - 1:]
    ent_orth_err = np.max(np.abs(Q_add.T @ Q_ent))
    ent_blind_err = np.max(np.abs(0.5 * (Q_ent.T @ g_add_vec)))
    score_global = 0.5 * float(np.sum(g_add_vec ** 2))
    score_add = 0.5 * float(np.sum((Q_add.T @ g_add_vec) ** 2))
    sat_err = max(abs(score_global - exact_drop), abs(score_add - exact_drop))

    P_h = np.linalg.matrix_power(P_mat, h)
    K_tr = 4
    G_mid = np.zeros((K_tr, K_tr))
    G_par = np.zeros((K_tr, K_tr))
    r_mid = np.zeros(K_tr)
    r_par = np.zeros(K_tr)
    W_mids, W_pars = [], []
    for a in range(K_tr):
        phi_z = rng.standard_normal(d)
        u_xy = rng.standard_normal(d)
        Wm = phi_z[None, :, None] * (u_xy[None, None, :] - u_xy[:, None, None])
        num = np.einsum("xz,zy,xzy->xy", P_h, P_h, Wm)
        Wp = num / P_2h
        W_mids.append(Wm)
        W_pars.append(Wp)
    mu_3 = pi[:, None, None] * P_h[:, :, None] * P_h[None, :, :]
    for a in range(K_tr):
        r_mid[a] = float(np.sum(mu_3 * W_mids[a] * g[None, None, :]))
        r_par[a] = float(np.sum(mu_2h * W_pars[a] * g[None, :]))
        for b in range(K_tr):
            G_mid[a, b] = float(np.sum(mu_3 * W_mids[a] * W_mids[b]))
            G_par[a, b] = float(np.sum(mu_2h * W_pars[a] * W_pars[b]))
    resp_inv_err = np.max(np.abs(r_mid - r_par))
    psd_min_eig = float(np.min(np.linalg.eigvalsh(G_mid - G_par)))
    sc_mid = 2.0 * float(r_mid @ np.linalg.pinv(G_mid) @ r_mid)
    sc_par = 2.0 * float(r_par @ np.linalg.pinv(G_par) @ r_par)

    log(lines, f"[Pillar I]  Dirichlet isometry err              : {iso_err:.3e}")
    log(lines, f"[Pillar I]  Global/Additive drop saturation err : {sat_err:.3e}  (drop={exact_drop:.6f})")
    log(lines, f"[Pillar I]  Entangled-odd blindness max |<W,A>| : {ent_blind_err:.3e}  (orth={ent_orth_err:.2e}, dim={Q_ent.shape[1]})")
    log(lines, f"[Pillar I]  Boundary vs Mid-slice dominance     : resp_err={resp_inv_err:.2e}, min_eig(G_mid-G_par)={psd_min_eig:.4e}, score {sc_mid:.6f} -> {sc_par:.6f} (<= {exact_drop:.6f})")
    assert iso_err < 1e-13 and sat_err < 1e-13 and ent_blind_err < 1e-13 and resp_inv_err < 1e-13
    assert psd_min_eig >= -1e-13 and sc_par >= sc_mid - 1e-13 and sc_par <= exact_drop + 1e-13

    T0, L0 = 4, 4
    U2 = rng.standard_normal((T0, L0, L0, L0, 4, 4))
    U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)
    g2 = rng.standard_normal((T0, L0, L0, L0, 4))
    g2 /= np.linalg.norm(g2, axis=-1, keepdims=True)
    U2_g = np.empty_like(U2)
    for mu in range(4):
        U2_g[..., mu, :] = qmul(qmul(g2, U2[..., mu, :]), qconj(np.roll(g2, -1, axis=mu)))
    inv_a = su2_slice_invariants(U2[..., 1:4, :])
    inv_b = su2_slice_invariants(U2_g[..., 1:4, :])
    g_inv_err = max(np.max(np.abs(inv_a[k] - inv_b[k])) for k in inv_a)
    Tc_a, Td_a = su2_clover_shear_fields(U2)
    Tc_b, Td_b = su2_clover_shear_fields(U2_g)
    g_sh_err = max(np.max(np.abs(Tc_a - Tc_b)), np.max(np.abs(Td_a - Td_b)))

    U2_tr = np.empty_like(U2)
    for t in range(T0):
        tr = (-t) % T0
        U2_tr[t, ..., 1:4, :] = U2[tr, ..., 1:4, :]
        U2_tr[t, ..., 0, :] = qconj(U2[(tr - 1) % T0, ..., 0, :])
    Tc_r, Td_r = su2_clover_shear_fields(U2_tr)
    inv_r = su2_slice_invariants(U2_tr[..., 1:4, :])
    tr_odd_cl = float(np.max(np.abs(Tc_r[0] + Tc_a[0])))
    tr_odd_dg = float(np.max(np.abs(Td_r[0] + Td_a[0])))
    tr_ev_vf = float(np.max(np.abs(inv_r["vframe"][0] - inv_a["vframe"][0])))

    U2_p1 = np.empty_like(U2)
    for x1 in range(L0):
        rx1 = (-x1) % L0
        U2_p1[:, x1, :, :, 0, :] = U2[:, rx1, :, :, 0, :]
        U2_p1[:, x1, :, :, 2, :] = U2[:, rx1, :, :, 2, :]
        U2_p1[:, x1, :, :, 3, :] = U2[:, rx1, :, :, 3, :]
        U2_p1[:, x1, :, :, 1, :] = qconj(U2[:, (rx1 - 1) % L0, :, :, 1, :])
    inv_p1 = su2_slice_invariants(U2_p1[..., 1:4, :])
    p1_ev_vf = float(np.max(np.abs(inv_p1["vframe"][:, 0] - inv_a["vframe"][:, 0])))

    n_ax = rng.standard_normal(3); n_ax /= np.linalg.norm(n_ax)
    ang = rng.uniform(-math.pi, math.pi, size=(T0, L0, L0, L0, 4))
    U2_ab = np.concatenate([np.cos(ang)[..., None], np.sin(ang)[..., None] * n_ax], axis=-1)
    inv_ab = su2_slice_invariants(U2_ab[..., 1:4, :])
    Tc_ab, Td_ab = su2_clover_shear_fields(U2_ab)
    u1_null_err = max(
        float(np.max(np.abs(inv_ab["vframe"]))),
        float(np.max(np.abs(inv_ab["comm"]))),
        float(np.max(np.abs(inv_ab["tcomm1"]))),
        float(np.max(np.abs(inv_ab["tcomm2"]))),
        float(np.max(np.abs(Td_ab))),
    )
    u1_cl_nonzero = float(np.max(np.abs(Tc_ab)))

    M_rand = rng.standard_normal((T0, L0, L0, L0, 4, 3, 3)) + 1j * rng.standard_normal((T0, L0, L0, L0, 4, 3, 3))
    U3 = su3_project(M_rand)
    G_rand = su3_project(rng.standard_normal((T0, L0, L0, L0, 3, 3)) + 1j * rng.standard_normal((T0, L0, L0, L0, 3, 3)))
    U3_g = np.empty_like(U3)
    dag = lambda X: np.conj(np.swapaxes(X, -1, -2))
    for mu in range(4):
        U3_g[..., mu, :, :] = G_rand @ U3[..., mu, :, :] @ dag(np.roll(G_rand, -1, axis=mu))
    inv3_a = su3_slice_invariants(U3[..., 1:4, :, :])
    inv3_b = su3_slice_invariants(U3_g[..., 1:4, :, :])
    su3_ginv_err = max(float(np.max(np.abs(inv3_a[k] - inv3_b[k]))) for k in inv3_a)
    Tc3_a, Td3_a = su3_clover_shear_fields(U3)
    Tc3_b, Td3_b = su3_clover_shear_fields(U3_g)
    su3_sh_err = max(float(np.max(np.abs(Tc3_a - Tc3_b))), float(np.max(np.abs(Td3_a - Td3_b))))
    a1 = rng.uniform(-math.pi, math.pi, size=(T0, L0, L0, L0, 4))
    a2 = rng.uniform(-math.pi, math.pi, size=(T0, L0, L0, L0, 4))
    U3_tor = np.zeros_like(U3)
    U3_tor[..., 0, 0] = np.exp(1j * a1)
    U3_tor[..., 1, 1] = np.exp(1j * a2)
    U3_tor[..., 2, 2] = np.exp(-1j * (a1 + a2))
    inv3_tor = su3_slice_invariants(U3_tor[..., 1:4, :, :])
    _, Td3_tor = su3_clover_shear_fields(U3_tor)
    su3_torus_null = max(
        float(np.max(np.abs(inv3_tor["vframe"]))),
        float(np.max(np.abs(inv3_tor["comm"]))),
        float(np.max(np.abs(inv3_tor["tcomm1"]))),
        float(np.max(np.abs(Td3_tor))),
    )

    q1 = rng.standard_normal((5000, 4)); q1 /= np.linalg.norm(q1, axis=-1, keepdims=True)
    q2 = rng.standard_normal((5000, 4)); q2 /= np.linalg.norm(q2, axis=-1, keepdims=True)
    q3 = qconj(qmul(q1, q2))
    v1, v2, v3 = q1[:, 1:], q2[:, 1:], q3[:, 1:]
    c1, c2 = q1[:, 0:1], q2[:, 0:1]
    lhs = np.sum((v1 + v2 + v3) ** 2, axis=-1)
    abel_part = np.sum(((1.0 - c2) * v1 + (1.0 - c1) * v2) ** 2, axis=-1)
    nonab_part = np.sum(np.cross(v1, v2) ** 2, axis=-1)
    pyth_err = float(np.max(np.abs(lhs - (abel_part + nonab_part))))

    had_viol_1 = float(np.max(inv_a["vframe"]**2 - (inv_a["comm"] / 3.0) ** 1.5))
    had_viol_2 = float(np.max((inv_a["comm"] / 3.0) ** 1.5 - (inv_a["act"] / 3.0) ** 3))

    log(lines, f"[Pillar II] SU(2) gauge invariance err (all)    : slice={g_inv_err:.3e}, shear={g_sh_err:.3e}")
    log(lines, f"[Pillar II] SU(2) time/space parity errs        : T_cl_odd={tr_odd_cl:.2e}, T_dgtg_odd={tr_odd_dg:.2e}, V_frame_tEven={tr_ev_vf:.2e}, V_frame_R1Even={p1_ev_vf:.2e}")
    log(lines, f"[Pillar II] SU(2) U(1)-subgroup nullity         : dGTG_max={u1_null_err:.3e}  (vs T_clover={u1_cl_nonzero:.4f} > 0)")
    log(lines, f"[Pillar II] SU(3) gauge inv & U(1)^2 torus null : ginv={su3_ginv_err:.2e}, shear={su3_sh_err:.2e}, torus_null={su3_torus_null:.2e}")
    log(lines, f"[Pillar II] 3D Color-Gram Hadamard max viol     : V^2-(s2/3)^1.5={had_viol_1:.2e}, (s2/3)^1.5-(tr/3)^3={had_viol_2:.2e}")
    log(lines, f"[Pillar III] Exact SU(2) Pythagorean Bianchi err: {pyth_err:.3e} (5000 random triples)")
    assert g_inv_err < 1e-13 and g_sh_err < 1e-13 and tr_odd_cl < 1e-14 and tr_odd_dg < 1e-14
    assert tr_ev_vf < 1e-14 and p1_ev_vf < 1e-14 and u1_null_err < 1e-14
    assert su3_ginv_err < 1e-13 and su3_sh_err < 1e-13 and su3_torus_null < 1e-13
    assert pyth_err < 1e-14 and had_viol_1 < 1e-14 and had_viol_2 < 1e-14
    log(lines, "ALL PART A MACHINE-PRECISION SELF-TESTS PASSED!\n")



def eval_additive_odd_slab_cv(W_hat, A_hat, ts, h, idx_list, n_blocks=8, ridge=1e-10):
    N_conf, _, T, n_mom = W_hat.shape
    K = len(idx_list)
    F_sel = W_hat[:, idx_list, :, :]
    W_odd = np.roll(F_sel, -h, axis=2) - np.roll(F_sel, +h, axis=2)
    B_ts_cfg = np.real(np.mean(np.conj(A_hat) * np.roll(A_hat, -2 * ts, axis=1), axis=1))
    B_tsh_cfg = np.real(np.mean(np.conj(A_hat) * np.roll(A_hat, -2 * (ts - h), axis=1), axis=1))
    G_cfg = np.einsum("natm,nbtm->nmab", np.conj(W_odd), W_odd) / T
    A_fut = np.roll(A_hat, -ts, axis=1)
    r_cfg = np.einsum("natm,ntm->nma", np.conj(W_odd), A_fut) / T

    block_size = N_conf // n_blocks
    used = block_size * n_blocks
    fold_scores = np.empty(n_blocks)
    fold_Bts = np.empty(n_blocks)
    fold_Btsh = np.empty(n_blocks)

    for b in range(n_blocks):
        te = slice(b * block_size, (b + 1) * block_size)
        tr_mask = np.ones(used, dtype=bool)
        tr_mask[te] = False
        G_tr = np.mean(G_cfg[:used][tr_mask], axis=0)
        r_tr = np.mean(r_cfg[:used][tr_mask], axis=0)
        G_te = np.mean(G_cfg[:used][te], axis=0)
        r_te = np.mean(r_cfg[:used][te], axis=0)

        sc = 0.0
        for m in range(n_mom):
            Gm = 0.5 * (G_tr[m] + np.conj(G_tr[m].T))
            trG = float(np.real(np.trace(Gm)))
            if trG <= 1e-24:
                continue
            evals, evecs = np.linalg.eigh(Gm)
            tol = max(ridge * trG, 1e-18)
            inv_ev = np.where(evals > tol, 1.0 / np.maximum(evals, tol), 0.0)
            Ginv = (evecs * inv_ev[None, :]) @ np.conj(evecs.T)
            c = Ginv @ r_tr[m]
            val = 4.0 * np.real(np.vdot(c, r_te[m])) - 2.0 * np.real(np.vdot(c, G_te[m] @ c))
            sc += float(val)
        fold_scores[b] = sc
        fold_Bts[b] = float(np.sum(np.mean(B_ts_cfg[:used][te], axis=0)))
        fold_Btsh[b] = float(np.sum(np.mean(B_tsh_cfg[:used][te], axis=0)))

    mean_sc = float(np.mean(fold_scores))
    mean_Bts = float(np.mean(fold_Bts))
    mean_Btsh = float(np.mean(fold_Btsh))
    mean_drop = mean_Btsh - mean_Bts

    jk_sc = np.array([np.mean(np.delete(fold_scores, b)) for b in range(n_blocks)])
    jk_Bts = np.array([np.mean(np.delete(fold_Bts, b)) for b in range(n_blocks)])
    jk_drop = np.array([np.mean(np.delete(fold_Btsh - fold_Bts, b)) for b in range(n_blocks)])

    jk_se = lambda arr: float(math.sqrt((n_blocks - 1) / n_blocks * np.sum((arr - np.mean(arr)) ** 2)))
    sc_se = jk_se(jk_sc)
    drop_se = jk_se(jk_drop)

    eta = mean_sc / mean_Bts if abs(mean_Bts) > 1e-20 else float("nan")
    jk_eta = jk_sc / np.where(np.abs(jk_Bts) > 1e-20, jk_Bts, np.nan)
    eta_se = jk_se(jk_eta) if np.all(np.isfinite(jk_eta)) else float("nan")

    cap = mean_sc / mean_drop if abs(mean_drop) > 1e-20 else float("nan")
    jk_cap = jk_sc / np.where(np.abs(jk_drop) > 1e-20, jk_drop, np.nan)
    cap_se = jk_se(jk_cap) if np.all(np.isfinite(jk_cap)) else float("nan")

    return {
        "score": mean_sc, "score_se": sc_se,
        "B_ts": mean_Bts, "B_tsh": mean_Btsh,
        "drop": mean_drop, "drop_se": drop_se,
        "eta": eta, "eta_se": eta_se,
        "cap": cap, "cap_se": cap_se,
        "fold_scores": fold_scores, "fold_Bts": fold_Bts, "fold_Btsh": fold_Btsh,
    }


def run_ensemble(cfg):
    theory = cfg["theory"]
    beta = cfg["beta"]
    T, L = cfg["T"], cfg["L"]
    n_therm = cfg["n_therm"]
    n_meas = cfg["n_meas"]
    n_sep = cfg["n_sep"]
    seed = cfg["seed"]
    flow_scales = cfg["flow_scales"]
    rng = np.random.default_rng(seed)

    t0_wall = time.time()
    if theory == "SU2":
        U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        for _ in range(n_therm):
            su2_sweep(U, beta, rng, overrelax=False)
            su2_sweep(U, beta, rng, overrelax=True)
    elif theory == "SU3":
        U = np.zeros((T, L, L, L, 4, 3, 3), dtype=np.complex128)
        U[..., 0, 0] = 1.0; U[..., 1, 1] = 1.0; U[..., 2, 2] = 1.0
        for _ in range(n_therm):
            su3_sweep(U, beta, rng)
    elif theory == "U1":
        U = np.zeros((T, L, L, L, 4), dtype=np.float64)
        for _ in range(n_therm):
            u1_sweep(U, beta, rng)
    else:
        raise ValueError(theory)

    op_names_per_scale = ["act", "vframe", "comm", "tcomm1", "bianchi"]
    n_scales = len(flow_scales)
    K_all = n_scales * len(op_names_per_scale)

    W_0pp = np.empty((n_meas, K_all, T, 1), dtype=np.complex128)
    W_pmin = np.empty((n_meas, K_all, T, 3), dtype=np.complex128)
    A_0pp = np.empty((n_meas, T, 1), dtype=np.complex128)
    A_pmin = np.empty((n_meas, T, 3), dtype=np.complex128)
    n_mom_all = L ** 3
    W_diff = np.empty((n_meas, K_all, T, n_mom_all), dtype=np.complex128)
    A_diff = np.empty((n_meas, T, n_mom_all), dtype=np.complex128)

    kx = 2.0 * math.pi * np.fft.fftfreq(L)
    diff_mult = (np.exp(1j * kx) - 1.0)[:, None, None]
    vol3 = float(L ** 3)

    plaq_vals = np.empty(n_meas)
    rho_frame_means = np.empty((n_meas, n_scales))
    rho_comm_means = np.empty((n_meas, n_scales))
    bianchi_norm_means = np.empty((n_meas, n_scales))
    vframe_0pp_t = np.empty((n_meas, T))
    act_0pp_t = np.empty((n_meas, T))
    T_cl_0 = np.empty((n_meas, T, 3))
    T_dg_0 = np.empty((n_meas, T, 3))

    for m in range(n_meas):
        for _ in range(n_sep):
            if theory == "SU2":
                su2_sweep(U, beta, rng, overrelax=False)
                su2_sweep(U, beta, rng, overrelax=True)
            elif theory == "SU3":
                su3_sweep(U, beta, rng)
            else:
                u1_sweep(U, beta, rng)

        if theory == "SU2":
            X0 = U[..., 1:4, :]
            p_acc = 0.0
            for (i, j) in ((0, 1), (0, 2), (1, 2)):
                Xi, Xj = X0[..., i, :], X0[..., j, :]
                P = qmul(qmul(Xi, np.roll(Xj, -1, axis=i+1)),
                         qmul(qconj(np.roll(Xi, -1, axis=j+1)), qconj(Xj)))
                p_acc += float(np.mean(P[..., 0]))
            plaq_vals[m] = p_acc / 3.0
            T_cl, T_dg = su2_clover_shear_fields(U)
        elif theory == "SU3":
            X0 = U[..., 1:4, :, :]
            dag = lambda M: np.conj(np.swapaxes(M, -1, -2))
            p_acc = 0.0
            for (i, j) in ((0, 1), (0, 2), (1, 2)):
                Xi, Xj = X0[..., i, :, :], X0[..., j, :, :]
                P = Xi @ np.roll(Xj, -1, axis=i+1) @ dag(np.roll(Xi, -1, axis=j+1)) @ dag(Xj)
                p_acc += float(np.mean(np.real(np.trace(P, axis1=-2, axis2=-1))) / 3.0)
            plaq_vals[m] = p_acc / 3.0
            T_cl, T_dg = su3_clover_shear_fields(U)
        else:
            X0 = U[..., 1:4]
            p_acc = 0.0
            for (i, j) in ((0, 1), (0, 2), (1, 2)):
                Xi, Xj = X0[..., i], X0[..., j]
                P = Xi + np.roll(Xj, -1, axis=i+1) - np.roll(Xi, -1, axis=j+1) - Xj
                p_acc += float(np.mean(np.cos(P)))
            plaq_vals[m] = p_acc / 3.0
            T_cl, T_dg = u1_clover_shear_fields(U)

        T_cl_0[m] = np.mean(T_cl, axis=(1, 2, 3))
        T_dg_0[m] = np.mean(T_dg, axis=(1, 2, 3))

        for si, tf in enumerate(flow_scales):
            if theory == "SU2":
                Xf = su2_3d_wilson_flow_slices(X0, tf, n_steps=10 if tf > 0 else 0)
                invs = su2_slice_invariants(Xf)
            elif theory == "SU3":
                Xf = su3_3d_wilson_flow_slices(X0, tf, n_steps=8 if tf > 0 else 0)
                invs = su3_slice_invariants(Xf)
                eps = 1e-18
                invs["rho_comm"] = 3.0 * invs["comm"] / np.maximum(invs["act"] ** 2, eps)
                invs["rho_frame"] = np.abs(invs["vframe"]) / np.maximum(invs["act"] ** 1.5, eps)
            else:
                Xf = u1_3d_wilson_flow_slices(X0, tf, n_steps=10 if tf > 0 else 0)
                invs = u1_slice_invariants(Xf)

            rho_frame_means[m, si] = float(np.mean(invs["rho_frame"]))
            rho_comm_means[m, si] = float(np.mean(invs["rho_comm"]))
            bianchi_norm_means[m, si] = float(np.mean(invs["bianchi"]) / max(float(np.mean(invs["act"])), 1e-18))

            for oi, oname in enumerate(op_names_per_scale):
                k_idx = si * len(op_names_per_scale) + oi
                fld = invs[oname]
                fhat = np.fft.fftn(fld, axes=(1, 2, 3)) / math.sqrt(vol3)
                W_0pp[m, k_idx, :, 0] = fhat[:, 0, 0, 0]
                W_pmin[m, k_idx, :, 0] = fhat[:, 1, 0, 0]
                W_pmin[m, k_idx, :, 1] = fhat[:, 0, 1, 0]
                W_pmin[m, k_idx, :, 2] = fhat[:, 0, 0, 1]
                W_diff[m, k_idx, :, :] = fhat.reshape(T, n_mom_all)

            if si == 1:
                fld_A = invs["act"]
                ahat = np.fft.fftn(fld_A, axes=(1, 2, 3)) / math.sqrt(vol3)
                A_0pp[m, :, 0] = ahat[:, 0, 0, 0]
                A_pmin[m, :, 0] = ahat[:, 1, 0, 0]
                A_pmin[m, :, 1] = ahat[:, 0, 1, 0]
                A_pmin[m, :, 2] = ahat[:, 0, 0, 1]
                A_diff[m, :, :] = (ahat * diff_mult[None, :, :, :]).reshape(T, n_mom_all)
                act_0pp_t[m] = np.mean(invs["act"], axis=(1, 2, 3))
                vframe_0pp_t[m] = np.mean(invs["vframe"], axis=(1, 2, 3))

    W_0pp -= np.mean(W_0pp, axis=(0, 2), keepdims=True)
    A_0pp -= np.mean(A_0pp, axis=(0, 1), keepdims=True)

    idx_act = [si * 5 + 0 for si in range(n_scales)]
    idx_vframe = [si * 5 + 1 for si in range(n_scales)]
    idx_comm = [si * 5 + 2 for si in range(n_scales)]
    idx_tcomm = [si * 5 + 3 for si in range(n_scales)]
    idx_bianchi = [si * 5 + 4 for si in range(n_scales)]
    idx_dgtg = idx_vframe + idx_comm + idx_tcomm
    idx_all = idx_act + idx_dgtg + idx_bianchi

    ts_h_pairs = cfg["ts_h_pairs"]
    results = {}
    channels = [("0++", W_0pp, A_0pp), ("p_min", W_pmin, A_pmin), ("DIFF", W_diff, A_diff)]
    for ch_name, Wc, Ac in channels:
        for (ts, h) in ts_h_pairs:
            res_act = eval_additive_odd_slab_cv(Wc, Ac, ts, h, idx_act)
            res_vf = eval_additive_odd_slab_cv(Wc, Ac, ts, h, idx_vframe)
            res_dgtg = eval_additive_odd_slab_cv(Wc, Ac, ts, h, idx_dgtg)
            res_all = eval_additive_odd_slab_cv(Wc, Ac, ts, h, idx_all)
            nb = len(res_all["fold_scores"])
            jk_gain_sc = np.array([
                np.mean(np.delete(res_all["fold_scores"] - res_act["fold_scores"], b))
                for b in range(nb)
            ])
            jk_Bts = np.array([np.mean(np.delete(res_all["fold_Bts"], b)) for b in range(nb)])
            jk_drop = np.array([np.mean(np.delete(res_all["fold_Btsh"] - res_all["fold_Bts"], b)) for b in range(nb)])
            jk_se = lambda arr: float(math.sqrt((nb - 1) / nb * np.sum((arr - np.mean(arr)) ** 2)))
            gain_eta = (res_all["score"] - res_act["score"]) / res_all["B_ts"] if abs(res_all["B_ts"]) > 1e-20 else float("nan")
            gain_eta_se = jk_se(jk_gain_sc / np.where(np.abs(jk_Bts) > 1e-20, jk_Bts, np.nan))
            gain_cap = (res_all["score"] - res_act["score"]) / res_all["drop"] if abs(res_all["drop"]) > 1e-20 else float("nan")
            gain_cap_se = jk_se(jk_gain_sc / np.where(np.abs(jk_drop) > 1e-20, jk_drop, np.nan))
            results[(ch_name, ts, h)] = {
                "act": res_act, "vframe": res_vf, "dgtg": res_dgtg, "all": res_all,
                "gain_eta": gain_eta, "gain_eta_se": gain_eta_se,
                "gain_cap": gain_cap, "gain_cap_se": gain_cap_se,
            }

    vf_c = vframe_0pp_t - np.mean(vframe_0pp_t)
    ac_c = act_0pp_t - np.mean(act_0pp_t)
    corr_vf_act_0 = float(np.mean(vf_c * ac_c) / max(math.sqrt(float(np.mean(vf_c**2) * np.mean(ac_c**2))), 1e-24))
    corr_vf_act_1 = float(np.mean(vf_c * np.roll(ac_c, -1, axis=1)) / max(math.sqrt(float(np.mean(vf_c**2) * np.mean(ac_c**2))), 1e-24))

    mean_Tcl = float(np.mean(T_cl_0))
    se_Tcl = float(np.std(np.mean(T_cl_0, axis=(1, 2))) / math.sqrt(n_meas))
    mean_Tdg = float(np.mean(T_dg_0))
    se_Tdg = float(np.std(np.mean(T_dg_0, axis=(1, 2))) / math.sqrt(n_meas))
    corr_sh_0 = float(np.mean(T_dg_0 * T_cl_0) / max(math.sqrt(float(np.mean(T_dg_0**2) * np.mean(T_cl_0**2))), 1e-24))
    shear_corr = {}
    for dt in range(min(5, T // 2)):
        c_cl = np.mean(T_cl_0 * np.roll(T_cl_0, -dt, axis=1), axis=(1, 2))
        c_dg = np.mean(T_dg_0 * np.roll(T_dg_0, -dt, axis=1), axis=(1, 2))
        c_cr = np.mean(T_dg_0 * np.roll(T_cl_0, -dt, axis=1), axis=(1, 2))
        shear_corr[dt] = (
            float(np.mean(c_cl)), float(np.std(c_cl) / math.sqrt(n_meas)),
            float(np.mean(c_dg)), float(np.std(c_dg) / math.sqrt(n_meas)),
            float(np.mean(c_cr)), float(np.std(c_cr) / math.sqrt(n_meas)),
        )

    return {
        "cfg": cfg,
        "wall": time.time() - t0_wall,
        "plaq": float(np.mean(plaq_vals)),
        "rho_frame": np.mean(rho_frame_means, axis=0),
        "rho_comm": np.mean(rho_comm_means, axis=0),
        "bianchi_norm": np.mean(bianchi_norm_means, axis=0),
        "results": results,
        "corr_vf_act_0": corr_vf_act_0,
        "corr_vf_act_1": corr_vf_act_1,
        "mean_Tcl": (mean_Tcl, se_Tcl),
        "mean_Tdg": (mean_Tdg, se_Tdg),
        "corr_sh_0": corr_sh_0,
        "shear_corr": shear_corr,
    }



def run_ir_cft_controls(lines):
    log(lines, "=" * 80)
    log(lines, "PART C. EXACT GAPLESS IR-CFT & MASSIVE-GAP ASYMPTOTIC DICHOTOMY (GATE 3)")
    log(lines, "=" * 80)

    def C_maxwell(t, s):
        r2 = t * t + s * s
        return (3.0 * r2 * r2 - 16.0 * t * t * s * s) / (r2 ** 6)

    def D_maxwell(t):
        return 2.0 * C_maxwell(t, 0.0) - 2.0 * C_maxwell(t, 1.0)

    m_gap = 0.50
    log(lines, f"Exact odd-slab drop ceiling eta_max(t_s, h=1) = (B(t_s-1) - B(t_s)) / B(t_s):")
    log(lines, f"{'t_s':>5s} | {'Free Maxwell D(2t_s)':>20s} | {'IR-CFT (t^-8)':>14s} | {'Massive m=0.50':>15s} | {'t_s * eta_Maxw':>14s}")
    log(lines, "-" * 80)
    for ts in (2, 3, 4, 6, 10, 20, 50, 100):
        t = 2.0 * ts
        eta_maxw = (D_maxwell(t - 2.0) - D_maxwell(t)) / D_maxwell(t)
        eta_cft8 = ((t / (t - 2.0)) ** 8) - 1.0
        eta_mass = math.exp(2.0 * m_gap) - 1.0
        log(lines, f"{ts:5d} | {eta_maxw:20.6f} | {eta_cft8:14.6f} | {eta_mass:15.6f} | {ts * eta_maxw:14.4f}")
    log(lines, "Verdict (Gate 3): Free Maxwell & all 4D IR-CFTs obey eta_max(t_s, h) = O(h/t_s) -> 0")
    log(lines, "  (specifically t_s * eta_max(t_s, 1) -> 10.0 for D_n ~ t^-10, 8.0 for t^-8),")
    log(lines, "  whereas a gapped theory plateaus strictly above 0 at exp(2 m h) - 1 > 0.")
    log(lines, "  Conversely, at t_s = 1..2, even free Maxwell has large eta_max, proving that")
    log(lines, "  ONLY late-time survival (or non-Gaussian 3-point/trace breaking) clears Gate 3!\n")



def main():
    lines = []
    t_start = time.time()
    run_self_tests(lines)

    flow_scales = [0.0, 0.30, 0.80]
    ts_h_pairs = [(1, 1), (2, 1), (3, 1), (2, 2)]

    configs = [
        {"name": "SU2 b=1.80 12x6^3", "theory": "SU2", "beta": 1.80, "T": 12, "L": 6, "n_therm": 60, "n_meas": 160, "n_sep": 3, "seed": 101, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU2 b=2.20 12x6^3", "theory": "SU2", "beta": 2.20, "T": 12, "L": 6, "n_therm": 80, "n_meas": 200, "n_sep": 3, "seed": 102, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU2 b=2.35 12x4^3", "theory": "SU2", "beta": 2.35, "T": 12, "L": 4, "n_therm": 80, "n_meas": 240, "n_sep": 3, "seed": 103, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU2 b=2.35 12x6^3", "theory": "SU2", "beta": 2.35, "T": 12, "L": 6, "n_therm": 80, "n_meas": 200, "n_sep": 3, "seed": 104, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU2 b=2.35 12x8^3", "theory": "SU2", "beta": 2.35, "T": 12, "L": 8, "n_therm": 60, "n_meas": 120, "n_sep": 3, "seed": 105, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU2 b=2.50 12x6^3", "theory": "SU2", "beta": 2.50, "T": 12, "L": 6, "n_therm": 80, "n_meas": 200, "n_sep": 3, "seed": 106, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU3 b=5.50 10x4^3", "theory": "SU3", "beta": 5.50, "T": 10, "L": 4, "n_therm": 50, "n_meas": 120, "n_sep": 2, "seed": 201, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU3 b=5.80 10x4^3", "theory": "SU3", "beta": 5.80, "T": 10, "L": 4, "n_therm": 50, "n_meas": 120, "n_sep": 2, "seed": 202, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "SU3 b=6.00 10x4^3", "theory": "SU3", "beta": 6.00, "T": 10, "L": 4, "n_therm": 50, "n_meas": 120, "n_sep": 2, "seed": 203, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "U1  b=0.90 12x6^3", "theory": "U1",  "beta": 0.90, "T": 12, "L": 6, "n_therm": 60, "n_meas": 160, "n_sep": 3, "seed": 301, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "U1  b=1.01 12x6^3", "theory": "U1",  "beta": 1.01, "T": 12, "L": 6, "n_therm": 80, "n_meas": 160, "n_sep": 3, "seed": 302, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
        {"name": "U1  b=1.25 12x6^3", "theory": "U1",  "beta": 1.25, "T": 12, "L": 6, "n_therm": 80, "n_meas": 160, "n_sep": 3, "seed": 303, "flow_scales": flow_scales, "ts_h_pairs": ts_h_pairs},
    ]

    log(lines, "=" * 80)
    log(lines, f"PART B. 4D WILSON MONTE CARLO ({len(configs)} ENSEMBLES: SU(2), SU(3), U(1), VOLUME SCAN)")
    log(lines, f"Flow scales t_3D = {flow_scales}; Two-slice exact additive odd-slab (ts, h) = {ts_h_pairs}")
    log(lines, "=" * 80)

    with ProcessPoolExecutor(max_workers=4) as ex:
        outs = list(ex.map(run_ensemble, configs))

    log(lines, "\n--- TABLE B1. NON-ABELIAN COLOR-FRAME ISOTROPY, BIANCHI FRUSTRATION & 3-PT NON-GAUSSIANITY ---")
    log(lines, f"{'Ensemble':<18s} | {'<P>':>6s} | {'rho_fr(0->.8)':>15s} | {'rho_cm(0->.8)':>15s} | {'Bian/Act(0->.8)':>17s} | {'r(Vf,Act) t=0,1':>15s} | {'r(Tdg,Tcl)':>10s}")
    log(lines, "-" * 112)
    for o in outs:
        c = o["cfg"]
        rf = f"{o['rho_frame'][0]:.3f}->{o['rho_frame'][-1]:.3f}"
        rc = f"{o['rho_comm'][0]:.3f}->{o['rho_comm'][-1]:.3f}"
        bn = f"{o['bianchi_norm'][0]:.3f}->{o['bianchi_norm'][-1]:.4f}"
        rva = f"{o['corr_vf_act_0']:+.3f},{o['corr_vf_act_1']:+.3f}"
        log(lines, f"{c['name']:<18s} | {o['plaq']:6.4f} | {rf:>15s} | {rc:>15s} | {bn:>17s} | {rva:>15s} | {o['corr_sh_0']:+10.4f}")

    for ch in ("0++", "p_min", "DIFF"):
        log(lines, f"\n--- TABLE B2 ({ch}). EXACT TWO-SLICE ADDITIVE ODD-SLAB INNOVATION (Zero-Bias 8-Fold CV +/- JK SE) ---")
        log(lines, f"{'Ensemble':<18s} | {'(ts,h)':>6s} | {'eta_max':>8s} | {'Act/Drop':>13s} | {'Vf/Drop':>13s} | {'dGTG/Drop':>13s} | {'All/Drop':>13s} | {'Gain/Drop':>13s}")
        log(lines, "-" * 114)
        for o in outs:
            c = o["cfg"]
            for (ts, h) in ((1, 1), (2, 1), (2, 2)):
                r = o["results"][(ch, ts, h)]
                emax = r["all"]["drop"] / r["all"]["B_ts"] if abs(r["all"]["B_ts"]) > 1e-20 else float("nan")
                fmt = lambda d: f"{100*d['cap']:+5.1f}+/-{100*d['cap_se']:4.1f}%"
                gfmt = f"{100*r['gain_cap']:+5.1f}+/-{100*r['gain_cap_se']:4.1f}%"
                log(lines, f"{c['name']:<18s} | ({ts},{h})  | {emax:8.2f} | {fmt(r['act']):>13s} | {fmt(r['vframe']):>13s} | {fmt(r['dgtg']):>13s} | {fmt(r['all']):>13s} | {gfmt:>13s}")

    log(lines, "\n--- TABLE B3. TIME-SEPARATION SCALING OF dGTG INNOVATION eta_dGTG(ts, h=1) (0++ & p_min) ---")
    log(lines, f"{'Ensemble':<18s} | {'ch':>5s} | {'ts=1: eta_dGTG (cap%)':>23s} | {'ts=2: eta_dGTG (cap%)':>23s} | {'ts=3: eta_dGTG (cap%)':>23s}")
    log(lines, "-" * 104)
    for o in outs:
        c = o["cfg"]
        for ch in ("0++", "p_min"):
            cols = []
            for ts in (1, 2, 3):
                rd = o["results"][(ch, ts, 1)]["dgtg"]
                cols.append(f"{rd['eta']:+6.2f}+/-{rd['eta_se']:4.2f} ({100*rd['cap']:+4.0f}%)")
            log(lines, f"{c['name']:<18s} | {ch:>5s} | {cols[0]:>23s} | {cols[1]:>23s} | {cols[2]:>23s}")

    log(lines, "\n--- TABLE B4. 4D CLOVER SHEAR T_{3k}^{clover} vs NON-ABELIAN T_{3k}^{dGTG} ---")
    log(lines, f"{'Ensemble':<18s} | {'<T_cl> +/- SE':>15s} | {'<T_dg> +/- SE':>15s} | {'C_cl(0) -> C_cl(1) -> C_cl(2)':>30s} | {'C_dg(0) -> C_dg(1)':>20s}")
    log(lines, "-" * 112)
    for o in outs:
        c = o["cfg"]
        sc = o["shear_corr"]
        mcl = f"{o['mean_Tcl'][0]:+.4f}+/-{o['mean_Tcl'][1]:.4f}"
        mdg = f"{o['mean_Tdg'][0]:+.4f}+/-{o['mean_Tdg'][1]:.4f}"
        ccl = f"{sc[0][0]:.3e}->{sc[1][0]:.2e}->{sc[2][0]:.2e}"
        cdg = f"{sc[0][2]:.3e}->{sc[1][2]:.2e}"
        log(lines, f"{c['name']:<18s} | {mcl:>15s} | {mdg:>15s} | {ccl:>30s} | {cdg:>20s}")

    log(lines, "")
    run_ir_cft_controls(lines)
    log(lines, f"Total wall time: {time.time() - t_start:.1f}s")

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text("\n".join(lines) + "\n")
    log(lines, f"Archived output written to {OUT_PATH.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
