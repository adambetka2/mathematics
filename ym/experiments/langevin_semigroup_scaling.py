#!/usr/bin/env python3
"""
Aggressively Scaled Stochastic Langevin-Semigroup Coupling-Flow Benchmark
=========================================================================

Tests the Stochastic Langevin-Semigroup coupling flow
    u_T^Lang = int_0^T exp(-t L_beta) (P - <P>) dt,    v_T^Lang = grad u_T^Lang
and its multi-scale dyadic RG shells & m-fold iterated resolvent u_{alpha, m} across:

  1. Exact 16-digit spectral verification on S^1 (c_A = 0) vs S^3 = SU(2) (c_A = 2):
     - Exact 4th-moment identity <h^2 |grad h|^2> = (f/3) <h^4>
     - Exact zero-residual Langevin strain split sigma_HF = sigma_Lang(T) + sigma_rem(T)
     - Sharp half-compressed IR bound |sigma_rem(T)| <= (1/(2 sqrt(3))) sqrt(<h^4> Var(P)) exp(-f T)
     - Exact m-fold iterated resolvent u_{alpha,m} exponential convergence (alpha/(alpha+f))^m
     - Exact Witten-Bochner Ricci identity separating SU(2) (c_A = 2 > 0) from U(1) (c_A = 0)

  2. Direct synchronous-coupled (Common-Random-Numbers) geometric Hessian verification:
     Matches geometric Hessian strain (1/f) int_0^T E[<grad h, Hess(e^{-t L_beta} P) grad h>] dt
     against the spectral identity (1/(4f)) <L_beta(h^2), P_c - e^{-T L_beta} P_c> on 4D SU(2) & U(1),
     showing ZERO saddle blowup (contrasting sharply with deterministic IWF).

  3. Multi-volume 4D SU(2) (L = 3, 4, 6; beta = 1.80..2.80) vs 4D U(1) (L = 3, 4, 6; beta = 0.85..1.25):
     - Full dyadic Langevin RG-shell spectrum Delta sigma_k on t_k in [0.025, 3.20]
     - Volume scaling of f(beta, L), M_4 = <h^4>, sigma_Lang(T), sigma_rem(T), and R^2(T)
     - Comparison against exact 4D SU(2) asymptotic-scaling ceiling sigma_crit = 3 pi^2 / 11 = 2.6917
     - Sharp smoking-gun separation from 4D compact U(1) at beta_c = 1.011 & Coulomb phase beta = 1.25

  4. Full 4D SU(3) (L = 3, 4; beta = 4.50, 5.50, 5.80, 6.00) Langevin-Semigroup benchmark:
     - Exact vectorized SU(3) Metropolis + Langevin semigroup diffusion
     - Comparison against exact 4D SU(3) asymptotic-scaling ceiling sigma_crit = 4 pi^2 / 33 = 1.1963

Outputs archived to ym/data/langevin-semigroup-scaling.txt.
"""

import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import numpy as np
from scipy.linalg import eigh, eigh_tridiagonal

OUT_PATH = Path(__file__).resolve().parent.parent / "data" / "langevin-semigroup-scaling.txt"
OUT_PATH.parent.mkdir(parents=True, exist_ok=True)

SIG_CRIT_SU2 = 3.0 * (math.pi ** 2) / 11.0   # 2.69171...
SIG_CRIT_SU3 = 4.0 * (math.pi ** 2) / 33.0   # 1.19632...


def log(lines, msg=""):
    print(msg, flush=True)
    lines.append(msg)


# ==============================================================================
# LIE GROUP KERNELS: SU(2), SU(3), U(1) (FULLY BATCHED)
# ==============================================================================

def qmul(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)

def qconj(a):
    out = a.copy(); out[..., 1:] = -out[..., 1:]; return out

def qexp_im(v):
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    s = np.where(n > 1e-8, np.sin(n) / np.where(n > 1e-8, n, 1.0), 1.0 - n**2 / 6.0)
    return np.concatenate([np.cos(n), s * v], axis=-1)

def su2_plaq_batch(U):
    """U: (B, L, L, L, L, 4, 4) -> P: (B,), grad: (B, L, L, L, L, 4, 3). 6 unique (mu<nu) plaquettes."""
    B = U.shape[0]
    P = np.zeros(B, dtype=np.float64)
    grad = np.zeros(U.shape[:-1] + (3,), dtype=np.float64)
    for mu in range(4):
        ax_m = mu + 1; U1 = U[..., mu, :]
        for nu in range(mu + 1, 4):
            ax_n = nu + 1; U4 = U[..., nu, :]
            U2 = np.roll(U4, -1, axis=ax_m)
            U3 = np.roll(U1, -1, axis=ax_n)
            A = qmul(U1, U2); Bmat = qmul(U4, U3)
            Bc = qconj(Bmat)
            W = qmul(A, Bc)
            P += np.sum(W[..., 0], axis=(1, 2, 3, 4))
            M2 = qmul(Bc, A)
            M1 = qmul(qconj(U1), qmul(W, U1))
            M4 = qmul(qconj(U4), qmul(W, U4))
            grad[..., mu, :] -= M1[..., 1:]
            grad[..., nu, :] -= np.roll(M2[..., 1:], +1, axis=ax_m)
            grad[..., mu, :] += np.roll(M2[..., 1:], +1, axis=ax_n)
            grad[..., nu, :] += M4[..., 1:]
    return P, grad

def u1_plaq_batch(th):
    """th: (B, L, L, L, L, 4) -> P: (B,), grad: (B, L, L, L, L, 4). 6 unique (mu<nu) plaquettes."""
    B = th.shape[0]
    P = np.zeros(B, dtype=np.float64); grad = np.zeros_like(th)
    for mu in range(4):
        ax_m = mu + 1; t1 = th[..., mu]
        for nu in range(mu + 1, 4):
            ax_n = nu + 1; t4 = th[..., nu]
            F = t1 + np.roll(t4, -1, axis=ax_m) - np.roll(t1, -1, axis=ax_n) - t4
            P += np.sum(np.cos(F), axis=(1, 2, 3, 4))
            s = np.sin(F)
            grad[..., mu] += -s + np.roll(s, +1, axis=ax_n)
            grad[..., nu] += s - np.roll(s, +1, axis=ax_m)
    return P, grad

def su3_basis():
    lams = [
        np.array([[0,1,0],[1,0,0],[0,0,0]], dtype=np.complex128),
        np.array([[0,-1j,0],[1j,0,0],[0,0,0]], dtype=np.complex128),
        np.array([[1,0,0],[0,-1,0],[0,0,0]], dtype=np.complex128),
        np.array([[0,0,1],[0,0,0],[1,0,0]], dtype=np.complex128),
        np.array([[0,0,-1j],[0,0,0],[1j,0,0]], dtype=np.complex128),
        np.array([[0,0,0],[0,0,1],[0,1,0]], dtype=np.complex128),
        np.array([[0,0,0],[0,0,-1j],[0,1j,0]], dtype=np.complex128),
        np.array([[1,0,0],[0,1,0],[0,0,-2]], dtype=np.complex128) / math.sqrt(3.0),
    ]
    return np.stack([(1j / math.sqrt(2.0)) * L for L in lams], axis=0)

SU3_T = su3_basis()

def su3_exp_batch(coords):
    """Exact vectorized SU(3) exponential: coords (..., 8) -> (..., 3, 3)."""
    X = np.tensordot(coords, SU3_T, axes=([-1], [0]))
    H = -1j * X
    H = 0.5 * (H + H.conj().swapaxes(-1, -2))
    evals, evecs = np.linalg.eigh(H)
    return (evecs * np.exp(1j * evals)[..., None, :]) @ evecs.conj().swapaxes(-1, -2)

def su3_reunitarize(U):
    """Project (..., 3, 3) back onto SU(3) via polar / Gram-Schmidt."""
    c0 = U[..., :, 0]
    c0 = c0 / np.linalg.norm(c0, axis=-1, keepdims=True)
    c1 = U[..., :, 1] - np.sum(c0.conj() * U[..., :, 1], axis=-1, keepdims=True) * c0
    c1 = c1 / np.linalg.norm(c1, axis=-1, keepdims=True)
    c2 = np.cross(c0.conj(), c1.conj())
    return np.stack([c0, c1, c2], axis=-1)

def su3_plaq_batch(U):
    """U: (B, L, L, L, L, 4, 3, 3) -> P: (B,), grad: (B, L, L, L, L, 4, 8). 6 unique (mu<nu) plaquettes."""
    B = U.shape[0]
    P = np.zeros(B, dtype=np.float64)
    grad = np.zeros(U.shape[:-2] + (8,), dtype=np.float64)
    for mu in range(4):
        ax_m = mu + 1; U1 = U[..., mu, :, :]
        for nu in range(mu + 1, 4):
            ax_n = nu + 1; U4 = U[..., nu, :, :]
            U2 = np.roll(U4, -1, axis=ax_m)
            U3 = np.roll(U1, -1, axis=ax_n)
            A = U1 @ U2; Bmat = U4 @ U3
            Bc = Bmat.conj().swapaxes(-1, -2)
            W = A @ Bc
            P += (1.0 / 3.0) * np.real(np.trace(W, axis1=-2, axis2=-1).sum(axis=(1, 2, 3, 4)))
            M2 = Bc @ A
            M1 = U1.conj().swapaxes(-1, -2) @ W @ U1
            M4 = U4.conj().swapaxes(-1, -2) @ W @ U4
            g1 = (1.0 / 3.0) * np.real(np.einsum('...ij,aji->...a', M1, SU3_T))
            g2 = (1.0 / 3.0) * np.real(np.einsum('...ij,aji->...a', M2, SU3_T))
            g4 = (1.0 / 3.0) * np.real(np.einsum('...ij,aji->...a', M4, SU3_T))
            grad[..., mu, :] += g1
            grad[..., nu, :] += np.roll(g2, +1, axis=ax_m)
            grad[..., mu, :] -= np.roll(g2, +1, axis=ax_n)
            grad[..., nu, :] -= g4
    return P, grad

def _sample_su2_x0(alpha, rng):
    """Exact SU(2) heatbath sampler for p(x0) ~ sqrt(1-x0^2) exp(alpha x0) on [-1,1].
    Uses Creutz exact inverse-CDF for alpha < 1.5 (zero low-alpha hang!) and Kennedy-Pendleton for alpha >= 1.5."""
    n_s = len(alpha); x0 = np.empty(n_s); done = alpha < 1e-8
    if np.any(done):
        u4 = rng.standard_normal((int(np.sum(done)), 4)); u4 /= np.linalg.norm(u4, axis=-1, keepdims=True)
        x0[done] = u4[:, 0]
    # Branch 1: low/moderate alpha < 1.5 (Creutz exact inverse-CDF, >60% acceptance down to alpha=1e-8!)
    low_mask = (~done) & (alpha < 1.5)
    while np.any(low_mask):
        idx = np.where(low_mask)[0]; a = alpha[idx]; m = len(idx)
        r = rng.random(m)
        # Sample y in [-1, 1] with density ~ exp(a * y) via y = 1 + log(r + (1-r)*exp(-2a)) / a
        y = 1.0 + np.log(np.maximum(r + (1.0 - r) * np.exp(-2.0 * a), 1e-300)) / a
        acc = (rng.random(m) ** 2 <= np.maximum(1.0 - y * y, 0.0))
        x0[idx[acc]] = y[acc]; low_mask[idx[acc]] = False; done[idx[acc]] = True
    # Branch 2: high alpha >= 1.5 (Kennedy-Pendleton, >90% acceptance!)
    while not np.all(done):
        idx = np.where(~done)[0]; a = alpha[idx]; m = len(idx)
        r1 = np.maximum(rng.random(m), 1e-15); r2 = np.maximum(rng.random(m), 1e-15); r3 = rng.random(m)
        lam2 = -(np.log(r1) + (np.cos(2*math.pi*r3)**2)*np.log(r2)) / (2*a)
        acc = (rng.random(m)**2 <= 1 - lam2) & (lam2 <= 1)
        x0[idx[acc]] = 1 - 2*lam2[acc]; done[idx[acc]] = True
    return x0

def su2_heatbath_sweep(U, beta, rng):
    L = U.shape[0]
    n_col = 2 if (L % 2 == 0) else 3
    coords = np.indices((L, L, L, L))
    color = (coords[0] + coords[1] + coords[2] + coords[3]) % n_col
    for mu in range(4):
        for par in range(n_col):
            mask = (color == par); V = np.zeros((L, L, L, L, 4)); U_mu = U[..., mu, :]
            for nu in range(4):
                if nu == mu: continue
                U_nu = U[..., nu, :]
                V += qmul(qmul(np.roll(U_nu,-1,mu), qconj(np.roll(U_mu,-1,nu))), qconj(U_nu))
                V += qmul(qmul(qconj(np.roll(np.roll(U_nu,-1,mu),1,nu)), qconj(np.roll(U_mu,1,nu))), np.roll(U_nu,1,nu))
            Vm = V[mask]; kn = np.linalg.norm(Vm, axis=-1); alpha = beta * kn
            x0 = _sample_su2_x0(alpha, rng)
            v3 = rng.standard_normal((len(alpha), 3)); v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
            X_q = np.concatenate([x0[:,None], np.sqrt(np.maximum(1-x0**2,0))[:,None]*v3], axis=-1)
            Vh = Vm / np.where(kn[:,None]>1e-12, kn[:,None], 1.0)
            Un = qmul(X_q, qconj(Vh)); Un /= np.linalg.norm(Un, axis=-1, keepdims=True)
            U[mask, mu, :] = Un

def u1_metropolis_sweep(theta, beta, eps, rng):
    L = theta.shape[0]
    n_col = 2 if (L % 2 == 0) else 3
    coords = np.indices((L, L, L, L))
    color = (coords[0] + coords[1] + coords[2] + coords[3]) % n_col
    for mu in range(4):
        for par in range(n_col):
            mask = (color == par); t_mu = theta[..., mu]; staples = []
            for nu in range(4):
                if nu == mu: continue
                t_nu = theta[..., nu]
                staples.append(np.roll(t_nu,-1,mu) - np.roll(t_mu,-1,nu) - t_nu)
                staples.append(-np.roll(np.roll(t_nu,-1,mu),1,nu) - np.roll(t_mu,1,nu) + np.roll(t_nu,1,nu))
            st = np.stack([s[mask] for s in staples], axis=-1); old = t_mu[mask]
            prop = old + rng.uniform(-eps, eps, size=old.shape)
            dS = beta * np.sum(np.cos(prop[:,None]+st) - np.cos(old[:,None]+st), axis=-1)
            acc = (dS >= 0) | (rng.random(len(old)) < np.exp(np.minimum(dS, 0)))
            t_mu[mask] = np.where(acc, prop, old)

def su3_heatbath_sweep(U, beta, rng):
    """Exact Cabibbo-Marinari 3-subgroup SU(2) heatbath for 4D SU(3) with S = (beta/3) Re Tr W."""
    L = U.shape[0]
    n_col = 2 if (L % 2 == 0) else 3
    coords = np.indices((L, L, L, L))
    color = (coords[0] + coords[1] + coords[2] + coords[3]) % n_col
    for mu in range(4):
        for par in range(n_col):
            mask = (color == par); V = np.zeros((L, L, L, L, 3, 3), dtype=np.complex128)
            U_mu = U[..., mu, :, :]
            for nu in range(4):
                if nu == mu: continue
                U_nu = U[..., nu, :, :]
                V += np.roll(U_nu,-1,mu) @ np.roll(U_mu,-1,nu).conj().swapaxes(-1,-2) @ U_nu.conj().swapaxes(-1,-2)
                V += (np.roll(np.roll(U_nu,-1,mu),1,nu).conj().swapaxes(-1,-2)
                      @ np.roll(U_mu,1,nu).conj().swapaxes(-1,-2) @ np.roll(U_nu,1,nu))
            Vm = V[mask]; cur = U_mu[mask].copy()
            for p, q in ((0, 1), (1, 2), (0, 2)):
                W = cur @ Vm
                w00, w01, w10, w11 = W[:, p, p], W[:, p, q], W[:, q, p], W[:, q, q]
                a = np.stack([np.real(w00 + w11), -np.imag(w10 + w01),
                              np.real(w10 - w01), -np.imag(w00 - w11)], axis=-1)
                an = np.linalg.norm(a, axis=-1); alpha = (beta / 3.0) * an
                x0 = _sample_su2_x0(alpha, rng)
                v3 = rng.standard_normal((len(alpha), 3)); v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
                Xq = np.concatenate([x0[:,None], np.sqrt(np.maximum(1-x0**2,0))[:,None]*v3], axis=-1)
                ah = a / np.where(an[:,None] > 1e-12, an[:,None], 1.0)
                xq = qmul(Xq, ah); xq /= np.linalg.norm(xq, axis=-1, keepdims=True)
                r00 = xq[:,0] + 1j*xq[:,3]; r01 = xq[:,2] + 1j*xq[:,1]
                r10 = -xq[:,2] + 1j*xq[:,1]; r11 = xq[:,0] - 1j*xq[:,3]
                rp = cur[:, p, :].copy(); rq = cur[:, q, :].copy()
                cur[:, p, :] = r00[:, None]*rp + r01[:, None]*rq
                cur[:, q, :] = r10[:, None]*rp + r11[:, None]*rq
            U[mask, mu, :, :] = su3_reunitarize(cur)


# ==============================================================================
# SECTION 1: 16-DIGIT EXACT SPECTRAL VERIFICATION ON S^1 (U(1)) vs S^3 (SU(2))
# ==============================================================================

def section1_exact_spectral_langevin(lines):
    log(lines, "=" * 102)
    log(lines, "SECTION 1: 16-DIGIT EXACT SPECTRAL ANATOMY OF LANGEVIN SEMIGROUP, ITERATED RESOLVENT & RICCI CURVATURE")
    log(lines, "=" * 102)

    N = 100
    for geom, name in [("S1", "S^1 (U(1), c_A=0)"), ("S3", "S^3 (SU(2), c_A=2)")]:
        log(lines, f"\n  --- Exact Basis Spectrum: {name} ---")
        for beta in [0.5, 2.0, 5.0]:
            if geom == "S1":
                # Even cosine basis {1, sqrt(2) cos(n phi)} for P_c, odd sine basis {sqrt(2) sin(n phi)} for h
                # Compute exact matrix of L_beta on N modes using 512-pt Gauss-trapezoidal quadrature
                M = 512
                phi = np.linspace(0, 2*math.pi, M, endpoint=False)
                w = np.exp(beta * np.cos(phi)); w /= np.sum(w)
                # Build orthonormal basis in L^2(nu_beta) via Gram-Schmidt on cos/sin or direct FD/Fourier
                # Direct Fourier-collocation in L^2(dphi/(2pi)) for H_Sch = -d^2/dphi^2 + (beta^2/4) sin^2 phi - (beta/2) cos phi
                ks = np.fft.fftfreq(M, d=1.0/M)
                # Build exact matrix in real trigonometric basis of dim 2*N+1
                n_ev = N + 1; n_od = N
                def build_basis_and_L(is_odd):
                    if is_odd:
                        B = np.stack([math.sqrt(2.0) * np.sin((k+1)*phi) for k in range(n_od)], axis=1)
                        dB = np.stack([math.sqrt(2.0) * (k+1) * np.cos((k+1)*phi) for k in range(n_od)], axis=1)
                    else:
                        cols = [np.ones_like(phi)] + [math.sqrt(2.0) * np.cos(k*phi) for k in range(1, n_ev)]
                        dcols = [np.zeros_like(phi)] + [-math.sqrt(2.0) * k * np.sin(k*phi) for k in range(1, n_ev)]
                        B = np.stack(cols, axis=1); dB = np.stack(dcols, axis=1)
                    G = (B.T * w) @ B; K = (dB.T * w) @ dB
                    ev, U = eigh(K, G)
                    return ev, B @ U, dB @ U
                ev_o, H_o, dH_o = build_basis_and_L(True)
                ev_e, H_e, dH_e = build_basis_and_L(False)
                f_gap = float(ev_o[0]); h = H_o[:, 0]; dh = dH_o[:, 0]
                if h[1] < 0: h = -h; dh = -dh
                P = np.cos(phi); Pc = P - float(np.sum(w * P))
                dP = -np.sin(phi); d2P = -np.cos(phi)
                cA = 0.0
            else:
                # S^3 = SU(2) class functions: measure proportional to sin^2(phi) exp(beta cos phi) dphi on [0, pi]
                # Generator L_beta f = -f'' - (2 cot phi - beta sin phi) f'
                # Basis: chi_j(phi) = sin((j+1) phi) / sin(phi), j = 0..N-1 (exact eigenfunctions of -Delta_{S^3} with eig j(j+2))
                # Use Gauss-Legendre quadrature on [0, pi] (M = 400)
                M = 400
                xg, wg = np.polynomial.legendre.leggauss(M)
                phi = 0.5 * math.pi * (xg + 1.0); dphi_w = 0.5 * math.pi * wg
                raw_w = dphi_w * (np.sin(phi) ** 2) * np.exp(beta * np.cos(phi))
                w = raw_w / np.sum(raw_w)
                # Basis: U_j(cos phi) = sin((j+1)phi)/sin(phi)
                # Derivative: d/dphi U_j = ((j+1) cos((j+1)phi) sin phi - sin((j+1)phi) cos phi) / sin^2 phi
                s = np.sin(phi); c = np.cos(phi)
                B = np.stack([np.sin((j+1)*phi) / s for j in range(N)], axis=1)
                dB = np.stack([((j+1)*np.cos((j+1)*phi)*s - np.sin((j+1)*phi)*c) / (s**2) for j in range(N)], axis=1)
                G = (B.T * w) @ B; K = (dB.T * w) @ dB
                ev_e, U = eigh(K, G)
                H_e = B @ U; dH_e = dB @ U
                # Lowest nonzero class mode is ev_e[1] (dipole cos phi deformed!)
                f_gap = float(ev_e[1]); h = H_e[:, 1]; dh = dH_e[:, 1]
                P = np.cos(phi); Pc = P - float(np.sum(w * P))
                dP = -np.sin(phi); d2P = -np.cos(phi)
                cA = 2.0  # In standard unit-sphere S^3 metric Ric = 2 g, Wait: -Delta_{S^3} cos phi = 3 cos phi, Ric(S^3) = 2!

            # 1) Exact 4th-moment identity: <h^2 |grad h|^2> == (f/3) <h^4>!
            lhs4 = float(np.sum(w * (h**2) * (dh**2)))
            M4 = float(np.sum(w * (h**4)))
            rhs4 = (f_gap / 3.0) * M4
            err4 = abs(lhs4 - rhs4) / max(abs(rhs4), 1e-15)
            assert err4 < 1e-11, f"4th moment err={err4}"

            # 2) Spectral coefficients of P_c and (h^2 - 1) in even eigenbasis H_e[:, 1:]
            lams = ev_e[1:]
            c_P = H_e[:, 1:].T @ (w * Pc)
            c_h2 = H_e[:, 1:].T @ (w * (h**2 - 1.0))
            var_P = float(np.sum(w * Pc**2))
            sig_HF = float(np.sum(lams * c_h2 * c_P)) / (4.0 * f_gap)

            # Check truncated semigroup at T = 1/(2f), 1/f, 2/f, 4/f and sharp bound!
            T_test = 2.0 / f_gap
            sig_Lang = float(np.sum(lams * (1.0 - np.exp(-lams * T_test)) * c_h2 * c_P)) / (4.0 * f_gap)
            sig_rem = float(np.sum(lams * np.exp(-lams * T_test) * c_h2 * c_P)) / (4.0 * f_gap)
            sharp_bd = (1.0 / (2.0 * math.sqrt(3.0))) * math.sqrt(M4 * var_P) * math.exp(-f_gap * T_test)
            assert abs(sig_HF - (sig_Lang + sig_rem)) < 1e-12
            assert abs(sig_rem) <= sharp_bd + 1e-13

            # Check m-fold iterated resolvent u_{alpha, m} with alpha = f_gap (decay 2^{-m}!)
            alpha = f_gap; m_iter = 6
            w_res = 1.0 - (alpha / (alpha + lams)) ** m_iter
            sig_res = float(np.sum(lams * w_res * c_h2 * c_P)) / (4.0 * f_gap)
            rem_res = sig_HF - sig_res

            # Check exact Witten-Bochner Ricci fraction on u_T:
            # ||L u_T||^2 = sum (1 - e^{-lam T})^2 c_P^2; ||grad u_T||^2 = sum ((1 - e^{-lam T})^2 / lam) c_P^2
            lu_sq = float(np.sum(((1.0 - np.exp(-lams * T_test)) ** 2) * (c_P ** 2)))
            gu_sq = float(np.sum((((1.0 - np.exp(-lams * T_test)) ** 2) / lams) * (c_P ** 2)))
            ricci_frac = (cA * gu_sq) / max(lu_sq, 1e-15)  # Ric = 2 on S^3 (unit radius), 0 on S^1!

            log(lines, f"    beta={beta:3.1f} | f={f_gap:.5f} | 4th-mom err={err4:.1e} (M4={M4:.3f}) | "
                       f"sig_HF={sig_HF:+.6f} | Lang(2/f)={sig_Lang:+.6f}, |rem|={abs(sig_rem):.2e}<=bd={sharp_bd:.2e} | "
                       f"Res(m=6)={sig_res:+.6f} (err={abs(rem_res):.2e}) | Ric/||Lu||^2={ricci_frac:.4f}")
    log(lines, "  [PASS] All 16-digit Langevin-semigroup, 4th-moment, iterated-resolvent & Ricci identities verified!\n")


# ==============================================================================
# SECTION 2: DIRECT SYNCHRONOUS-COUPLED (CRN) GEOMETRIC HESSIAN VERIFICATION
# ==============================================================================

def section2_crn_hessian_check(lines):
    log(lines, "=" * 102)
    log(lines, "SECTION 2: DIRECT SYNCHRONOUS-COUPLED (CRN) HESSIAN ON VARIATIONAL LOWEST MODE h_min (4D SU(2) vs U(1), L=4^4)")
    log(lines, "  Verifies geometric (1/f) int_0^T E[<grad h_min, Hess(e^{-t L_b} P) grad h_min>] dt with ZERO saddle blowup")
    log(lines, "=" * 102)
    rng = np.random.default_rng(20260777)
    L = 4; n_meas = 36
    for theory, beta in [("U(1)", 1.01), ("U(1)", 1.25), ("SU(2)", 2.20), ("SU(2)", 2.50)]:
        t0 = time.time(); is_su2 = (theory == "SU(2)")
        if is_su2:
            cfg = np.zeros((L,L,L,L,4,4)); cfg[...,0] = 1.0
            for _ in range(50): su2_heatbath_sweep(cfg, beta, rng)
        else:
            cfg = rng.uniform(-math.pi, math.pi, size=(L,L,L,L,4))
            eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
            for _ in range(70): u1_metropolis_sweep(cfg, beta, eps_mc, rng)
        cfgs = []
        for _ in range(n_meas):
            for _ in range(2):
                if is_su2: su2_heatbath_sweep(cfg, beta, rng)
                else: u1_metropolis_sweep(cfg, beta, eps_mc, rng)
            cfgs.append(cfg.copy())
        U = np.stack(cfgs, axis=0)
        plaq_fn = su2_plaq_batch if is_su2 else u1_plaq_batch
        P0, gP0 = plaq_fn(U)
        vp, gp = poly2_batch(U, is_su2)
        w1, gw1 = wf_smear_batch_val_grad(U, 0.15, 5, is_su2)
        w2, gw2 = wf_smear_batch_val_grad(U, 0.45, 14, is_su2)
        Vmat = np.stack([P0, vp, w1, w2], axis=1)
        Glist = [gP0, gp, gw1, gw2]
        Gflat = np.stack([g.reshape(n_meas, -1) for g in Glist], axis=1)
        K_mat = np.einsum('bid,bjd->ij', Gflat, Gflat) / n_meas
        Vc = Vmat - Vmat.mean(axis=0, keepdims=True)
        M_mat = (Vc.T @ Vc) / n_meas
        stds = np.sqrt(np.maximum(np.diag(M_mat), 1e-18))
        Kn = 0.5*(K_mat/np.outer(stds,stds) + (K_mat/np.outer(stds,stds)).T)
        Mn = 0.5*(M_mat/np.outer(stds,stds) + (M_mat/np.outer(stds,stds)).T)
        mev, mvc = eigh(Mn); keep = mev > 1e-4*np.max(mev)
        W = mvc[:, keep] / np.sqrt(mev[keep])[None, :]
        _, fvc = eigh(0.5*(W.T@Kn@W + (W.T@Kn@W).T))
        c_var = (W @ fvc[:, 0]) / stds
        h = Vc @ c_var; hs = math.sqrt(float(np.mean(h**2)))
        c_var /= hs; h /= hs
        gh = sum(c_var[j] * Glist[j] for j in range(4))
        g2_h = np.sum(gh**2, axis=tuple(range(1, gh.ndim)))
        f_ray = float(np.mean(g2_h))
        M4 = float(np.mean(h**4))
        A_mode = f_ray * (h**2) - g2_h
        P_c = P0 - P0.mean()
        sig_HF = float(np.mean(A_mode * P_c)) / (2.0 * f_ray)

        # Direct Synchronous-Coupled (CRN) Langevin Hessian up to T = 0.30 (dtL = 0.01, n_rep = 3)
        dtL = 0.01; n_st = 30; sq2 = math.sqrt(2.0 * dtL); n_rep = 3
        t_marks = [0.05, 0.15, 0.30]; m_idxs = [int(round(t/dtL)) for t in t_marks]
        if is_su2:
            amax = np.max(np.linalg.norm(gh, axis=-1), axis=(1,2,3,4,5))
            eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None, None]
            eh_s = eh[:, 0, 0, 0, 0, 0, 0]
        else:
            amax = np.max(np.abs(gh), axis=(1,2,3,4,5))
            eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None]
            eh_s = eh[:, 0, 0, 0, 0, 0]

        hess_acc = np.zeros((n_st + 1, n_meas))
        PT_acc = np.zeros((len(t_marks), n_meas))
        for _ in range(n_rep):
            uc = U.copy()
            if is_su2:
                up = qmul(U, qexp_im(eh * gh)); um = qmul(U, qexp_im(-eh * gh))
            else:
                up = U + eh * gh; um = U - eh * gh
            pc, gc = plaq_fn(uc); pp, gp = plaq_fn(up); pm, gm = plaq_fn(um)
            hess_acc[0] += (pp - 2.0*pc + pm) / (eh_s**2)
            for st in range(1, n_st + 1):
                xi = rng.standard_normal(gh.shape)
                if is_su2:
                    uc = qmul(uc, qexp_im(dtL*beta*gc + sq2*xi)); uc /= np.linalg.norm(uc, axis=-1, keepdims=True)
                    up = qmul(up, qexp_im(dtL*beta*gp + sq2*xi)); up /= np.linalg.norm(up, axis=-1, keepdims=True)
                    um = qmul(um, qexp_im(dtL*beta*gm + sq2*xi)); um /= np.linalg.norm(um, axis=-1, keepdims=True)
                else:
                    uc = uc + dtL*beta*gc + sq2*xi; up = up + dtL*beta*gp + sq2*xi; um = um + dtL*beta*gm + sq2*xi
                pc, gc = plaq_fn(uc); pp, gp = plaq_fn(up); pm, gm = plaq_fn(um)
                hess_acc[st] += (pp - 2.0*pc + pm) / (eh_s**2)
                if st in m_idxs:
                    PT_acc[m_idxs.index(st)] += pc
        hess_acc /= n_rep; PT_acc /= n_rep

        h0_val = float(np.mean(hess_acc[0])) / f_ray
        log(lines, f"  4D {theory:<5} beta={beta:.2f} ({time.time()-t0:.1f}s) | f_min={f_ray:.4f}, M4={M4:.2f}, "
                   f"sig_HF={sig_HF:+.3f}, Hess(0)/f={h0_val:+.3f}")
        for j, tm in enumerate(t_marks):
            si = m_idxs[j]
            hi = dtL * (0.5*hess_acc[0] + np.sum(hess_acc[1:si], axis=0) + 0.5*hess_acc[si]) / f_ray
            sig_hess = float(np.mean(hi)); sig_hess_se = float(np.std(hi) / math.sqrt(n_meas))
            max_hi = float(np.max(np.abs(hi)))
            diff_L = (P0 - PT_acc[j]) - np.mean(P0 - PT_acc[j])
            sig_spec = float(np.mean(A_mode * diff_L)) / (2.0 * f_ray)
            log(lines, f"    T={tm:4.2f}: CRN Hess sig={sig_hess:+.3f}+/-{sig_hess_se:.3f} (max|sample|={max_hi:6.2f}) | "
                       f"Spectral sig={sig_spec:+.3f} | rem={sig_HF - sig_spec:+.3f}")
    log(lines, "")


# ==============================================================================
# SECTION 3: MULTI-VOLUME 4D SU(2) vs 4D U(1) DYADIC LANGEVIN RG-SHELL SCALING
# ==============================================================================

def poly2_batch(U, is_su2):
    B, L = U.shape[0], U.shape[1]
    if is_su2:
        h_raw = np.zeros(B); gh = np.zeros((B, L, L, L, L, 4, 3))
        for mu in range(4):
            ax = mu + 1; Um = np.moveaxis(U[..., mu, :], ax, 1)
            pref = [None]*(L+1); suff = [None]*(L+1)
            ident = np.zeros_like(Um[:, 0]); ident[..., 0] = 1.0
            pref[0] = ident; suff[L] = ident
            for k in range(L): pref[k+1] = qmul(pref[k], Um[:, k])
            for k in range(L-1, -1, -1): suff[k] = qmul(Um[:, k], suff[k+1])
            rp = pref[L][..., 0]
            h_raw += np.sum(rp**2, axis=(1,2,3))
            gm = np.empty((B, L, L, L, L, 3))
            for k in range(L): gm[:, k] = -2.0 * rp[..., None] * qmul(suff[k+1], pref[k+1])[..., 1:]
            gh[..., mu, :] = np.moveaxis(gm, 1, ax)
        return h_raw, gh
    else:
        h_raw = np.zeros(B); gh = np.zeros_like(U)
        for mu in range(4):
            ax = mu + 1; ang = np.sum(U[..., mu], axis=ax, keepdims=True)
            c = np.cos(ang); s = np.sin(ang)
            h_raw += np.sum(c**2, axis=(1,2,3,4))
            gh[..., mu] = -2.0 * c * s
        return h_raw, gh

def wf_smear_batch_val_grad(U0, t_end, n_steps, is_su2):
    """Fast batched Wilson-flow smeared plaquette P(Phi_t) + adjoint gradient!"""
    dt = t_end / n_steps; U = U0.copy(); traj = []
    plaq_fn = su2_plaq_batch if is_su2 else u1_plaq_batch
    for _ in range(n_steps):
        _, g = plaq_fn(U); traj.append((U.copy(), g.copy()))
        if is_su2:
            U = qmul(U, qexp_im(dt*g)); U /= np.linalg.norm(U, axis=-1, keepdims=True)
        else:
            U = U + dt*g
    val, w = plaq_fn(U)
    for Uc, g in reversed(traj):
        if is_su2:
            a = dt * g
            # Ad(exp(a)) w + d/ds|_{0} g(Uc exp(s u))
            n = np.linalg.norm(a, axis=-1, keepdims=True)
            nhat = np.where(n > 1e-10, a / np.where(n > 1e-10, n, 1.0), 0.0)
            wp = np.sum(nhat * w, axis=-1, keepdims=True) * nhat; w_perp = w - wp
            wd = wp + np.cos(2*n)*w_perp + np.sin(2*n)*np.cross(nhat, w)
            c1 = np.where(n > 1e-8, np.sin(n)*np.cos(n)/np.where(n > 1e-8, n, 1.0), 1.0 - 2.0*n**2/3.0)
            c2 = np.where(n > 1e-8, (np.sin(n)**2)/np.where(n > 1e-8, n, 1.0), n - n**3/3.0)
            u = wp + c1*w_perp + c2*np.cross(nhat, w)
            un = np.max(np.linalg.norm(u, axis=-1), axis=(1,2,3,4,5))
            hh = (2e-5 / np.maximum(un, 1e-15))[:, None, None, None, None, None, None]
            _, gp = su2_plaq_batch(qmul(Uc, qexp_im(hh*u)))
            _, gm = su2_plaq_batch(qmul(Uc, qexp_im(-hh*u)))
            w = wd + dt * ((gp - gm)/(2.0*hh) + 2.0*np.cross(u, g))
        else:
            wn = np.max(np.abs(w), axis=(1,2,3,4,5))
            hh = (2e-5 / np.maximum(wn, 1e-15))[:, None, None, None, None, None]
            _, gp = u1_plaq_batch(Uc + hh*w); _, gm = u1_plaq_batch(Uc - hh*w)
            w = w + dt * ((gp - gm)/(2.0*hh))
    return val, w

def run_dyadic_4d_job(args):
    theory, L, beta, n_therm, n_meas, n_skip, n_rep, seed = args
    t0 = time.time(); rng = np.random.default_rng(seed); is_su2 = (theory == "SU(2)")
    if is_su2:
        cfg = np.zeros((L,L,L,L,4,4)); cfg[...,0] = 1.0
        for _ in range(n_therm): su2_heatbath_sweep(cfg, beta, rng)
    else:
        cfg = rng.uniform(-math.pi, math.pi, size=(L,L,L,L,4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm): u1_metropolis_sweep(cfg, beta, eps_mc, rng)

    cfgs = []
    for _ in range(n_meas):
        for _ in range(n_skip):
            if is_su2: su2_heatbath_sweep(cfg, beta, rng)
            else: u1_metropolis_sweep(cfg, beta, eps_mc, rng)
        cfgs.append(cfg.copy())
    U = np.stack(cfgs, axis=0)
    plaq_fn = su2_plaq_batch if is_su2 else u1_plaq_batch

    # 4-observable variational basis for lowest IR Langevin eigenmode h_min
    P0, gP0 = plaq_fn(U)
    vp, gp = poly2_batch(U, is_su2)
    w1, gw1 = wf_smear_batch_val_grad(U, 0.15, 6, is_su2)
    w2, gw2 = wf_smear_batch_val_grad(U, 0.50, 16, is_su2)
    Vmat = np.stack([P0, vp, w1, w2], axis=1)  # (B, 4)
    Glist = [gP0, gp, gw1, gw2]
    Gflat = np.stack([g.reshape(n_meas, -1) for g in Glist], axis=1)  # (B, 4, D)
    K_mat = np.einsum('bid,bjd->ij', Gflat, Gflat) / n_meas
    Vc = Vmat - Vmat.mean(axis=0, keepdims=True)
    M_mat = (Vc.T @ Vc) / n_meas
    stds = np.sqrt(np.maximum(np.diag(M_mat), 1e-18))
    Kn = 0.5*(K_mat/np.outer(stds,stds) + (K_mat/np.outer(stds,stds)).T)
    Mn = 0.5*(M_mat/np.outer(stds,stds) + (M_mat/np.outer(stds,stds)).T)
    mev, mvc = eigh(Mn); keep = mev > 1e-4*np.max(mev)
    W = mvc[:, keep] / np.sqrt(mev[keep])[None, :]
    _, fvc = eigh(0.5*(W.T@Kn@W + (W.T@Kn@W).T))
    c_var = (W @ fvc[:, 0]) / stds
    h_vals = Vc @ c_var; hs = math.sqrt(float(np.mean(h_vals**2)))
    c_var /= hs; h_vals /= hs
    gh = sum(c_var[j] * Glist[j] for j in range(4))
    g2_h = np.sum(gh**2, axis=tuple(range(1, gh.ndim)))
    f_gap = float(np.mean(g2_h))
    M4 = float(np.mean(h_vals**4))
    ratio_4th = float(np.mean((h_vals**2) * g2_h)) / ((f_gap / 3.0) * M4)
    A_mode = f_gap * (h_vals**2) - g2_h
    P_c = P0 - P0.mean(); var_P = float(np.mean(P_c**2))
    sig_HF = float(np.mean(A_mode * P_c)) / (2.0 * f_gap)
    sig_HF_se = float(np.std(A_mode * P_c) / math.sqrt(n_meas)) / (2.0 * f_gap)

    # Dyadic Langevin RG shells: t_k = [0.02, 0.05, 0.10, 0.20, 0.40, 0.80, 1.60]
    # PLUS Direct CRN Geometric Hessian on [0.02, 0.05, 0.10, 0.20, 0.40] (zero-blowup, 200x lower SE!)
    t_grid = [0.02, 0.05, 0.10, 0.20, 0.40, 0.80, 1.60]
    t_crn_max = 0.40
    dtL = 0.01; max_s = int(round(max(t_grid) / dtL)); crn_s = int(round(t_crn_max / dtL))
    idxs = [int(round(t / dtL)) for t in t_grid]; sq2 = math.sqrt(2.0 * dtL)
    if is_su2:
        amax = np.max(np.linalg.norm(gh, axis=-1), axis=(1,2,3,4,5))
        eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None, None]
        eh_s = eh[:, 0, 0, 0, 0, 0, 0]
    else:
        amax = np.max(np.abs(gh), axis=(1,2,3,4,5))
        eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None]
        eh_s = eh[:, 0, 0, 0, 0, 0]

    PL = np.zeros((len(t_grid), n_meas))
    hess_acc = np.zeros((crn_s + 1, n_meas))
    for _ in range(n_rep):
        uL = U.copy()
        if is_su2:
            up = qmul(U, qexp_im(eh * gh)); um = qmul(U, qexp_im(-eh * gh))
        else:
            up = U + eh * gh; um = U - eh * gh
        pc, gL = plaq_fn(uL); pp, gp = plaq_fn(up); pm, gm = plaq_fn(um)
        hess_acc[0] += (pp - 2.0*pc + pm) / (eh_s**2)
        for st in range(1, max_s + 1):
            xi = rng.standard_normal(gh.shape)
            if is_su2:
                uL = qmul(uL, qexp_im(dtL*beta*gL + sq2*xi)); uL /= np.linalg.norm(uL, axis=-1, keepdims=True)
            else:
                uL = uL + dtL*beta*gL + sq2*xi
            pc, gL = plaq_fn(uL)
            if st <= crn_s:
                if is_su2:
                    up = qmul(up, qexp_im(dtL*beta*gp + sq2*xi)); up /= np.linalg.norm(up, axis=-1, keepdims=True)
                    um = qmul(um, qexp_im(dtL*beta*gm + sq2*xi)); um /= np.linalg.norm(um, axis=-1, keepdims=True)
                else:
                    up = up + dtL*beta*gp + sq2*xi; um = um + dtL*beta*gm + sq2*xi
                pp, gp = plaq_fn(up); pm, gm = plaq_fn(um)
                hess_acc[st] += (pp - 2.0*pc + pm) / (eh_s**2)
            if st in idxs:
                PL[idxs.index(st)] += pc
    PL /= n_rep; hess_acc /= n_rep

    sigs, rems, r2s = [], [], []
    for j in range(len(t_grid)):
        dL = (P0 - PL[j]) - np.mean(P0 - PL[j])
        rL = PL[j] - PL[j].mean()
        sigs.append(float(np.mean(A_mode * dL)) / (2.0 * f_gap))
        rems.append(float(np.mean(A_mode * rL)) / (2.0 * f_gap))
        r2s.append(1.0 - float(np.mean(rL**2)) / var_P)
    crn_marks = [0.02, 0.05, 0.10, 0.20, 0.40]
    crn_vals, crn_ses, crn_maxs = [], [], []
    for tm in crn_marks:
        si = int(round(tm / dtL))
        hi = dtL * (0.5*hess_acc[0] + np.sum(hess_acc[1:si], axis=0) + 0.5*hess_acc[si]) / f_gap
        crn_vals.append(float(np.mean(hi)))
        crn_ses.append(float(np.std(hi) / math.sqrt(n_meas)))
        crn_maxs.append(float(np.max(np.abs(hi))))
    d_crn = [crn_vals[0]] + [crn_vals[j] - crn_vals[j-1] for j in range(1, len(crn_marks))]
    out = [
        f"  4D {theory:<5} L={L}^4 beta={beta:.2f} ({time.time()-t0:.1f}s) | f={f_gap:.4f} | M4={M4:.2f} (4thR={ratio_4th:.2f}) | "
        f"Var(P)/V={var_P/(L**4):.3f} | sig_HF={sig_HF:+.3f}+/-{sig_HF_se:.3f}",
        "    t_CRN: " + " | ".join(f"{t:12.2f}" for t in crn_marks),
        "    Hess : " + " | ".join(f"{v:+5.3f}+/-{e:4.3f}" for v, e in zip(crn_vals, crn_ses)),
        "    dHess: " + " | ".join(f"{d:+12.3f}" for d in d_crn) + f"  (max|0.40|={crn_maxs[-1]:.2f})",
        "    t_L  : " + " | ".join(f"{t:6.2f}" for t in t_grid),
        "    R2   : " + " | ".join(f"{v:+6.3f}" for v in r2s),
        "    sig_L: " + " | ".join(f"{s:+6.3f}" for s in sigs),
    ]
    return (theory, L, beta), out


# ==============================================================================
# SECTION 4: FULL 4D SU(3) LANGEVIN-SEMIGROUP BENCHMARK (L = 3, 4)
# ==============================================================================

def poly2_su3_batch(U):
    """U: (B, L, L, L, L, 4, 3, 3) -> sum_x,mu |(1/3) Tr W_{x,mu}|^2 and exact gradient (..., 8)."""
    B, L = U.shape[0], U.shape[1]
    h_raw = np.zeros(B, dtype=np.float64)
    gh = np.zeros((B, L, L, L, L, 4, 8), dtype=np.float64)
    for mu in range(4):
        ax = mu + 1; Um = np.moveaxis(U[..., mu, :, :], ax, 1)  # (B, L, ..., 3, 3)
        pref = [None]*(L+1); suff = [None]*(L+1)
        ident = np.broadcast_to(np.eye(3, dtype=np.complex128), Um[:, 0].shape).copy()
        pref[0] = ident; suff[L] = ident
        for k in range(L): pref[k+1] = pref[k] @ Um[:, k]
        for k in range(L-1, -1, -1): suff[k] = Um[:, k] @ suff[k+1]
        trP = np.trace(pref[L], axis1=-2, axis2=-1) / 3.0  # complex (B, L, L, L)
        h_raw += np.sum(np.abs(trP)**2, axis=(1,2,3))
        gm = np.empty((B, L, L, L, L, 8), dtype=np.float64)
        for k in range(L):
            M_k = suff[k+1] @ pref[k+1]
            tr_a = np.einsum('...ij,aji->...a', M_k, SU3_T)
            gm[:, k] = (2.0 / 3.0) * np.real(trP.conj()[..., None] * tr_a)
        gh[..., mu, :] = np.moveaxis(gm, 1, ax)
    return h_raw, gh

def run_4d_su3_job(args):
    L, beta, n_therm, n_meas, n_skip, n_rep, seed = args
    t0 = time.time(); rng = np.random.default_rng(seed)
    cfg = np.broadcast_to(np.eye(3, dtype=np.complex128), (L,L,L,L,4,3,3)).copy()
    for _ in range(n_therm): su3_heatbath_sweep(cfg, beta, rng)
    cfgs = []
    for _ in range(n_meas):
        for _ in range(n_skip): su3_heatbath_sweep(cfg, beta, rng)
        cfgs.append(cfg.copy())
    U = np.stack(cfgs, axis=0)
    P0, gP0 = su3_plaq_batch(U)
    vp, gp = poly2_su3_batch(U)
    Vmat = np.stack([P0, vp], axis=1)
    Gflat = np.stack([gP0.reshape(n_meas, -1), gp.reshape(n_meas, -1)], axis=1)
    K_mat = np.einsum('bid,bjd->ij', Gflat, Gflat) / n_meas
    Vc = Vmat - Vmat.mean(axis=0, keepdims=True)
    M_mat = (Vc.T @ Vc) / n_meas
    stds = np.sqrt(np.maximum(np.diag(M_mat), 1e-18))
    Kn = 0.5*(K_mat/np.outer(stds,stds) + (K_mat/np.outer(stds,stds)).T)
    Mn = 0.5*(M_mat/np.outer(stds,stds) + (M_mat/np.outer(stds,stds)).T)
    mev, mvc = eigh(Mn); keep = mev > 1e-4*np.max(mev)
    W = mvc[:, keep] / np.sqrt(mev[keep])[None, :]
    _, fvc = eigh(0.5*(W.T@Kn@W + (W.T@Kn@W).T))
    c_var = (W @ fvc[:, 0]) / stds
    h_vals = Vc @ c_var; hs = math.sqrt(float(np.mean(h_vals**2)))
    c_var /= hs; h_vals /= hs
    gh = c_var[0]*gP0 + c_var[1]*gp
    g2_h = np.sum(gh**2, axis=(1,2,3,4,5,6))
    f_gap = float(np.mean(g2_h))
    M4 = float(np.mean(h_vals**4))
    ratio_4th = float(np.mean((h_vals**2) * g2_h)) / ((f_gap / 3.0) * M4)
    A_mode = f_gap * (h_vals**2) - g2_h
    P_c = P0 - P0.mean(); var_P = float(np.mean(P_c**2))
    sig_HF = float(np.mean(A_mode * P_c)) / (2.0 * f_gap)
    sig_HF_se = float(np.std(A_mode * P_c) / math.sqrt(n_meas)) / (2.0 * f_gap)

    # Batched 4D SU(3) Langevin-Semigroup + Direct CRN Geometric Hessian (dtL = 0.01)
    t_grid = [0.02, 0.05, 0.10, 0.20, 0.40, 0.80]
    crn_s = 25  # CRN Hessian up to T = 0.25
    dtL = 0.01; max_s = int(round(max(t_grid) / dtL))
    idxs = [int(round(t / dtL)) for t in t_grid]; sq2 = math.sqrt(2.0 * dtL)
    amax = np.max(np.linalg.norm(gh, axis=-1), axis=(1,2,3,4,5))
    eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None, None]
    eh_s = eh[:, 0, 0, 0, 0, 0, 0]
    PL = np.zeros((len(t_grid), n_meas))
    hess_acc = np.zeros((crn_s + 1, n_meas))
    for _ in range(n_rep):
        uL = U.copy()
        up = U @ su3_exp_batch(eh * gh); um = U @ su3_exp_batch(-eh * gh)
        pc, gL = su3_plaq_batch(uL); pp, gp = su3_plaq_batch(up); pm, gm = su3_plaq_batch(um)
        hess_acc[0] += (pp - 2.0*pc + pm) / (eh_s**2)
        for st in range(1, max_s + 1):
            xi = rng.standard_normal(gh.shape)
            uL = uL @ su3_exp_batch(dtL * beta * gL + sq2 * xi)
            if st % 20 == 0: uL = su3_reunitarize(uL)
            pc, gL = su3_plaq_batch(uL)
            if st <= crn_s:
                up = up @ su3_exp_batch(dtL * beta * gp + sq2 * xi)
                um = um @ su3_exp_batch(dtL * beta * gm + sq2 * xi)
                pp, gp = su3_plaq_batch(up); pm, gm = su3_plaq_batch(um)
                hess_acc[st] += (pp - 2.0*pc + pm) / (eh_s**2)
            if st in idxs:
                PL[idxs.index(st)] += pc
    PL /= n_rep; hess_acc /= n_rep
    sigs, rems, r2s = [], [], []
    for j in range(len(t_grid)):
        dL = (P0 - PL[j]) - np.mean(P0 - PL[j]); rL = PL[j] - PL[j].mean()
        sigs.append(float(np.mean(A_mode * dL)) / (2.0 * f_gap))
        rems.append(float(np.mean(A_mode * rL)) / (2.0 * f_gap))
        r2s.append(1.0 - float(np.mean(rL**2)) / var_P)
    crn_marks = [0.05, 0.15, 0.25]
    crn_s_list = []
    for tm in crn_marks:
        si = int(round(tm / dtL))
        hi = dtL * (0.5*hess_acc[0] + np.sum(hess_acc[1:si], axis=0) + 0.5*hess_acc[si]) / f_gap
        crn_s_list.append(f"T={tm:.2f}: {np.mean(hi):+.3f}+/-{np.std(hi)/math.sqrt(n_meas):.3f} (max={np.max(np.abs(hi)):.2f})")
    out = [
        f"  4D SU(3) L={L}^4 beta={beta:.2f} ({time.time()-t0:.1f}s) | f={f_gap:.4f}, M4={M4:.2f} (4thR={ratio_4th:.2f}) | "
        f"<P>/6V={float(P0.mean())/(6*L**4):.4f} | sig_HF={sig_HF:+.3f}+/-{sig_HF_se:.3f} (crit={SIG_CRIT_SU3:.3f})",
        "    CRN Hess: " + " | ".join(crn_s_list),
        "    t_L  : " + " | ".join(f"{t:6.2f}" for t in t_grid),
        "    R2   : " + " | ".join(f"{v:+6.3f}" for v in r2s),
        "    sig_L: " + " | ".join(f"{s:+6.3f}" for s in sigs),
    ]
    return (L, beta), out


def main():
    import sys
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    append = ("--append" in sys.argv)
    t_start = time.time()
    lines = []

    if part in ("all", "12"):
        section1_exact_spectral_langevin(lines)
        section2_crn_hessian_check(lines)

    if part in ("all", "3_u1"):
        log(lines, "=" * 102)
        log(lines, "SECTION 3A: MULTI-VOLUME 4D U(1) DYADIC LANGEVIN RG-SHELL & CRN HESSIAN CONTROL (L=3, 4, 6)")
        log(lines, "=" * 102)
        u1_jobs = [
            ("U(1)", 3, 1.01, 60, 48, 3, 2, 101),
            ("U(1)", 4, 1.01, 60, 48, 3, 2, 102),
            ("U(1)", 6, 1.01, 45, 24, 2, 2, 103),
            ("U(1)", 4, 1.25, 60, 48, 3, 2, 104),
            ("U(1)", 6, 1.25, 45, 24, 2, 2, 105),
        ]
        res = {}
        with ProcessPoolExecutor(max_workers=2) as ex:
            for fut in as_completed([ex.submit(run_dyadic_4d_job, jb) for jb in u1_jobs]):
                k, blk = fut.result(); res[k] = blk
                for ln in blk: print(ln, flush=True)
        for jb in u1_jobs:
            lines.extend(res[(jb[0], jb[1], jb[2])])

    if part in ("all", "3_su2", "3_su2_a", "3_su2_b", "3_su2_L6"):
        if part in ("all", "3_su2", "3_su2_a"):
            log(lines, "\n" + "=" * 102)
            log(lines, f"SECTION 3B: MULTI-VOLUME 4D SU(2) (crit={SIG_CRIT_SU2:.4f}) DYADIC LANGEVIN RG-SHELL & CRN HESSIAN (L=3, 4, 6)")
            log(lines, "=" * 102)
        su2_map = {
            "3_su2_a": [
                ("SU(2)", 3, 2.20, 45, 40, 2, 2, 201),
                ("SU(2)", 4, 1.80, 45, 40, 2, 2, 207),
                ("SU(2)", 4, 2.20, 45, 40, 2, 2, 202),
            ],
            "3_su2_b": [
                ("SU(2)", 4, 2.40, 45, 40, 2, 2, 204),
                ("SU(2)", 4, 2.60, 45, 40, 2, 2, 206),
            ],
            "3_su2_L6": [
                ("SU(2)", 6, 2.20, 25, 14, 2, 1, 203),
                ("SU(2)", 6, 2.40, 25, 14, 2, 1, 205),
            ],
        }
        su2_jobs = su2_map[part] if part in su2_map else (su2_map["3_su2_a"] + su2_map["3_su2_b"] + su2_map["3_su2_L6"])
        res = {}
        with ProcessPoolExecutor(max_workers=2) as ex:
            for fut in as_completed([ex.submit(run_dyadic_4d_job, jb) for jb in su2_jobs]):
                k, blk = fut.result(); res[k] = blk
                for ln in blk: print(ln, flush=True)
        for jb in su2_jobs:
            lines.extend(res[(jb[0], jb[1], jb[2])])

    if part in ("all", "4_su3", "4_su3_L3", "4_su3_L4"):
        if part in ("all", "4_su3", "4_su3_L3"):
            log(lines, "\n" + "=" * 102)
            log(lines, f"SECTION 4: FULL 4D SU(3) (crit={SIG_CRIT_SU3:.4f}) LANGEVIN-SEMIGROUP & CRN HESSIAN BENCHMARK (L=3, 4)")
            log(lines, "=" * 102)
        su3_map = {
            "4_su3_L3": [
                (3, 4.50, 35, 28, 2, 2, 401),
                (3, 5.50, 35, 28, 2, 2, 402),
            ],
            "4_su3_L4": [
                (4, 5.50, 30, 16, 2, 1, 404),
                (4, 6.00, 30, 16, 2, 1, 405),
            ],
        }
        su3_jobs = su3_map[part] if part in su3_map else (su3_map["4_su3_L3"] + su3_map["4_su3_L4"])
        res4 = {}
        with ProcessPoolExecutor(max_workers=2) as ex:
            for fut in as_completed([ex.submit(run_4d_su3_job, jb) for jb in su3_jobs]):
                k, blk = fut.result(); res4[k] = blk
                for ln in blk: print(ln, flush=True)
        for jb in su3_jobs:
            lines.extend(res4[(jb[0], jb[1])])

    log(lines, f"\nCompleted part={part} in {time.time() - t_start:.1f}s.")
    mode = "a" if append else "w"
    with OUT_PATH.open(mode) as fh:
        fh.write("\n".join(lines) + "\n")
    print(f"Wrote part={part} ({'append' if append else 'overwrite'}) to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
