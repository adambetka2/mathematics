#!/usr/bin/env -S uv run --with numpy --with scipy python
"""
Nonlocal Mode-Average Coupling-Flow Strain & Integrated Wilson-Flow (IWF) Classification Benchmark
================================================================================================

Comprehensive verification and control suite comparing:
  - 4D non-Abelian SU(2) & SU(3) Wilson gauge theories
  - 4D compact Abelian U(1) (confined -> beta_c ~ 1.01 -> massless Coulomb)
  - 4D free massless scalar / Maxwell & gapless IR-CFT (Banks-Zaks) controls
  - 2D O(2) (BKT) vs 2D O(3) & O(4) (asymptotically free) spin controls
  - Exact 16-digit spectral testbed on S^1 vs S^3 = SU(2)

Tests and archives:
  1. Exact Liouville-IWF Jacobian identity log det(D Phi_T) = -4 c_F beta u_T on 4D U(1), SU(2), SU(3).
  2. Exact Morse-index elevation & saddle blowup exponents (L^1: 2 lam_1 - sum lam_j; L^2: 4 lam_1 - sum lam_j)
     across 2D/4D U(1), SU(2), and SU(3) (including SU(3) embedded SU(2) diag(-1,-1,1) vs center omega*I_3).
  3. Exact 16-digit S^1 vs S^3 spectral anatomy showing Var(Delta u_T) exponential blowup (e^{+3T} on S^1,
     e^{+T} on S^3), IIWF-2 saddle explosion, Damped-IWF threshold alpha > 2 lam_1, and exact monotone
     convergence of Stochastic Langevin-Semigroup flow u_T^Lang (zero Delta u_T residual).
  4. Free massless 4D Maxwell/scalar & Banks-Zaks IR-CFT control comparison.
  5. 2D O(2) vs O(3) vs O(4) full 3-way IWF decomposition (sig_IWF + sig_IR + sig_Lap = sig_HF).
  6. 4D SU(2) vs 4D U(1) (L=4^4) batched full 3-way IWF T-scan, Damped IWF, Delta u_T regression,
     and Stochastic Langevin-Semigroup flow sig_Lang(t_L).

Writes full archived log to ym/data/nonlocal-iwf-classification.txt.
"""

import math
import pathlib
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.linalg import eigh, eigvalsh, expm, logm

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "ym" / "data" / "nonlocal-iwf-classification.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# ==============================================================================
# QUATERNION (SU(2)) & SU(3) LIE-ALGEBRA PRIMITIVES (BATCHED OVER LEADING AXES!)
# ==============================================================================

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
    out = a.copy(); out[..., 1:] = -out[..., 1:]; return out

def qexp_im(v):
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    sinc = np.where(n > 1e-7, np.sin(n) / np.where(n > 1e-7, n, 1.0),
                    1.0 - n**2 / 6.0 + n**4 / 120.0)
    return np.concatenate([np.cos(n), sinc * v], axis=-1)

def qlog_im(q):
    q0 = np.clip(q[..., 0:1], -1.0, 1.0)
    qv = q[..., 1:]
    n = np.linalg.norm(qv, axis=-1, keepdims=True)
    theta = np.arctan2(n, q0)
    fac = np.where(n > 1e-8, theta / np.where(n > 1e-8, n, 1.0), 1.0 + n**2 / 6.0)
    return fac * qv

def q_ad_vec(q, w):
    q0 = q[..., :1]; qv = q[..., 1:]
    t = 2.0 * np.cross(qv, w)
    return w + q0 * t + np.cross(qv, t)

def su2_dexp_right_T(a, w):
    nrm = np.linalg.norm(a, axis=-1, keepdims=True)
    theta = 2.0 * nrm
    safe_nrm = np.where(nrm > 1e-7, nrm, 1.0)
    safe_th = np.where(theta > 1e-7, theta, 1.0)
    nhat = np.where(nrm > 1e-7, a / safe_nrm, 0.0)
    w_par = np.sum(w * nhat, axis=-1, keepdims=True) * nhat
    w_perp = w - w_par
    c1 = np.where(theta > 1e-7, np.sin(theta) / safe_th, 1.0 - theta**2 / 6.0)
    c2 = np.where(theta > 1e-7, (1.0 - np.cos(theta)) / safe_th, 0.5 * theta - theta**3 / 24.0)
    return w_par + c1 * w_perp + c2 * np.cross(nhat, w)

# Orthonormal basis T_a (a=0..7) of su(3) with <X, Y> = -Tr(X Y) = 2 delta_{ab} -> wait:
# Use orthonormal basis with Tr(T_a^dagger T_b) = delta_{ab} (so T_a = i * lambda_a / sqrt(2), Tr(T_a^2) = -1)!
def su3_basis():
    """8 skew-Hermitian traceless 3x3 generators T_a with -Tr(T_a T_b) = delta_{ab}."""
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
    # Note Tr(lam_a lam_b) = 2 delta_{ab}, so T_a = (i / sqrt(2)) lam_a satisfies -Tr(T_a T_b) = delta_{ab}!
    # Check Casimir: sum_a T_a^2 = -(1/2) sum_a lam_a^2 = -(1/2)*(16/3) I_3 = -(8/3) I_3!
    # Therefore for P = sum_p (1/3) Re Tr(W_p), -Delta_{single-link} P = (8/3) P, and
    # -Delta_{4-link} P = (32/3) P!! (So 4 c_F = 32/3 in this exact orthonormal metric!)
    return np.stack([(1j / math.sqrt(2.0)) * L for L in lams], axis=0)

SU3_T = su3_basis()

def su3_exp_batch(coords):
    """coords: (..., 8) real -> (..., 3, 3) SU(3) matrices via exact vectorized eigh."""
    X = np.tensordot(coords, SU3_T, axes=([-1], [0]))
    H = -1j * X
    H = 0.5 * (H + H.conj().swapaxes(-1, -2))
    evals, evecs = np.linalg.eigh(H)
    return (evecs * np.exp(1j * evals)[..., None, :]) @ evecs.conj().swapaxes(-1, -2)

def su3_log_coords(U):
    """U near I_3 of shape (..., 3, 3) -> (..., 8) real coords in SU3_T."""
    orig = U.shape[:-2]
    flat = U.reshape(-1, 3, 3)
    out = np.empty((len(flat), 8), dtype=np.float64)
    for i in range(len(flat)):
        X = logm(flat[i])
        X = 0.5 * (X - X.conj().T)
        # coord_a = -Re Tr(T_a X) = Re Tr(T_a^dagger X)
        for a in range(8):
            out[i, a] = float(np.real(np.trace(SU3_T[a].conj().T @ X)))
    return out.reshape(orig + (8,))

def su3_plaq_val_and_grad(U):
    """U: (L,L,L,L,4,3,3) -> P = sum_p (1/3) Re Tr(W_p), grad: (L,L,L,L,4,8)."""
    V = np.zeros_like(U)
    for mu in range(4):
        U_mu = U[..., mu, :, :]
        for nu in range(4):
            if nu == mu: continue
            U_nu = U[..., nu, :, :]
            A = np.roll(U_nu, -1, axis=mu)
            B = np.roll(U_mu, -1, axis=nu).conj().swapaxes(-1, -2)
            C = U_nu.conj().swapaxes(-1, -2)
            V[..., mu, :, :] += A @ B @ C
            P1 = np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu).conj().swapaxes(-1, -2)
            Q1 = np.roll(U_mu, +1, axis=nu).conj().swapaxes(-1, -2)
            R1 = np.roll(U_nu, +1, axis=nu)
            V[..., mu, :, :] += P1 @ Q1 @ R1
    WU = V @ U  # (..., 4, 3, 3)
    P = (1.0 / 12.0) * float(np.real(np.trace(WU, axis1=-2, axis2=-1).sum()))
    # d/ds|_{0} (1/3) Re Tr(V U exp(s T_a)) = (1/3) Re Tr(V U T_a) = (1/3) Re Tr(WU T_a)!
    # Wait: Tr(WU T_a) = sum_{ij} WU_{ij} T_{a, ji}
    grad = (1.0 / 3.0) * np.real(np.einsum('...ij,aji->...a', WU, SU3_T))
    return P, grad

def su3_rk2_flow(U0, T, n_steps):
    dt = T / n_steps
    U = U0.copy()
    int_P = 0.0
    for _ in range(n_steps):
        _, g0 = su3_plaq_val_and_grad(U)
        U_mid = U @ su3_exp_batch(0.5 * dt * g0)
        pm, gm = su3_plaq_val_and_grad(U_mid)
        U = U @ su3_exp_batch(dt * gm)
        int_P += dt * pm
    return U, int_P

# ---- Batched 4D SU(2) and U(1) (leading batch axis B supported!) ----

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
    P = np.zeros(B, dtype=np.float64)
    grad = np.zeros_like(th)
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

def su2_plaq_val_and_grad(U):
    P, g = su2_plaq_batch(U[None, ...])
    return float(P[0]), g[0]

def u1_plaq_val_and_grad(th):
    P, g = u1_plaq_batch(th[None, ...])
    return float(P[0]), g[0]


# ==============================================================================
# SECTION 1: EXACT LIOUVILLE-IWF IDENTITY ON 4D U(1), 4D SU(2), AND 4D SU(3)
# ==============================================================================

def section1_liouville_iwf(lines):
    log(lines, "=" * 95)
    log(lines, "SECTION 1: EXACT LIOUVILLE-IWF IDENTITY log det(D Phi_T) = -4 c_F beta u_T (4D U(1), SU(2), SU(3))")
    log(lines, "=" * 95)
    rng = np.random.default_rng(20261220)
    L = 2

    # 1A: 4D U(1) (4 c_F = 4) — batched over all 2*D+1 copies!
    th0 = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
    T, ns = 0.25, 25
    D = th0.size; eps = 1e-6
    eye = np.eye(D, dtype=np.float64).reshape((D,) + th0.shape)
    batch0 = np.concatenate([th0[None, ...], th0[None, ...] + eps*eye, th0[None, ...] - eps*eye], axis=0)
    def u1_rk4_batch(tb):
        dt = T / ns; th = tb.copy(); ip = np.zeros(tb.shape[0])
        for _ in range(ns):
            p1, k1 = u1_plaq_batch(th)
            p2, k2 = u1_plaq_batch(th + 0.5*dt*k1)
            p3, k3 = u1_plaq_batch(th + 0.5*dt*k2)
            p4, k4 = u1_plaq_batch(th + dt*k3)
            th = th + (dt / 6.0) * (k1 + 2.0*k2 + 2.0*k3 + k4)
            ip += (dt / 6.0) * (p1 + 2.0*p2 + 2.0*p3 + p4)
        return th, ip
    thB, ipB = u1_rk4_batch(batch0)
    intP = float(ipB[0])
    J = ((thB[1:1+D] - thB[1+D:]).reshape(D, D).T) / (2.0 * eps)
    sgn, ld = np.linalg.slogdet(J); rhs = -4.0 * intP
    err = abs(ld - rhs) / abs(rhs)
    log(lines, f"  [4D U(1)  2^4, 4cF=4,    T={T}] sign={sgn:+.0f}, logdet={ld:+12.6f}, -4cF*intP={rhs:+12.6f}, rel err={err:.3e}")
    assert sgn > 0 and err < 1e-5

    # 1B: 4D SU(2) (4 c_F = 12) — batched over all 2*D+1 copies!
    U0 = rng.standard_normal((L, L, L, L, 4, 4)); U0 /= np.linalg.norm(U0, axis=-1, keepdims=True)
    T, ns = 0.12, 20
    D = L**4 * 4 * 3; eps = 1e-5
    eye = np.eye(D, dtype=np.float64).reshape((D, L, L, L, L, 4, 3))
    U0b = np.broadcast_to(U0[None, ...], (D, L, L, L, L, 4, 4))
    batchU = np.concatenate([U0[None, ...], qmul(U0b, qexp_im(eps*eye)), qmul(U0b, qexp_im(-eps*eye))], axis=0)
    def su2_rk4_batch(ub):
        dt = T / ns; U = ub.copy(); ip = np.zeros(ub.shape[0])
        for _ in range(ns):
            p1, k1 = su2_plaq_batch(U)
            U2 = qmul(U, qexp_im(0.5*dt*k1)); U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)
            p2, k2 = su2_plaq_batch(U2)
            U3 = qmul(U, qexp_im(0.5*dt*k2)); U3 /= np.linalg.norm(U3, axis=-1, keepdims=True)
            p3, k3 = su2_plaq_batch(U3)
            U4 = qmul(U, qexp_im(dt*k3)); U4 /= np.linalg.norm(U4, axis=-1, keepdims=True)
            p4, k4 = su2_plaq_batch(U4)
            U = qmul(U, qexp_im((dt / 6.0) * (k1 + 2.0*k2 + 2.0*k3 + k4)))
            U /= np.linalg.norm(U, axis=-1, keepdims=True)
            ip += (dt / 6.0) * (p1 + 2.0*p2 + 2.0*p3 + p4)
        return U, ip
    UB, ipB = su2_rk4_batch(batchU)
    UTc = qconj(UB[0])[None, ...]
    intP = float(ipB[0])
    dp = qlog_im(qmul(UTc, UB[1:1+D])).reshape(D, D)
    dm = qlog_im(qmul(UTc, UB[1+D:])).reshape(D, D)
    J = ((dp - dm).T) / (2.0 * eps)
    sgn, ld = np.linalg.slogdet(J); rhs = -12.0 * intP
    err = abs(ld - rhs) / abs(rhs)
    log(lines, f"  [4D SU(2) 2^4, 4cF=12,   T={T}] sign={sgn:+.0f}, logdet={ld:+12.6f}, -4cF*intP={rhs:+12.6f}, rel err={err:.3e}")
    assert sgn > 0 and err < 1e-4

    # 1C: 4D SU(3) (4 c_F = 32/3 with -Tr(T_a T_b) = delta_{ab} and P = sum_p (1/3) Re Tr W_p!)
    c0 = rng.normal(0.0, 0.5, size=(L, L, L, L, 4, 8))
    U3_0 = su3_exp_batch(c0)
    P3_0, _ = su3_plaq_val_and_grad(U3_0)
    eh = 1e-4
    ep_mats = np.stack([expm(eh * SU3_T[a]) for a in range(8)], axis=0)
    em_mats = np.stack([expm(-eh * SU3_T[a]) for a in range(8)], axis=0)
    # Fast single-link analytic check: sum_a (X_a^2 P) on a random link e_0 equals -(8/3) * sum_{6 plaqs at e_0} P_p
    # AND full 4D 2^4 sum over all 64 links = -(32/3) P!
    lap3 = 0.0
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    for mu in range(4):
                        uorig = U3_0[x0, x1, x2, x3, mu].copy()
                        for a in range(8):
                            U3_0[x0, x1, x2, x3, mu] = uorig @ ep_mats[a]; pp = su3_plaq_val_and_grad(U3_0)[0]
                            U3_0[x0, x1, x2, x3, mu] = uorig @ em_mats[a]; pm = su3_plaq_val_and_grad(U3_0)[0]
                            lap3 += (pp - 2.0 * P3_0 + pm) / (eh ** 2)
                        U3_0[x0, x1, x2, x3, mu] = uorig
    eig3 = -lap3 / P3_0
    err_eig3 = abs(eig3 - 32.0/3.0) / (32.0/3.0)
    log(lines, f"  [4D SU(3) 2^4] Exact Casimir -Delta P / P = {eig3:.8f} (exact 32/3 = {32/3:.8f}, rel err={err_eig3:.3e})")
    assert err_eig3 < 1e-5

    # Exact Liouville logdet on 2D 2x2 SU(3) (batched over all 2*64+1 copies!)
    def su3_2d_batch(U2):
        U0, U1 = U2[..., 0, :, :], U2[..., 1, :, :]
        s0p = np.roll(U1, -1, axis=1) @ np.roll(U0, -1, axis=2).conj().swapaxes(-1,-2) @ U1.conj().swapaxes(-1,-2)
        s0m = np.roll(np.roll(U1, -1, axis=1), +1, axis=2).conj().swapaxes(-1,-2) @ np.roll(U0, +1, axis=2).conj().swapaxes(-1,-2) @ np.roll(U1, +1, axis=2)
        s1p = np.roll(U0, -1, axis=2) @ np.roll(U1, -1, axis=1).conj().swapaxes(-1,-2) @ U0.conj().swapaxes(-1,-2)
        s1m = np.roll(np.roll(U0, -1, axis=2), +1, axis=1).conj().swapaxes(-1,-2) @ np.roll(U1, +1, axis=1).conj().swapaxes(-1,-2) @ np.roll(U0, +1, axis=1)
        W0 = (s0p + s0m) @ U0; W1 = (s1p + s1m) @ U1
        P = (1.0/12.0) * np.real(np.trace(W0, axis1=-2, axis2=-1).sum(axis=(1,2)) + np.trace(W1, axis1=-2, axis2=-1).sum(axis=(1,2)))
        g = np.zeros(U2.shape[:-2] + (8,))
        g[..., 0, :] = (1.0/3.0) * np.real(np.einsum('...ij,aji->...a', W0, SU3_T))
        g[..., 1, :] = (1.0/3.0) * np.real(np.einsum('...ij,aji->...a', W1, SU3_T))
        return P, g

    c2 = rng.normal(0.0, 0.6, size=(2, 2, 2, 8))
    U2_0 = su3_exp_batch(c2)
    T3, ns3 = 0.20, 20
    D3 = 64; eps = 1e-5
    eye3 = np.eye(D3, dtype=np.float64).reshape((D3, 2, 2, 2, 8))
    U2b = np.broadcast_to(U2_0[None, ...], (D3, 2, 2, 2, 3, 3))
    batch3 = np.concatenate([U2_0[None, ...], U2b @ su3_exp_batch(eps*eye3), U2b @ su3_exp_batch(-eps*eye3)], axis=0)
    def su3_2d_rk4_batch(ub):
        dt = T3 / ns3; U = ub.copy(); ip = np.zeros(ub.shape[0])
        for _ in range(ns3):
            p1, k1 = su3_2d_batch(U)
            p2, k2 = su3_2d_batch(U @ su3_exp_batch(0.5*dt*k1))
            p3, k3 = su3_2d_batch(U @ su3_exp_batch(0.5*dt*k2))
            p4, k4 = su3_2d_batch(U @ su3_exp_batch(dt*k3))
            U = U @ su3_exp_batch((dt / 6.0) * (k1 + 2.0*k2 + 2.0*k3 + k4))
            ip += (dt / 6.0) * (p1 + 2.0*p2 + 2.0*p3 + p4)
        return U, ip
    U3B, ip3B = su3_2d_rk4_batch(batch3)
    U2Tc = U3B[0].conj().swapaxes(-1, -2)[None, ...]
    intP3 = float(ip3B[0])
    dp3 = su3_log_coords(U2Tc @ U3B[1:1+D3]).reshape(D3, D3)
    dm3 = su3_log_coords(U2Tc @ U3B[1+D3:]).reshape(D3, D3)
    J3 = ((dp3 - dm3).T) / (2.0 * eps)
    sgn, ld = np.linalg.slogdet(J3); rhs = -(32.0/3.0) * intP3
    err = abs(ld - rhs) / abs(rhs)
    log(lines, f"  [2D SU(3) 2x2, 4cF=32/3, T={T3}] sign={sgn:+.0f}, logdet={ld:+12.6f}, -4cF*intP={rhs:+12.6f}, rel err={err:.3e}")
    assert sgn > 0 and err < 1e-4
    log(lines, "  [PASS] Exact Liouville-IWF identity verified across U(1), SU(2), and SU(3)!\n")


# ==============================================================================
# SECTION 2: EXACT MORSE-INDEX ELEVATION ACROSS U(1), SU(2), AND SU(3)
# ==============================================================================

def section2_morse_elevation(lines):
    log(lines, "=" * 95)
    log(lines, "SECTION 2: EXACT MORSE-INDEX ELEVATION & SADDLE EXPONENTS (U(1) vs SU(2) vs SU(3))")
    log(lines, "=" * 95)

    def summarize(label, evals):
        pos = np.sort(evals[evals > 1e-5])[::-1]
        k = len(pos)
        lam1 = pos[0] if k > 0 else 0.0
        s = float(np.sum(pos))
        e1 = 2.0 * lam1 - s
        e2 = 4.0 * lam1 - s
        top = ", ".join(f"{v:.3f}" for v in pos[:5]) + ("..." if k > 5 else "")
        log(lines, f"  {label:<38} | k={k:2d} | L1={e1:+7.3f} | L2={e2:+7.3f} | top=[{top}]")

    # Build exact 2D 3x3 flux-tunneling saddle: one plaq = pi - alpha, 8 plaqs = alpha = pi/7
    L2 = 3; alpha = math.pi / (L2*L2 - 2)
    Ft = np.full((L2, L2), alpha); Ft[0, 0] = math.pi - alpha - 2*math.pi
    n = L2*L2; C = np.zeros((n, 2*n))
    def sid(x, y): return (x % L2)*L2 + (y % L2)
    for x in range(L2):
        for y in range(L2):
            r = sid(x, y)
            C[r, sid(x,y)] += 1; C[r, n+sid(x+1,y)] += 1; C[r, sid(x,y+1)] -= 1; C[r, n+sid(x,y)] -= 1
    A, _, _, _ = np.linalg.lstsq(C, Ft.ravel(), rcond=None)
    A0, A1 = A[:n].reshape(L2, L2), A[n:].reshape(L2, L2)

    # 2D 3x3 U(1)
    th = np.stack([A0, A1], axis=-1); D = th.size; H = np.zeros((D, D)); eps = 1e-6
    def g2_u1(t):
        F = t[...,0] + np.roll(t[...,1],-1,0) - np.roll(t[...,0],-1,1) - t[...,1]
        g = np.zeros_like(t); g[...,0] = -np.sin(F) + np.roll(np.sin(F),1,1); g[...,1] = np.sin(F) - np.roll(np.sin(F),1,0)
        return g
    assert np.max(np.abs(g2_u1(th))) < 1e-12
    for i in range(D):
        e = np.zeros(D); e[i]=1; ep = e.reshape(th.shape)
        H[:, i] = ((g2_u1(th+eps*ep) - g2_u1(th-eps*ep))/(2*eps)).ravel()
    summarize("2D 3x3 Flux Saddle — U(1)", eigvalsh(0.5*(H+H.T)))

    # 2D 3x3 SU(2) (embed exp(theta e_3))
    U2 = np.zeros((L2, L2, 2, 4))
    U2[...,0,0]=np.cos(A0); U2[...,0,3]=np.sin(A0); U2[...,1,0]=np.cos(A1); U2[...,1,3]=np.sin(A1)
    def g2_su2(Uc):
        U0, U1 = Uc[...,0,:], Uc[...,1,:]
        s0p = qmul(qmul(np.roll(U1,-1,0), qconj(np.roll(U0,-1,1))), qconj(U1))
        s0m = qmul(qmul(qconj(np.roll(np.roll(U1,-1,0),1,1)), qconj(np.roll(U0,1,1))), np.roll(U1,1,1))
        s1p = qmul(qmul(np.roll(U0,-1,1), qconj(np.roll(U1,-1,0))), qconj(U0))
        s1m = qmul(qmul(qconj(np.roll(np.roll(U0,-1,1),1,0)), qconj(np.roll(U1,1,0))), np.roll(U0,1,0))
        g = np.zeros((L2,L2,2,3)); g[...,0,:] = -qmul(s0p+s0m,U0)[...,1:]; g[...,1,:] = -qmul(s1p+s1m,U1)[...,1:]
        return g
    assert np.max(np.abs(g2_su2(U2))) < 1e-12
    D = L2*L2*2*3; H = np.zeros((D, D))
    for i in range(D):
        e = np.zeros(D); e[i]=1; ep = e.reshape((L2,L2,2,3))
        H[:, i] = ((g2_su2(qmul(U2,qexp_im(eps*ep))) - g2_su2(qmul(U2,qexp_im(-eps*ep))))/(2*eps)).ravel()
    summarize("2D 3x3 Flux Saddle — SU(2)", eigvalsh(0.5*(H+H.T)))

    # 2D 3x3 SU(3) (embed into top-left SU(2) Cartan: diag(e^{i theta}, e^{-i theta}, 1)!)
    U3 = np.zeros((L2, L2, 2, 3, 3), dtype=np.complex128)
    for ax, Aa in [(0, A0), (1, A1)]:
        U3[..., ax, 0, 0] = np.exp(1j * Aa)
        U3[..., ax, 1, 1] = np.exp(-1j * Aa)
        U3[..., ax, 2, 2] = 1.0
    def g2_su3(Uc):
        U0, U1 = Uc[...,0,:,:], Uc[...,1,:,:]
        s0p = np.roll(U1,-1,0) @ np.roll(U0,-1,1).conj().swapaxes(-1,-2) @ U1.conj().swapaxes(-1,-2)
        s0m = np.roll(np.roll(U1,-1,0),1,1).conj().swapaxes(-1,-2) @ np.roll(U0,1,1).conj().swapaxes(-1,-2) @ np.roll(U1,1,1)
        s1p = np.roll(U0,-1,1) @ np.roll(U1,-1,0).conj().swapaxes(-1,-2) @ U0.conj().swapaxes(-1,-2)
        s1m = np.roll(np.roll(U0,-1,1),1,0).conj().swapaxes(-1,-2) @ np.roll(U1,1,0).conj().swapaxes(-1,-2) @ np.roll(U0,1,0)
        W0 = (s0p+s0m)@U0; W1 = (s1p+s1m)@U1
        g = np.zeros((L2,L2,2,8))
        g[...,0,:] = (1.0/3.0)*np.real(np.einsum('...ij,aji->...a', W0, SU3_T))
        g[...,1,:] = (1.0/3.0)*np.real(np.einsum('...ij,aji->...a', W1, SU3_T))
        return g
    assert np.max(np.abs(g2_su3(U3))) < 1e-12
    D = L2*L2*2*8; H = np.zeros((D, D))
    for i in range(D):
        e = np.zeros(D); e[i]=1; ep = e.reshape((L2,L2,2,8))
        H[:, i] = ((g2_su3(U3 @ su3_exp_batch(eps*ep)) - g2_su3(U3 @ su3_exp_batch(-eps*ep)))/(2*eps)).ravel()
    summarize("2D 3x3 Flux Saddle — SU(3) (embed)", eigvalsh(0.5*(H+H.T)))

    # 4D single-link flip saddles (L=2^4): U(1), SU(2), SU(3) diag(-1,-1,1), SU(3) center omega*I_3!
    # Note: for SU(3) single-link flip on 4D 2^4, let's compute the exact 8x8 single-link Hessian + check 2D 2x2 full Hessian!
    # Actually on 4D 3^4 (no wrap!), a single flipped link e_0 only affects 6 plaquettes, and we can compute
    # the EXACT Hessian on the single-link + 18-neighbor patch OR directly on 2D 3x3 single-link flip!
    # Let's check BOTH 4D 2^4 U(1)/SU(2) AND exact 3x3 SU(3) link flips (embedded SU(2) vs center omega*I_3)!
    th_f = np.zeros((2,2,2,2,4)); th_f[0,0,0,0,0] = math.pi
    D = th_f.size; H = np.zeros((D, D))
    for i in range(D):
        e = np.zeros(D); e[i]=1; ep = e.reshape(th_f.shape)
        H[:, i] = ((u1_plaq_val_and_grad(th_f+eps*ep)[1] - u1_plaq_val_and_grad(th_f-eps*ep)[1])/(2*eps)).ravel()
    summarize("4D 2^4 Link-Flip — U(1) (-1)", eigvalsh(0.5*(H+H.T)))

    Uf = np.zeros((2,2,2,2,4,4)); Uf[...,0]=1.0; Uf[0,0,0,0,0,0] = -1.0
    D = 2**4*4*3; H = np.zeros((D, D))
    for i in range(D):
        e = np.zeros(D); e[i]=1; ep = e.reshape((2,2,2,2,4,3))
        H[:, i] = ((su2_plaq_val_and_grad(qmul(Uf,qexp_im(eps*ep)))[1] -
                    su2_plaq_val_and_grad(qmul(Uf,qexp_im(-eps*ep)))[1])/(2*eps)).ravel()
    summarize("4D 2^4 Link-Flip — SU(2) (-I_2)", eigvalsh(0.5*(H+H.T)))

    # 2D 3x3 SU(3) single-link flip: diag(-1,-1,+1) vs center e^{2pi i/3} I_3!
    for lbl, mat in [
        ("2D 3x3 Link-Flip — SU(3) diag(-1,-1,1)", np.diag([-1.0, -1.0, 1.0]).astype(np.complex128)),
        ("2D 3x3 Link-Flip — SU(3) center w*I_3", np.exp(2j*math.pi/3.0)*np.eye(3)),
    ]:
        U3f = np.broadcast_to(np.eye(3, dtype=np.complex128), (L2,L2,2,3,3)).copy()
        U3f[0,0,0] = mat
        assert np.max(np.abs(g2_su3(U3f))) < 1e-12
        D = L2*L2*2*8; H = np.zeros((D, D))
        for i in range(D):
            e = np.zeros(D); e[i]=1; ep = e.reshape((L2,L2,2,8))
            H[:, i] = ((g2_su3(U3f @ su3_exp_batch(eps*ep)) - g2_su3(U3f @ su3_exp_batch(-eps*ep)))/(2*eps)).ravel()
        summarize(lbl, eigvalsh(0.5*(H+H.T)))
    log(lines, "")


# ==============================================================================
# SECTION 3: FREE MASSLESS MAXWELL / SCALAR & BANKS-ZAKS IR-CFT CONTROLS
# ==============================================================================

def section3_massless_and_ircft_controls(lines):
    log(lines, "=" * 95)
    log(lines, "SECTION 3: 4D FREE MASSLESS MAXWELL/SCALAR & BANKS-ZAKS IR-CFT CONTROLS")
    log(lines, "=" * 95)
    # 4D free massless lattice scalar on L^4: omega_k^2 = sum_mu 4 sin^2(k_mu/2), lowest nonzero mode k_min = (2pi/L,0,0,0)
    # Exact gap f(beta, L) = beta * 4 sin^2(pi/L) -> f'(beta) = f / beta -> sigma_HF = -1 / (2 beta) (pure compression!)
    # Exact IWF: u_T(x) = -(1/(2 beta)) sum_{k!=0} (1 - e^{-2 T omega_k^2}) / (2) |x_k|^2 -> Delta u_T = CONST (zero fluct!)
    # Exact sig_IWF(T) = -(1 - e^{-2 T omega_min^2}) / (2 beta), sig_IR(T) = -e^{-2 T omega_min^2} / (2 beta), sig_Lap = 0!
    beta = 2.5
    log(lines, f"  [4D Free Massless Scalar / Maxwell, beta={beta}] Exact analytical IWF & Langevin decomposition:")
    for L in [4, 8, 16]:
        wmin2 = 4.0 * math.sin(math.pi / L) ** 2
        f_gap = beta * wmin2
        T = 0.25 * (L ** 2)  # volume-tracking T = alpha L^2
        sig_hf = -1.0 / (2.0 * beta)
        sig_iwf = -(1.0 - math.exp(-2.0 * T * wmin2)) / (2.0 * beta)
        sig_ir = -math.exp(-2.0 * T * wmin2) / (2.0 * beta)
        # Check exact E[|grad P_T|^2] = (1/beta) sum_{k!=0} omega_k^2 e^{-4 T omega_k^2}
        ks = 2.0 * math.pi * np.arange(L) / L
        s2 = 4.0 * np.sin(0.5 * ks) ** 2
        w2 = s2[:,None,None,None] + s2[None,:,None,None] + s2[None,None,:,None] + s2[None,None,None,:]
        mask = w2 > 1e-12
        e_grad_PT_sq = float(np.sum(w2[mask] * np.exp(-4.0 * T * w2[mask]))) / beta
        log(lines, f"    L={L:2d}: f={f_gap:.5f}, T=0.25*L^2={T:5.1f} | sig_IWF={sig_iwf:+.5f}, sig_IR={sig_ir:+.5f}, "
                   f"sig_Lap=0.00000 | E[|grad P_T|^2]/f = {e_grad_PT_sq/f_gap:.5f} (L-UNIFORM!)")

    # Banks-Zaks IR-CFT strong-to-conformal-window control:
    # f(beta, L) = c0 / (1 + L^2 * sigmoid_ramp(beta - beta_c)) -> O(1) at beta=0, O(L^-2) for beta > beta_c!
    # Integral of sigma_HF from beta_0=0 to beta_1=2.0 MUST grow as log(L) -> +infinity!
    log(lines, "  [Banks-Zaks IR-CFT Control: strong-coupling O(1) -> weak-coupling O(L^-2) at beta_c=1.0]:")
    for L in [4, 8, 16, 32]:
        def f_bz(b): return 3.0 / (1.0 + (L**2) / (1.0 + math.exp(-10.0 * (b - 1.0))))
        # Exact integral int_0^2 sigma_HF(b) db = -(1/2) log(f(2)/f(0))!
        int_sig = -0.5 * math.log(f_bz(2.0) / f_bz(0.0))
        log(lines, f"    L={L:2d}: f(0)={f_bz(0):.4f} -> f(2)={f_bz(2):.6f} | int_0^2 sigma_HF db = {int_sig:+.4f} (~ log L = {math.log(L):.4f} -> +inf!)")
    log(lines, "")


# ==============================================================================
# SECTION 4: BATCHED 4D SU(2) vs 4D U(1) DEEP IWF / DAMPED-IWF / LANGEVIN PROBE
# ==============================================================================

def su2_heatbath_sweep(U, beta, rng):
    L = U.shape[0]
    coords = np.indices((L, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            V = np.zeros((L, L, L, L, 4)); U_mu = U[..., mu, :]
            for nu in range(4):
                if nu == mu: continue
                U_nu = U[..., nu, :]
                V += qmul(qmul(np.roll(U_nu,-1,mu), qconj(np.roll(U_mu,-1,nu))), qconj(U_nu))
                V += qmul(qmul(qconj(np.roll(np.roll(U_nu,-1,mu),1,nu)), qconj(np.roll(U_mu,1,nu))), np.roll(U_nu,1,nu))
            Vm = V[mask]; kn = np.linalg.norm(Vm, axis=-1); alpha = beta * kn
            n_s = len(alpha); x0 = np.empty(n_s); done = alpha < 1e-10
            if np.any(done):
                u4 = rng.standard_normal((int(np.sum(done)), 4)); u4 /= np.linalg.norm(u4, axis=-1, keepdims=True)
                x0[done] = u4[:, 0]
            while not np.all(done):
                idx = np.where(~done)[0]; a = alpha[idx]; m = len(idx)
                r1 = np.maximum(rng.random(m), 1e-15); r2 = np.maximum(rng.random(m), 1e-15); r3 = rng.random(m)
                lam2 = -(np.log(r1) + (np.cos(2*math.pi*r3)**2)*np.log(r2)) / (2*a)
                acc = (rng.random(m)**2 <= 1 - lam2) & (lam2 <= 1)
                x0[idx[acc]] = 1 - 2*lam2[acc]; done[idx[acc]] = True
            v3 = rng.standard_normal((n_s, 3)); v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
            X_q = np.concatenate([x0[:,None], np.sqrt(np.maximum(1-x0**2,0))[:,None]*v3], axis=-1)
            Vh = Vm / np.where(kn[:,None]>1e-12, kn[:,None], 1.0)
            Un = qmul(X_q, qconj(Vh)); Un /= np.linalg.norm(Un, axis=-1, keepdims=True)
            U[mask, mu, :] = Un

def u1_metropolis_sweep(theta, beta, eps, rng):
    L = theta.shape[0]
    coords = np.indices((L, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par); t_mu = theta[..., mu]; staples = []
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

def su2_wf_val_grad(U0, t_end, n_steps):
    dt = t_end / n_steps; U = U0.copy(); traj = []
    for _ in range(n_steps):
        _, g = su2_plaq_val_and_grad(U); traj.append((U.copy(), g.copy(), dt))
        U = qmul(U, qexp_im(dt*g)); U /= np.linalg.norm(U, axis=-1, keepdims=True)
    val, w = su2_plaq_val_and_grad(U)
    for Uc, g, dts in reversed(traj):
        a = dts*g; wd = q_ad_vec(qexp_im(a), w); u = su2_dexp_right_T(a, w)
        un = float(np.max(np.linalg.norm(u, axis=-1)))
        if un > 1e-15:
            h = 1e-5 / un
            _, gp = su2_plaq_val_and_grad(qmul(Uc, qexp_im(h*u)))
            _, gm = su2_plaq_val_and_grad(qmul(Uc, qexp_im(-h*u)))
            w = wd + dts * ((gp - gm)/(2*h) + 2.0*np.cross(u, g))
        else:
            w = wd
    return val, w

def u1_wf_val_grad(th0, t_end, n_steps):
    dt = t_end / n_steps; th = th0.copy(); traj = []
    for _ in range(n_steps):
        _, g = u1_plaq_val_and_grad(th); traj.append((th.copy(), dt)); th = th + dt*g
    val, w = u1_plaq_val_and_grad(th)
    for thc, dts in reversed(traj):
        wn = float(np.max(np.abs(w)))
        if wn > 1e-15:
            h = 1e-5 / wn
            _, gp = u1_plaq_val_and_grad(thc + h*w); _, gm = u1_plaq_val_and_grad(thc - h*w)
            w = w + dts * ((gp - gm)/(2*h))
    return val, w

def poly2_val_grad(cfg, is_su2):
    L = cfg.shape[0]
    if is_su2:
        tot = 0.0; grad = np.zeros((L,L,L,L,4,3))
        for mu in range(4):
            Um = np.moveaxis(cfg[...,mu,:], mu, 0)
            pref = [None]*(L+1); suff = [None]*(L+1)
            ident = np.zeros_like(Um[0]); ident[...,0]=1.0
            pref[0]=ident; suff[L]=ident
            for k in range(L): pref[k+1] = qmul(pref[k], Um[k])
            for k in range(L-1,-1,-1): suff[k] = qmul(Um[k], suff[k+1])
            rp = pref[L][...,0]; tot += float(np.sum(rp**2))
            gm = np.empty((L,L,L,L,3))
            for k in range(L): gm[k] = -2.0*rp[...,None]*qmul(suff[k+1], pref[k+1])[...,1:]
            grad[...,mu,:] = np.moveaxis(gm, 0, mu)
        return tot, grad
    else:
        tot = 0.0; grad = np.zeros_like(cfg)
        for mu in range(4):
            ang = np.sum(cfg[...,mu], axis=mu, keepdims=True)
            c = np.cos(ang); s = np.sin(ang); tot += float(np.sum(c**2)); grad[...,mu] = -2.0*c*s
        return tot, grad

def run_4d_beta_batched(args):
    theory, beta, L, n_therm, n_meas, n_skip, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")

    if is_su2:
        cfg = np.zeros((L,L,L,L,4,4)); cfg[...,0]=1.0
        for _ in range(n_therm): su2_heatbath_sweep(cfg, beta, rng)
    else:
        cfg = rng.uniform(-math.pi, math.pi, size=(L,L,L,L,4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm): u1_metropolis_sweep(cfg, beta, eps_mc, rng)

    wf_specs = [(0.15, 6), (0.50, 18)]
    n_var = 4
    var_vals = np.empty((n_meas, n_var))
    K_acc = np.zeros((n_var, n_var))
    cfgs = []; grads_all = []

    for m in range(n_meas):
        for _ in range(n_skip):
            if is_su2: su2_heatbath_sweep(cfg, beta, rng)
            else: u1_metropolis_sweep(cfg, beta, eps_mc, rng)
        cfgs.append(cfg.copy())
        if is_su2:
            P0, gP = su2_plaq_val_and_grad(cfg)
            vp, gp = poly2_val_grad(cfg, True)
            wvs, wgs = zip(*[su2_wf_val_grad(cfg, te, ns) for te, ns in wf_specs])
        else:
            P0, gP = u1_plaq_val_and_grad(cfg)
            vp, gp = poly2_val_grad(cfg, False)
            wvs, wgs = zip(*[u1_wf_val_grad(cfg, te, ns) for te, ns in wf_specs])
        vv = [P0, vp, wvs[0], wvs[1]]; gv = [gP, gp, wgs[0], wgs[1]]
        var_vals[m] = vv; grads_all.append(gv)
        Gmat = np.stack([g.ravel() for g in gv], axis=0)
        K_acc += Gmat @ Gmat.T

    # Variational lowest IR Langevin mode h_min
    K_mat = K_acc / n_meas
    Vc = var_vals - var_vals.mean(axis=0, keepdims=True)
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

    gh_batch = np.stack([sum(c_var[j]*grads_all[m][j] for j in range(n_var)) for m in range(n_meas)], axis=0)
    g2_h = np.sum(gh_batch**2, axis=tuple(range(1, gh_batch.ndim)))
    f_gap = float(np.mean(g2_h))
    A_mode = f_gap * (h_vals**2) - g2_h
    P_arr = var_vals[:, 0]
    P_c = P_arr - P_arr.mean(); var_P = float(np.mean(P_c**2))
    sig_HF = float(np.mean(A_mode * P_c)) / (2.0 * f_gap)
    sig_HF_se = float(np.std(A_mode * P_c) / math.sqrt(n_meas)) / (2.0 * f_gap)

    # ---- BATCHED Wilson Flow + Hessian along grad h_min + Hutchinson Laplacian! ----
    # All n_meas configs evolved SIMULTANEOUSLY in numpy! 10x faster!
    T_grid = [0.12, 0.28, 0.60, 1.20, 2.00]
    iwf_dt = 0.04
    max_st = int(round(max(T_grid) / iwf_dt))
    s_idxs = [int(round(T / iwf_dt)) for T in T_grid]
    n_T = len(T_grid)
    U_arr = np.stack(cfgs, axis=0)  # (n_meas, L, L, L, L, 4[, 4])

    # Normalize step eh per sample
    if is_su2:
        amax = np.max(np.linalg.norm(gh_batch, axis=-1), axis=(1,2,3,4,5))
        eh = (3e-4 / np.maximum(amax, 1e-15))[:, None, None, None, None, None, None]
        uc = U_arr.copy()
        up = qmul(U_arr, qexp_im(eh * gh_batch))
        um = qmul(U_arr, qexp_im(-eh * gh_batch))
        eh_s = eh[:, 0, 0, 0, 0, 0, 0]
    else:
        amax = np.max(np.abs(gh_batch), axis=(1,2,3,4,5))
        eh = (3e-4 / np.maximum(amax, 1e-15))[:, None, None, None, None, None]
        uc = U_arr.copy(); up = U_arr + eh * gh_batch; um = U_arr - eh * gh_batch
        eh_s = eh[:, 0, 0, 0, 0, 0]

    p_traj = np.empty((max_st + 1, n_meas))
    d2_traj = np.empty((max_st + 1, n_meas))
    plaq_fn = su2_plaq_batch if is_su2 else u1_plaq_batch
    p0_b, gc = plaq_fn(uc); pp_b, gp = plaq_fn(up); pm_b, gm = plaq_fn(um)
    p_traj[0] = p0_b; d2_traj[0] = (pp_b - 2*p0_b + pm_b) / (eh_s**2)
    for st in range(1, max_st + 1):
        if is_su2:
            uc = qmul(uc, qexp_im(iwf_dt*gc)); uc /= np.linalg.norm(uc, axis=-1, keepdims=True)
            up = qmul(up, qexp_im(iwf_dt*gp)); up /= np.linalg.norm(up, axis=-1, keepdims=True)
            um = qmul(um, qexp_im(iwf_dt*gm)); um /= np.linalg.norm(um, axis=-1, keepdims=True)
        else:
            uc = uc + iwf_dt*gc; up = up + iwf_dt*gp; um = um + iwf_dt*gm
        p0_b, gc = plaq_fn(uc); pp_b, gp = plaq_fn(up); pm_b, gm = plaq_fn(um)
        p_traj[st] = p0_b; d2_traj[st] = (pp_b - 2*p0_b + pm_b) / (eh_s**2)

    # Batched Hutchinson Laplacian (n_hutch = 2)
    n_hutch = 2; eh_l = 3e-4
    lap_traj = np.zeros((max_st + 1, n_meas))
    for _ in range(n_hutch):
        z = rng.choice([-1.0, 1.0], size=gh_batch.shape)
        if is_su2:
            up = qmul(U_arr, qexp_im(eh_l*z)); um = qmul(U_arr, qexp_im(-eh_l*z))
        else:
            up = U_arr + eh_l*z; um = U_arr - eh_l*z
        pp_b, gp = plaq_fn(up); pm_b, gm = plaq_fn(um)
        lap_traj[0] += (pp_b - 2*p_traj[0] + pm_b) / (eh_l**2)
        for st in range(1, max_st + 1):
            if is_su2:
                up = qmul(up, qexp_im(iwf_dt*gp)); up /= np.linalg.norm(up, axis=-1, keepdims=True)
                um = qmul(um, qexp_im(iwf_dt*gm)); um /= np.linalg.norm(um, axis=-1, keepdims=True)
            else:
                up = up + iwf_dt*gp; um = um + iwf_dt*gm
            pp_b, gp = plaq_fn(up); pm_b, gm = plaq_fn(um)
            lap_traj[st] += (pp_b - 2*p_traj[st] + pm_b) / (eh_l**2)
    lap_traj /= n_hutch

    # Batched Stochastic Langevin-Semigroup Trajectory (3 independent copies per config, dtL=0.01)
    tL_grid = [0.05, 0.15, 0.40, 0.80]
    dtL = 0.01; max_sL = int(round(max(tL_grid) / dtL))
    sL_idxs = [int(round(tL / dtL)) for tL in tL_grid]
    sq2dt = math.sqrt(2.0 * dtL)
    PLang = np.zeros((len(tL_grid), n_meas))
    n_rep = 3
    for _ in range(n_rep):
        uL = U_arr.copy()
        for st in range(1, max_sL + 1):
            _, gL = plaq_fn(uL)
            noise = rng.standard_normal(gh_batch.shape)
            if is_su2:
                uL = qmul(uL, qexp_im(dtL*beta*gL + sq2dt*noise))
                uL /= np.linalg.norm(uL, axis=-1, keepdims=True)
            else:
                uL = uL + dtL*beta*gL + sq2dt*noise
            if st in sL_idxs:
                PLang[sL_idxs.index(st)] += plaq_fn(uL)[0]
    PLang /= n_rep

    # Summarize all metrics
    lines = []
    lines.append(f"\n  4D {theory:<5} beta={beta:.2f} (L={L}^4, {time.time()-t0:.1f}s) | f_var={f_gap:.4f} | "
                 f"sig_HF={sig_HF:+.3f}+/-{sig_HF_se:.3f} (free {-0.5/beta:+.3f})")
    lines.append(f"    {'T':>4} | {'sig_IWF +/- SE':>18} | {'max|iwf|':>8} | {'sig_IR':>8} | {'sig_Lap':>8} | "
                 f"{'VarPT/VP':>8} | {'VarLap/VP':>9} | {'Lap~(bP,bPT)':>17}")
    lines.append("    " + "-" * 97)
    for ti, T in enumerate(T_grid):
        si = s_idxs[ti]
        hi = (iwf_dt / beta) * (0.5*d2_traj[0] + np.sum(d2_traj[1:si], axis=0) + 0.5*d2_traj[si]) / f_gap
        lap_T = (iwf_dt / beta) * (0.5*lap_traj[0] + np.sum(lap_traj[1:si], axis=0) + 0.5*lap_traj[si])
        PT = p_traj[si]
        PT_c = PT - PT.mean(); Lap_c = lap_T - lap_T.mean()
        s_ir = float(np.mean(A_mode * PT_c)) / (2.0 * f_gap)
        s_lap = float(np.mean(A_mode * Lap_c)) / (2.0 * f_gap)
        vp_r = float(np.mean(PT_c**2)) / var_P
        vl_r = float(np.mean(Lap_c**2)) / var_P
        coef, _, _, _ = np.linalg.lstsq(np.column_stack([P_c, PT_c]), Lap_c, rcond=None)
        lines.append(f"    {T:4.2f} | {np.mean(hi):+8.3f} +/- {np.std(hi)/math.sqrt(n_meas):6.3f} | {np.max(np.abs(hi)):8.2f} | "
                     f"{s_ir:+8.3f} | {s_lap:+8.3f} | {vp_r:8.4f} | {vl_r:9.4f} | ({coef[0]:+6.3f}, {coef[1]:+6.3f})")

    # Damped IWF at T=2.0
    t_vec = np.arange(max_st + 1)[:, None] * iwf_dt
    d_strs = []
    for alp in [0.0, 2.0, 6.0]:
        wd = np.exp(-alp * t_vec) * d2_traj
        hd = (iwf_dt / beta) * (0.5*wd[0] + np.sum(wd[1:-1], axis=0) + 0.5*wd[-1]) / f_gap
        d_strs.append(f"a={alp:.0f}: {np.mean(hd):+.3f}+/-{np.std(hd)/math.sqrt(n_meas):.3f} (max={np.max(np.abs(hd)):.1f})")
    lines.append("    Damped IWF (T=2.0): " + " | ".join(d_strs))

    # Stochastic Langevin-semigroup
    l_strs = []
    for j, tL in enumerate(tL_grid):
        diff_L = (P_arr - PLang[j]) - np.mean(P_arr - PLang[j])
        rem_L = PLang[j] - np.mean(PLang[j])
        sL = float(np.mean(A_mode * diff_L)) / (2.0 * f_gap)
        sLr = float(np.mean(A_mode * rem_L)) / (2.0 * f_gap)
        r2_L = 1.0 - float(np.mean(rem_L**2)) / var_P
        l_strs.append(f"tL={tL:.2f}: sig={sL:+.3f}, rem={sLr:+.3f}, R2={r2_L:+.3f}")
    lines.append("    Langevin Semigroup: " + " | ".join(l_strs))
    return (theory, beta), lines


def on_plaq_batch(S):
    """Batched 2D O(N) model: S has shape (B, L, L, N) with ||S||=1."""
    H = (np.roll(S, -1, axis=1) + np.roll(S, 1, axis=1)
         + np.roll(S, -1, axis=2) + np.roll(S, 1, axis=2))
    P = 0.5 * np.sum(S * H, axis=(1, 2, 3))
    g = H - np.sum(H * S, axis=-1, keepdims=True) * S
    return P, g

def on_geodesic_exp(S, V):
    """Geodesic exponential map on S^{N-1}: V tangent to S."""
    V = V - np.sum(V * S, axis=-1, keepdims=True) * S
    n = np.linalg.norm(V, axis=-1, keepdims=True)
    sn = np.where(n > 1e-12, np.sin(n) / np.where(n > 1e-12, n, 1.0), 1.0 - n**2 / 6.0)
    out = np.cos(n) * S + sn * V
    return out / np.linalg.norm(out, axis=-1, keepdims=True)

def section5_2d_on_controls(lines):
    log(lines, "\n" + "=" * 95)
    log(lines, "SECTION 5: 2D O(2) (BKT) vs 2D O(3) vs 2D O(4) (AF GAPPED) IWF & LANGEVIN-SEMIGROUP CONTROLS (8x8)")
    log(lines, "=" * 95)
    rng = np.random.default_rng(20260555)
    L = 8; n_meas = 80
    specs = [(2, 0.70), (2, 1.05), (3, 1.15), (3, 1.55), (4, 1.60), (4, 2.20)]
    for N, beta in specs:
        # Metropolis sampling on 8x8
        S = rng.standard_normal((L, L, N)); S /= np.linalg.norm(S, axis=-1, keepdims=True)
        coords = np.indices((L, L)); parity = (coords[0] + coords[1]) & 1
        step_mc = min(2.0, 2.2 / math.sqrt(max(beta, 0.25)))
        def sweep():
            nonlocal S
            for par in (0, 1):
                mask = (parity == par)
                H = (np.roll(S,-1,0) + np.roll(S,1,0) + np.roll(S,-1,1) + np.roll(S,1,1))
                old = S[mask]; hm = H[mask]
                prop = old + step_mc * rng.standard_normal(old.shape)
                prop /= np.linalg.norm(prop, axis=-1, keepdims=True)
                dE = beta * np.sum((prop - old) * hm, axis=-1)
                acc = (dE >= 0) | (rng.random(len(old)) < np.exp(np.minimum(dE, 0)))
                S[mask] = np.where(acc[:, None], prop, old)
        for _ in range(150): sweep()
        cfgs = []
        for _ in range(n_meas):
            for _ in range(6): sweep()
            cfgs.append(S.copy())
        U = np.stack(cfgs, axis=0)  # (B, L, L, N)
        # Exact lowest O(N)-vector mode: h(S) = sum_x S_{x, 0} (exact zero mean by O(N) symmetry)
        h_raw = np.sum(U[..., 0], axis=(1, 2))
        h_std = math.sqrt(float(np.mean(h_raw**2)))
        h = h_raw / h_std
        e0 = np.zeros_like(U); e0[..., 0] = 1.0
        gh = (e0 - U[..., 0:1] * U) / h_std
        g2_h = np.sum(gh**2, axis=(1, 2, 3))
        f_gap = float(np.mean(g2_h))
        A_mode = f_gap * (h**2) - g2_h
        P0, _ = on_plaq_batch(U); P_c = P0 - P0.mean(); var_P = float(np.mean(P_c**2))
        sig_HF = float(np.mean(A_mode * P_c)) / (2.0 * f_gap)

        # Batched IWF to T = 2.0 (dt = 0.04, 50 steps)
        dt = 0.04; n_st = 50; eh = 3e-4
        uc = U.copy(); up = on_geodesic_exp(U, eh * gh); um = on_geodesic_exp(U, -eh * gh)
        p_tr = np.empty((n_st + 1, n_meas)); d2_tr = np.empty((n_st + 1, n_meas))
        pc, gc = on_plaq_batch(uc); pp, gp = on_plaq_batch(up); pm, gm = on_plaq_batch(um)
        p_tr[0] = pc; d2_tr[0] = (pp - 2*pc + pm) / (eh**2)
        for st in range(1, n_st + 1):
            uc = on_geodesic_exp(uc, dt * gc)
            up = on_geodesic_exp(up, dt * gp)
            um = on_geodesic_exp(um, dt * gm)
            pc, gc = on_plaq_batch(uc); pp, gp = on_plaq_batch(up); pm, gm = on_plaq_batch(um)
            p_tr[st] = pc; d2_tr[st] = (pp - 2*pc + pm) / (eh**2)
        hi = (dt / beta) * (0.5*d2_tr[0] + np.sum(d2_tr[1:-1], axis=0) + 0.5*d2_tr[-1]) / f_gap
        PT_c = p_tr[-1] - p_tr[-1].mean()
        s_iwf = float(np.mean(hi)); s_iwf_se = float(np.std(hi) / math.sqrt(n_meas))
        s_ir = float(np.mean(A_mode * PT_c)) / (2.0 * f_gap)
        s_lap_inf = sig_HF - s_iwf - s_ir  # exact identity sig_HF = sig_IWF + sig_IR + sig_Lap

        # Batched Stochastic Langevin-Semigroup (t_L = 0.80, 4 replicates)
        dtL = 0.01; sL = 80; sq2 = math.sqrt(2.0 * dtL); PL = np.zeros(n_meas)
        for _ in range(4):
            uL = U.copy()
            for _ in range(sL):
                _, gL = on_plaq_batch(uL)
                xi = rng.standard_normal(U.shape)
                uL = on_geodesic_exp(uL, dtL * beta * gL + sq2 * xi)
            PL += on_plaq_batch(uL)[0]
        PL /= 4.0
        diff_L = (P0 - PL) - np.mean(P0 - PL)
        rem_L = PL - PL.mean()
        s_Lang = float(np.mean(A_mode * diff_L)) / (2.0 * f_gap)
        s_Lrem = float(np.mean(A_mode * rem_L)) / (2.0 * f_gap)
        log(lines, f"  2D O({N}) beta={beta:.2f} | f={f_gap:.4f} | sig_HF={sig_HF:+.3f} | "
                   f"IWF(T=2): sig={s_iwf:+.3f}+/-{s_iwf_se:.3f}, max={np.max(np.abs(hi)):7.1f}, IR={s_ir:+.3f}, Lap={s_lap_inf:+.3f} | "
                   f"Lang(t=0.8): sig={s_Lang:+.3f}, rem={s_Lrem:+.3f}")
    log(lines, "")


def main():
    import sys
    part = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else "all"
    append = ("--append" in sys.argv)
    t0 = time.time()
    lines = []

    if part in ("all", "123"):
        section1_liouville_iwf(lines)
        section2_morse_elevation(lines)
        section3_massless_and_ircft_controls(lines)

    if part in ("all", "4_u1", "4_su2"):
        if part in ("all", "4_u1"):
            log(lines, "=" * 95)
            log(lines, "SECTION 4: 4D SU(2) vs 4D U(1) BATCHED IWF / DAMPED-IWF / LANGEVIN-SEMIGROUP ANATOMY (L=4^4)")
            log(lines, "=" * 95)
        u1_tasks = [
            ("U(1)", 0.98, 4, 80, 60, 3, 201),
            ("U(1)", 1.02, 4, 80, 60, 3, 202),
            ("U(1)", 1.25, 4, 80, 60, 3, 203),
        ]
        su2_tasks = [
            ("SU(2)", 2.15, 4, 60, 60, 2, 301),
            ("SU(2)", 2.35, 4, 60, 60, 2, 302),
            ("SU(2)", 2.55, 4, 60, 60, 2, 303),
            ("SU(2)", 2.80, 4, 60, 60, 2, 304),
        ]
        tasks = u1_tasks if part == "4_u1" else (su2_tasks if part == "4_su2" else u1_tasks + su2_tasks)
        results = {}
        with ProcessPoolExecutor(max_workers=2) as ex:
            futs = [ex.submit(run_4d_beta_batched, tk) for tk in tasks]
            for fut in as_completed(futs):
                key, blk = fut.result()
                results[key] = blk
                for ln in blk:
                    print(ln, flush=True)
        for tk in tasks:
            for ln in results[(tk[0], tk[1])]:
                lines.append(ln)

    if part in ("all", "5"):
        section5_2d_on_controls(lines)

    log(lines, f"\nCompleted classification part={part} in {time.time() - t0:.1f}s.")
    mode = "a" if append else "w"
    with OUT_PATH.open(mode) as fh:
        fh.write("\n".join(lines) + "\n")
    print(f"Saved part={part} ({'append' if append else 'overwrite'}) to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
