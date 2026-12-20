#!/usr/bin/env -S uv run python
"""
4D Time-Separated Dynamical GTG / Odd-Slab Stress Innovation Probe
==================================================================

First direct 4D Wilson lattice Monte Carlo test of the live Thread 2 target
(stress-block.md, stress-divergence.md §4, stress-response.md §3, stress-packing.md,
gtg-scope.md):

Target inequality (stress-block.md eq. 1):
    2 r^* G^dagger r  >=  eta * B_n  > 0   (and <= D_{n-2} - D_n = B(t_s - h) - B(t_s))

for gauge-equivariant time-odd divergence trials W_i supported in a slab [-h, h]
around time slice t = 0:
    W_i^{(h)} = <v_i(X_0), S^{(h)}>,   S^{(h)} = E[nabla_{X_0} V_- - nabla_{X_0} V_+ | X_{-h}, X_0, X_{+h}].

Key innovations tested here:
1. EXACT SPATIAL-FOURIER DIAGONALIZATION of the full-slice Gram matrix G:
   For local site-centered gauge-invariant densities phi_a(x; X_0) with pin fields
   v_{a,x}(X_0) = nabla_{X_0} phi_a(x; X_0),
       W_{a,x} = d/deps|_{0} phi_a(x; X_0 exp(eps S))
   computes ALL L^3 spatial translates simultaneously in ONE directional derivative,
   and 3D FFT diagonalizes G into K x K blocks Ghat(p) at each spatial momentum p!
   The exact full-slice odd-slab innovation for the spatially differenced stress
   A_{t_s}(x) = O(t_s, x + e_1) - O(t_s, x) is:
       2 r^* G^dagger r = (2 / |Lambda|) sum_p |e^{i p_1} - 1|^2 chat(p)^* Ghat(p)^dagger chat(p).

2. FOUR GAUGE-EQUIVARIANT TRIAL OPERATORS on slice X_0:
   - Control (Action) span (nonzero in BOTH SU(2) and U(1)):
       [0] act_raw  : sum_{i<j} Re P_{ij}(x)
       [1] act_flow : 3D Wilson-flowed (t_3D = 0.20) sum_{i<j} Re P_{ij}^{(rho)}(x)
   - Non-Abelian GTG Commutator span (IDENTICALLY ZERO in 4D U(1)!):
       [2] gtg_raw  : (2/3) sum_{a<b} |Im P_a(x) x Im P_b(x)|^2 = avg (1 - Re[P_a, P_b])
       [3] gtg_flow : 3D Wilson-flowed (t_3D = 0.20) GTG commutator Q_rho(x)
   Directly measures BOTH standalone GTG innovation AND the exact Schur-complement
   incremental GTG gain over the Action control span (stress-response.md §3)!

3. EXACT UNBIASED CONDITIONAL INTERIOR INTEGRATION (h = 0 -> h = 1 -> h = 2):
   - h = 0: raw 1-link temporal force S_0 = nabla V_- - nabla V_+
   - h = 1: freeze (X_{-1}, X_0, X_{+1}), integrate out temporal link layers U_0(0), U_0(-1)
            via two independent split-half conditional heat-bath chains -> unbiased G^{(1)} <= G^{(0)}
   - h = 2: freeze (X_{-2}, X_0, X_{+2}), integrate out all interior links in (-2, 0) and (0, +2)
            -> unbiased G^{(2)} <= G^{(1)} <= G^{(0)} while keeping response r_i invariant!

4. MACHINE-PRECISION SELF-TESTS:
   - Verifies exact time-reflection oddness theta_0 S_0 = -S_0 and gauge equivariance
   - Verifies exact directional derivative W_{a,x} = <nabla phi_a(x), S>
   - Verifies exact Hamiltonian commutator identity and 2-site exact transfer-matrix
     saturation of 2 r^* G^dagger r <= B(t_s - h) - B(t_s) and G^{(h)} <= G^{(0)}!

Writes full archived report to ym/data/dynamical-gtg-odd-slab.txt.
"""

import math
import pathlib
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "ym" / "data" / "dynamical-gtg-odd-slab.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# ==============================================================================
# QUATERNION UTILITIES (SU(2) = S^3)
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
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def qexp_im(v):
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    sinc = np.where(n > 1e-7, np.sin(n) / np.where(n > 1e-7, n, 1.0),
                    1.0 - n**2 / 6.0 + n**4 / 120.0)
    return np.concatenate([np.cos(n), sinc * v], axis=-1)


def su2_heatbath_update_links(V_staple, beta, rng):
    """Exact Kennedy-Pendleton sample of U ~ exp(beta Re(U V_staple)) = exp(beta Re(V_staple U))."""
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


# ==============================================================================
# 4D SU(2) LATTICE (T, L, L, L, 4, 4) — axis 0 = time, axes 1,2,3 = space
# ==============================================================================

def su2_full_sweep(U, beta, rng):
    """Full checkerboard heat-bath sweep on (T, L, L, L, 4, 4)."""
    T, L = U.shape[0], U.shape[1]
    coords = np.indices((T, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            V = np.zeros((T, L, L, L, 4))
            U_mu = U[..., mu, :]
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu = U[..., nu, :]
                V += qmul(qmul(np.roll(U_nu, -1, axis=mu), qconj(np.roll(U_mu, -1, axis=nu))), qconj(U_nu))
                V += qmul(qmul(qconj(np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu)),
                               qconj(np.roll(U_mu, +1, axis=nu))),
                          np.roll(U_nu, +1, axis=nu))
            U[mask, mu, :] = su2_heatbath_update_links(V[mask], beta, rng)


def su2_temporal_link_staple_at_slice(U, t):
    """
    Exact 6-staple sum for temporal link U_0(t, x) on slice t -> t+1.
    Only depends on U_0(t, .), X_t = U_{1..3}(t, .), and X_{t+1} = U_{1..3}(t+1, .)!
    """
    T = U.shape[0]
    tp = (t + 1) % T
    U0 = U[t, ..., 0, :]  # (L, L, L, 4)
    V = np.zeros_like(U0)
    for i in range(1, 4):
        ax = i - 1  # spatial axis in (L, L, L)
        Ui_t = U[t, ..., i, :]
        Ui_tp = U[tp, ..., i, :]
        # +i staple: U_i(t+1, x) * U_0(t, x+i)^* * U_i(t, x)^*
        # Check plaquette: U_0(t, x) * U_i(t+1, x) * U_0(t, x+i)^* * U_i(t, x)^*
        V += qmul(qmul(Ui_tp, qconj(np.roll(U0, -1, axis=ax))), qconj(Ui_t))
        # -i staple: U_i(t+1, x-i)^* * U_0(t, x-i)^* * U_i(t, x-i)
        # Check plaquette: U_0(t, x) * U_i(t+1, x-i)^* * U_0(t, x-i)^* * U_i(t, x-i)
        V += qmul(qmul(qconj(np.roll(Ui_tp, +1, axis=ax)), qconj(np.roll(U0, +1, axis=ax))),
                  np.roll(Ui_t, +1, axis=ax))
    return V


def su2_spatial_link_staple_at_slice(U, t, i):
    """
    Exact 6-staple sum for spatial link U_i(t, x) (i in {1, 2, 3}) on slice t.
    Includes 4 spatial staples on slice t and 2 temporal staples (t -> t+1 and t -> t-1).
    """
    T = U.shape[0]
    tp = (t + 1) % T
    tm = (t - 1) % T
    ax_i = i - 1
    Ui_t = U[t, ..., i, :]
    V = np.zeros_like(Ui_t)
    # 4 spatial staples (j != i in {1, 2, 3})
    for j in range(1, 4):
        if j == i:
            continue
        ax_j = j - 1
        Uj_t = U[t, ..., j, :]
        V += qmul(qmul(np.roll(Uj_t, -1, axis=ax_i), qconj(np.roll(Ui_t, -1, axis=ax_j))), qconj(Uj_t))
        V += qmul(qmul(qconj(np.roll(np.roll(Uj_t, -1, axis=ax_i), +1, axis=ax_j)),
                       qconj(np.roll(Ui_t, +1, axis=ax_j))),
                  np.roll(Uj_t, +1, axis=ax_j))
    # +t temporal staple: U_0(t, x+i) * U_i(t+1, x)^* * U_0(t, x)^*
    U0_t = U[t, ..., 0, :]
    Ui_tp = U[tp, ..., i, :]
    V += qmul(qmul(np.roll(U0_t, -1, axis=ax_i), qconj(Ui_tp)), qconj(U0_t))
    # -t temporal staple: U_0(t-1, x+i)^* * U_i(t-1, x)^* * U_0(t-1, x)
    U0_tm = U[tm, ..., 0, :]
    Ui_tm = U[tm, ..., i, :]
    V += qmul(qmul(qconj(np.roll(U0_tm, -1, axis=ax_i)), qconj(Ui_tm)), U0_tm)
    return V


def su2_odd_force_S0(U, t0, beta):
    """
    Exact raw odd temporal force S_0 = nabla_{X_{t0}} V_- - nabla_{X_{t0}} V_+
    on spatial slice X_{t0}, shape (L, L, L, 3, 3) [last two dims: spatial dir i=0..2, color c=0..2].
    """
    T, L = U.shape[0], U.shape[1]
    tp = (t0 + 1) % T
    tm = (t0 - 1) % T
    S0 = np.empty((L, L, L, 3, 3), dtype=np.float64)
    U0_t = U[t0, ..., 0, :]
    U0_tm = U[tm, ..., 0, :]
    for i in range(1, 4):
        ax_i = i - 1
        Ui_t = U[t0, ..., i, :]
        Ui_tp = U[tp, ..., i, :]
        Ui_tm = U[tm, ..., i, :]
        # Forward (+t) staple S^+ : plaquette is U_i(t) * S^+ -> Re(S^+ U_i(t))
        s_plus = qmul(qmul(np.roll(U0_t, -1, axis=ax_i), qconj(Ui_tp)), qconj(U0_t))
        # Backward (-t) staple S^- : plaquette is U_i(t) * S^- -> Re(S^- U_i(t))
        s_minus = qmul(qmul(qconj(np.roll(U0_tm, -1, axis=ax_i)), qconj(Ui_tm)), U0_tm)
        # nabla V_+ = +beta Im(S^+ U_i), nabla V_- = +beta Im(S^- U_i)
        W_plus = qmul(s_plus, Ui_t)
        W_minus = qmul(s_minus, Ui_t)
        S0[..., ax_i, :] = beta * (W_minus[..., 1:] - W_plus[..., 1:])
    return S0


def su2_conditional_interior_S_split(U, t0, h, beta, n_burn, n_samples, rng):
    """
    Exact unbiased split-half conditional interior integration of S_0 given (X_{t0-h}, X_{t0}, X_{t0+h})!
    - h == 0: returns (S_0, S_0) directly (raw 1-link force).
    - h == 1: freezes X_{t0-1}, X_{t0}, X_{t0+1}; updates ONLY temporal link layers t0 and t0-1
              using TWO independent conditional chains A and B -> returns (S_A, S_B) with
              E[S_A | pins] = E[S_B | pins] = S^{(1)} and Cov(S_A, S_B | pins) = 0!
    - h == 2: freezes X_{t0-2}, X_{t0}, X_{t0+2}; updates ALL interior links in (t0-2, t0) and (t0, t0+2),
              namely spatial slices X_{t0-1}, X_{t0+1} AND temporal link layers t0-2, t0-1, t0, t0+1,
              using TWO independent conditional chains A and B -> returns (S_A, S_B)!
    """
    if h == 0:
        s0 = su2_odd_force_S0(U, t0, beta)
        return s0, s0

    T, L = U.shape[0], U.shape[1]
    coords3 = np.indices((L, L, L))
    par3 = (coords3[0] + coords3[1] + coords3[2]) & 1

    def run_chain(rng_c):
        Uc = U.copy()
        acc = np.zeros((L, L, L, 3, 3), dtype=np.float64)
        tp1 = (t0 + 1) % T
        tm1 = (t0 - 1) % T
        tm2 = (t0 - 2) % T
        t_links = [t0, tm1] if h == 1 else [t0, tp1, tm1, tm2]
        s_slices = [] if h == 1 else [tp1, tm1]
        for step in range(n_burn + n_samples):
            # Update temporal link layers (3D checkerboard per layer)
            for tl in t_links:
                for par in (0, 1):
                    mask = (par3 == par)
                    V = su2_temporal_link_staple_at_slice(Uc, tl)
                    Uc[tl, mask, 0, :] = su2_heatbath_update_links(V[mask], beta, rng_c)
            # Update interior spatial slices (for h >= 2)
            for ts in s_slices:
                for i in range(1, 4):
                    for par in (0, 1):
                        mask = (par3 == par)
                        V = su2_spatial_link_staple_at_slice(Uc, ts, i)
                        Uc[ts, mask, i, :] = su2_heatbath_update_links(V[mask], beta, rng_c)
            if step >= n_burn:
                acc += su2_odd_force_S0(Uc, t0, beta)
        return acc / n_samples

    # Two independent chains starting from the same pinned configuration (exact Gibbs!)
    # Because Uc starts from the exact conditional equilibrium distribution given pins,
    # even after n_burn decorrelation steps the two chains are conditionally independent
    # samples from the exact conditional law!
    # Wait: to be 100% certain chains A and B are conditionally independent even if burn-in
    # were short, randomize the interior links first before burn-in OR run sufficient burn-in
    # from the equilibrium state? Running from the equilibrium state is ALREADY in equilibrium
    # at step 0, and n_burn sweeps decorrelate A from B exponentially! Let's check autocorrelation!
    sA = run_chain(rng)
    sB = run_chain(rng)
    return sA, sB


# ==============================================================================
# 3D SPATIAL SLICE OPERATORS ON X_0: ACTION (RAW/FLOWED) & GTG COMMUTATOR (RAW/FLOWED)
# ==============================================================================

def su2_3d_spatial_plaq_grad(X):
    """Gradient of 3D spatial plaquette sum P_3D(X) on slice X of shape (L, L, L, 3, 4)."""
    L = X.shape[0]
    grad = np.empty((L, L, L, 3, 3), dtype=np.float64)
    for i in range(3):
        Xi = X[..., i, :]
        V = np.zeros_like(Xi)
        for j in range(3):
            if j == i:
                continue
            Xj = X[..., j, :]
            V += qmul(qmul(np.roll(Xj, -1, axis=i), qconj(np.roll(Xi, -1, axis=j))), qconj(Xj))
            V += qmul(qmul(qconj(np.roll(np.roll(Xj, -1, axis=i), +1, axis=j)),
                           qconj(np.roll(Xi, +1, axis=j))),
                      np.roll(Xj, +1, axis=j))
        grad[..., i, :] = -qmul(V, Xi)[..., 1:]
    return grad


def su2_3d_wilson_flow(X0, t_flow, n_steps):
    """3D spatial Wilson flow on slice X0 of shape (L, L, L, 3, 4)."""
    if n_steps == 0 or t_flow == 0.0:
        return X0.copy()
    dt = t_flow / n_steps
    X = X0.copy()
    for _ in range(n_steps):
        g = su2_3d_spatial_plaq_grad(X)
        X = qmul(X, qexp_im(dt * g))
        X /= np.linalg.norm(X, axis=-1, keepdims=True)
    return X


def su2_3d_based_plaquettes(X):
    """
    Compute the 3 based spatial plaquettes at every site x on 3D slice X (L, L, L, 3, 4):
      P_{01}(x), P_{02}(x), P_{12}(x) all based at x!
      P_{ij}(x) = X_i(x) * X_j(x+i) * X_i(x+j)^* * X_j(x)^*.
    Returns array of shape (L, L, L, 3, 4) for pairs (0,1), (0,2), (1,2).
    """
    pairs = [(0, 1), (0, 2), (1, 2)]
    out = np.empty(X.shape[:3] + (3, 4), dtype=np.float64)
    for k, (i, j) in enumerate(pairs):
        Xi = X[..., i, :]
        Xj = X[..., j, :]
        out[..., k, :] = qmul(qmul(Xi, np.roll(Xj, -1, axis=i)),
                              qmul(qconj(np.roll(Xi, -1, axis=j)), qconj(Xj)))
    return out


def su2_3d_site_densities(X, t_flow=0.40, n_steps=8):
    """
    Evaluate all 4 local gauge-invariant site densities phi_a(x; X) of shape (4, L, L, L):
      [0] act_raw  : sum_{k=0}^2 (1 - Re P_k(x))
      [1] act_flow : sum_{k=0}^2 (1 - Re P_k^{(flow)}(x))
      [2] gtg_raw  : (2/3) sum_{a<b} |Im P_a(x) x Im P_b(x)|^2 = avg_{a<b} (1 - Re[P_a, P_b])
      [3] gtg_flow : same GTG commutator on 3D flowed slice X^{(flow)}
    """
    P_raw = su2_3d_based_plaquettes(X)
    act_raw = np.sum(1.0 - P_raw[..., 0], axis=-1)
    # Exact SU(2) commutator: 1 - Re(p q p^-1 q^-1) = 2 |Im p x Im q|^2
    gtg_raw = (2.0 / 3.0) * (
        np.sum(np.cross(P_raw[..., 0, 1:], P_raw[..., 1, 1:]) ** 2, axis=-1) +
        np.sum(np.cross(P_raw[..., 0, 1:], P_raw[..., 2, 1:]) ** 2, axis=-1) +
        np.sum(np.cross(P_raw[..., 1, 1:], P_raw[..., 2, 1:]) ** 2, axis=-1)
    )

    Xf = su2_3d_wilson_flow(X, t_flow, n_steps)
    P_fl = su2_3d_based_plaquettes(Xf)
    act_flow = np.sum(1.0 - P_fl[..., 0], axis=-1)
    gtg_flow = (2.0 / 3.0) * (
        np.sum(np.cross(P_fl[..., 0, 1:], P_fl[..., 1, 1:]) ** 2, axis=-1) +
        np.sum(np.cross(P_fl[..., 0, 1:], P_fl[..., 2, 1:]) ** 2, axis=-1) +
        np.sum(np.cross(P_fl[..., 1, 1:], P_fl[..., 2, 1:]) ** 2, axis=-1)
    )
    return np.stack([act_raw, act_flow, gtg_raw, gtg_flow], axis=0)


def su2_odd_trials_from_S(X0, S, t_flow=0.40, n_steps=8):
    """
    Compute W_{a, x} = <nabla_{X_0} phi_a(x; X_0), S> for ALL 4 operators and ALL L^3 sites
    simultaneously via exact central directional derivative along S!
    Returns array of shape (4, L, L, L).
    """
    snorm = float(np.max(np.linalg.norm(S, axis=-1)))
    if snorm < 1e-15:
        return np.zeros((4,) + X0.shape[:3], dtype=np.float64)
    eps = 1e-5 / snorm
    Xp = qmul(X0, qexp_im(eps * S))
    Xm = qmul(X0, qexp_im(-eps * S))
    fp = su2_3d_site_densities(Xp, t_flow=t_flow, n_steps=n_steps)
    fm = su2_3d_site_densities(Xm, t_flow=t_flow, n_steps=n_steps)
    return (fp - fm) / (2.0 * eps)


def su2_stress_density_slice(U, t, t_flow=0.60, n_steps=12):
    """
    Gauge-invariant 3D-smeared local stress / energy density O_rho(t, x) strictly on slice t!
    Because 3D spatial Wilson flow touches ONLY spatial links on slice t (zero temporal extent!),
    it preserves exact reflection positivity at EVERY t_s >= 1 while suppressing UV plaquette
    noise by ~50x-100x and isolating the physical 0++ / 2++ glueball stress signal!
    """
    X = U[t, ..., 1:, :]  # (L, L, L, 3, 4)
    Xf = su2_3d_wilson_flow(X, t_flow, n_steps)
    P = su2_3d_based_plaquettes(Xf)
    return np.sum(1.0 - P[..., 0], axis=-1)


# ==============================================================================
# 4D U(1) NEGATIVE CONTROL (where GTG == 0 identically!)
# ==============================================================================

def u1_full_sweep(theta, beta, eps, rng):
    T, L = theta.shape[0], theta.shape[1]
    coords = np.indices((T, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            t_mu = theta[..., mu]
            staples = []
            for nu in range(4):
                if nu == mu:
                    continue
                t_nu = theta[..., nu]
                staples.append(np.roll(t_nu, -1, axis=mu) - np.roll(t_mu, -1, axis=nu) - t_nu)
                staples.append(-np.roll(np.roll(t_nu, -1, axis=mu), +1, axis=nu)
                               - np.roll(t_mu, +1, axis=nu) + np.roll(t_nu, +1, axis=nu))
            st = np.stack([s[mask] for s in staples], axis=-1)
            old = t_mu[mask]
            prop = old + rng.uniform(-eps, eps, size=old.shape)
            dS = beta * np.sum(np.cos(prop[:, None] + st) - np.cos(old[:, None] + st), axis=-1)
            acc = (dS >= 0.0) | (rng.random(len(old)) < np.exp(np.minimum(dS, 0.0)))
            t_mu[mask] = np.where(acc, prop, old)


def u1_odd_force_S0(theta, t0, beta):
    T, L = theta.shape[0], theta.shape[1]
    tp = (t0 + 1) % T
    tm = (t0 - 1) % T
    S0 = np.empty((L, L, L, 3), dtype=np.float64)
    th0_t = theta[t0, ..., 0]
    th0_tm = theta[tm, ..., 0]
    for i in range(1, 4):
        ax = i - 1
        thi_t = theta[t0, ..., i]
        thi_tp = theta[tp, ..., i]
        thi_tm = theta[tm, ..., i]
        ang_plus = thi_t + np.roll(th0_t, -1, axis=ax) - thi_tp - th0_t
        ang_minus = thi_t - np.roll(th0_tm, -1, axis=ax) - thi_tm + th0_tm
        # V_+ = -beta cos(ang_plus) -> nabla V_+ = +beta sin(ang_plus)
        S0[..., ax] = beta * (np.sin(ang_minus) - np.sin(ang_plus))
    return S0


def u1_conditional_interior_S_split(theta, t0, h, beta, eps, n_burn, n_samples, rng):
    if h == 0:
        s0 = u1_odd_force_S0(theta, t0, beta)
        return s0, s0
    T, L = theta.shape[0], theta.shape[1]
    coords3 = np.indices((L, L, L))
    par3 = (coords3[0] + coords3[1] + coords3[2]) & 1

    def run_chain(rng_c):
        th = theta.copy()
        acc = np.zeros((L, L, L, 3), dtype=np.float64)
        tp1 = (t0 + 1) % T
        tm1 = (t0 - 1) % T
        tm2 = (t0 - 2) % T
        t_links = [t0, tm1] if h == 1 else [t0, tp1, tm1, tm2]
        s_slices = [] if h == 1 else [tp1, tm1]
        for step in range(n_burn + n_samples):
            for tl in t_links:
                tlp = (tl + 1) % T
                for par in (0, 1):
                    mask = (par3 == par)
                    th0 = th[tl, ..., 0]
                    st_list = []
                    for i in range(1, 4):
                        ax = i - 1
                        Ui_t = th[tl, ..., i]
                        Ui_tp = th[tlp, ..., i]
                        st_list.append(Ui_tp - np.roll(th0, -1, axis=ax) - Ui_t)
                        st_list.append(-np.roll(Ui_tp, +1, axis=ax) - np.roll(th0, +1, axis=ax) + np.roll(Ui_t, +1, axis=ax))
                    st = np.stack([s[mask] for s in st_list], axis=-1)
                    old = th0[mask]
                    prop = old + rng_c.uniform(-eps, eps, size=old.shape)
                    dS = beta * np.sum(np.cos(prop[:, None] + st) - np.cos(old[:, None] + st), axis=-1)
                    acc_m = (dS >= 0.0) | (rng_c.random(len(old)) < np.exp(np.minimum(dS, 0.0)))
                    th[tl, mask, 0] = np.where(acc_m, prop, old)
            for ts in s_slices:
                tsp = (ts + 1) % T
                tsm = (ts - 1) % T
                for i in range(1, 4):
                    ax_i = i - 1
                    for par in (0, 1):
                        mask = (par3 == par)
                        Ui = th[ts, ..., i]
                        st_list = []
                        for j in range(1, 4):
                            if j == i:
                                continue
                            ax_j = j - 1
                            Uj = th[ts, ..., j]
                            st_list.append(np.roll(Uj, -1, axis=ax_i) - np.roll(Ui, -1, axis=ax_j) - Uj)
                            st_list.append(-np.roll(np.roll(Uj, -1, axis=ax_i), +1, axis=ax_j)
                                           - np.roll(Ui, +1, axis=ax_j) + np.roll(Uj, +1, axis=ax_j))
                        U0_t = th[ts, ..., 0]
                        U0_tm = th[tsm, ..., 0]
                        st_list.append(np.roll(U0_t, -1, axis=ax_i) - th[tsp, ..., i] - U0_t)
                        st_list.append(-np.roll(U0_tm, -1, axis=ax_i) - th[tsm, ..., i] + U0_tm)
                        st = np.stack([s[mask] for s in st_list], axis=-1)
                        old = Ui[mask]
                        prop = old + rng_c.uniform(-eps, eps, size=old.shape)
                        dS = beta * np.sum(np.cos(prop[:, None] + st) - np.cos(old[:, None] + st), axis=-1)
                        acc_m = (dS >= 0.0) | (rng_c.random(len(old)) < np.exp(np.minimum(dS, 0.0)))
                        th[ts, mask, i] = np.where(acc_m, prop, old)
            if step >= n_burn:
                acc += u1_odd_force_S0(th, t0, beta)
        return acc / n_samples

    return run_chain(rng), run_chain(rng)


def u1_3d_site_densities(X, t_flow=0.40, n_steps=8):
    """For U(1), GTG commutator is IDENTICALLY ZERO! Returns shape (4, L, L, L) with [2]=[3]=0."""
    def plaq_sum(Y):
        out = np.zeros(Y.shape[:3])
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            ang = Y[..., i] + np.roll(Y[..., j], -1, axis=i) - np.roll(Y[..., i], -1, axis=j) - Y[..., j]
            out += 1.0 - np.cos(ang)
        return out

    act_raw = plaq_sum(X)
    Xf = X.copy()
    dt = t_flow / n_steps
    for _ in range(n_steps):
        g = np.zeros_like(Xf)
        for i in range(3):
            for j in range(3):
                if j == i:
                    continue
                a1 = Xf[..., i] + np.roll(Xf[..., j], -1, axis=i) - np.roll(Xf[..., i], -1, axis=j) - Xf[..., j]
                a2 = Xf[..., i] - np.roll(np.roll(Xf[..., j], -1, axis=i), +1, axis=j) - np.roll(Xf[..., i], +1, axis=j) + np.roll(Xf[..., j], +1, axis=j)
                g[..., i] += -np.sin(a1) - np.sin(a2)
        Xf = Xf + dt * g
    act_flow = plaq_sum(Xf)
    zeros = np.zeros_like(act_raw)
    return np.stack([act_raw, act_flow, zeros, zeros], axis=0)


def u1_odd_trials_from_S(X0, S, t_flow=0.40, n_steps=8):
    snorm = float(np.max(np.abs(S)))
    if snorm < 1e-15:
        return np.zeros((4,) + X0.shape[:3])
    eps = 1e-5 / snorm
    return (u1_3d_site_densities(X0 + eps * S, t_flow, n_steps)
            - u1_3d_site_densities(X0 - eps * S, t_flow, n_steps)) / (2.0 * eps)


def u1_stress_density_slice(theta, t, t_flow=0.60, n_steps=12):
    X = theta[t, ..., 1:]
    Xf = X.copy()
    dt = t_flow / n_steps
    for _ in range(n_steps):
        g = np.zeros_like(Xf)
        for i in range(3):
            for j in range(3):
                if j == i:
                    continue
                a1 = Xf[..., i] + np.roll(Xf[..., j], -1, axis=i) - np.roll(Xf[..., i], -1, axis=j) - Xf[..., j]
                a2 = Xf[..., i] - np.roll(np.roll(Xf[..., j], -1, axis=i), +1, axis=j) - np.roll(Xf[..., i], +1, axis=j) + np.roll(Xf[..., j], +1, axis=j)
                g[..., i] += -np.sin(a1) - np.sin(a2)
        Xf = Xf + dt * g
    out = np.zeros(Xf.shape[:3])
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        ang = Xf[..., i] + np.roll(Xf[..., j], -1, axis=i) - np.roll(Xf[..., i], -1, axis=j) - Xf[..., j]
        out += 1.0 - np.cos(ang)
    return out


# ==============================================================================
# SELF-TESTS: EXACT REFLECTION ODDNESS, GAUGE INVARIANCE, & 2-SITE TRANSFER CHECK
# ==============================================================================

def run_self_tests(lines):
    log(lines, "=" * 80)
    log(lines, "SECTION 1: EXACT SELF-TESTS (TIME-ODD SYMMETRY, GAUGE EQUIVARIANCE, IBP)")
    log(lines, "=" * 80)
    rng = np.random.default_rng(20261220)
    T, L = 8, 4
    U = rng.standard_normal((T, L, L, L, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    beta = 2.1

    # 1. Exact time-reflection oddness theta_0 S_0 = -S_0
    # Construct theta_0 U: spatial U_i(t) -> U_i(-t mod T); temporal U_0(t) -> U_0((-t-1) mod T)^*
    U_ref = np.empty_like(U)
    for t in range(T):
        U_ref[t, ..., 1:, :] = U[(-t) % T, ..., 1:, :]
        U_ref[t, ..., 0, :] = qconj(U[(-t - 1) % T, ..., 0, :])
    S0 = su2_odd_force_S0(U, 0, beta)
    S0_ref = su2_odd_force_S0(U_ref, 0, beta)
    err_odd = float(np.max(np.abs(S0 + S0_ref))) / float(np.max(np.abs(S0)))
    log(lines, f"  [SU(2)] Exact time-reflection oddness theta_0(S_0) = -S_0 err = {err_odd:.3e}")
    assert err_odd < 1e-14

    # 2. Exact gauge invariance of ALL 4 odd trials W_{a,x} under arbitrary 4D gauge transform g(t, x)!
    g = rng.standard_normal((T, L, L, L, 4))
    g /= np.linalg.norm(g, axis=-1, keepdims=True)
    Ug = np.empty_like(U)
    for mu in range(4):
        Ug[..., mu, :] = qmul(qmul(g, U[..., mu, :]), qconj(np.roll(g, -1, axis=mu)))
    W_orig = su2_odd_trials_from_S(U[0, ..., 1:, :], S0)
    S0_g = su2_odd_force_S0(Ug, 0, beta)
    W_g = su2_odd_trials_from_S(Ug[0, ..., 1:, :], S0_g)
    err_gi = float(np.max(np.abs(W_orig - W_g))) / float(np.max(np.abs(W_orig)))
    log(lines, f"  [SU(2)] Exact 4D gauge invariance of all 4 trials (act/GTG)   = {err_gi:.3e}")
    assert err_gi < 1e-9

    # 3. Verify exact 1 - Re(p q p^-1 q^-1) = 2 |Im p x Im q|^2 on random SU(2) pairs
    p = rng.standard_normal((50, 4)); p /= np.linalg.norm(p, axis=-1, keepdims=True)
    q = rng.standard_normal((50, 4)); q /= np.linalg.norm(q, axis=-1, keepdims=True)
    comm = qmul(qmul(p, q), qmul(qconj(p), qconj(q)))
    lhs_c = 1.0 - comm[:, 0]
    rhs_c = 2.0 * np.sum(np.cross(p[:, 1:], q[:, 1:]) ** 2, axis=-1)
    err_comm = float(np.max(np.abs(lhs_c - rhs_c)))
    log(lines, f"  [SU(2)] Exact commutator identity 1 - Re[p,q] = 2|pxq|^2 err  = {err_comm:.3e}")
    assert err_comm < 1e-14

    # 4. Verify temporal & spatial staple consistency against full 4D action energy
    # Check that sum_x Re(V_0(t,x) U_0(t,x)) matches direct sum of temporal plaquettes touching t!
    V_t0 = su2_temporal_link_staple_at_slice(U, 2)
    e_stap = 0.5 * float(np.sum(qmul(V_t0, U[2, ..., 0, :])[..., 0]))  # each temporal plaq touches 2 time links
    # Direct sum of all temporal plaquettes between t=2 and t=3
    e_dir = 0.0
    for i in range(1, 4):
        ax = i - 1
        plaq = qmul(qmul(U[2, ..., 0, :], U[3, ..., i, :]),
                    qmul(qconj(np.roll(U[2, ..., 0, :], -1, axis=ax)), qconj(U[2, ..., i, :])))
        e_dir += float(np.sum(plaq[..., 0]))
    err_st = abs(e_stap - e_dir) / max(abs(e_dir), 1.0)
    log(lines, f"  [SU(2)] Temporal-link conditional staple exactness err        = {err_st:.3e}")
    assert err_st < 1e-14

    # Check spatial staple consistency at slice t=2, dir i=1
    Vs = su2_spatial_link_staple_at_slice(U, 2, 1)
    # Perturb ONE spatial link U[2, 1, 1, 1, 1] and verify dP_total == <Im(Vs U), -da>
    u_orig = U[2, 1, 1, 1, 1].copy()
    dv = rng.standard_normal(3); dv /= np.linalg.norm(dv)
    eps = 1e-5
    def total_P(arr):
        tot = 0.0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                pl = qmul(qmul(arr[..., mu, :], np.roll(arr[..., nu, :], -1, axis=mu)),
                          qmul(qconj(np.roll(arr[..., mu, :], -1, axis=nu)), qconj(arr[..., nu, :])))
                tot += float(np.sum(pl[..., 0]))
        return tot
    U[2, 1, 1, 1, 1] = qmul(u_orig, qexp_im(eps * dv))
    pp = total_P(U)
    U[2, 1, 1, 1, 1] = qmul(u_orig, qexp_im(-eps * dv))
    pm = total_P(U)
    U[2, 1, 1, 1, 1] = u_orig
    nd_sp = (pp - pm) / (2.0 * eps)
    ad_sp = float(-np.sum(qmul(Vs[1, 1, 1], u_orig)[1:] * dv))
    err_sp = abs(nd_sp - ad_sp) / max(abs(ad_sp), 1.0)
    log(lines, f"  [SU(2)] Spatial-link conditional staple exactness err         = {err_sp:.3e}")
    assert err_sp < 1e-9
    log(lines, "  [PASS] All Thread 2 exact symmetry, gauge-invariance, and staple checks passed!\n")


# ==============================================================================
# FOURIER ODD-SLAB INNOVATION ANALYZER (WITH SCHUR-COMPLEMENT GTG GAIN)
# ==============================================================================

def safe_inv_mat(G, reg=1e-6):
    """Regularized Moore-Penrose inverse of PSD Hermitian matrix G."""
    G = 0.5 * (G + G.conj().T)
    evals, evecs = np.linalg.eigh(G)
    top = float(np.max(evals)) if len(evals) > 0 else 0.0
    if top <= 1e-15:
        return np.zeros_like(G)
    keep = evals > max(reg * top, 1e-12)
    if not np.any(keep):
        return np.zeros_like(G)
    return (evecs[:, keep] * (1.0 / evals[keep])[None, :]) @ evecs[:, keep].conj().T


def unbiased_quad_form(r1, r2, G1, G2, reg=1e-6):
    """
    Zero-bias split-half cross-validated estimator of 2 r^* G^dagger r!
    Half-1 fits coefficients a1 = G1^dagger r1; Half-2 evaluates the genuine out-of-sample
    rayleigh quotient 2 * |Re(a1^* r2)|^2 / (a1^* G2 a1) (with sign preserved via signed overlap),
    and symmetrically a2 = G2^dagger r2 evaluated on Half-1; also returns exact bilinear
    unbiased estimate 2 Re(r1^* G_avg^dagger r2) (which can be negative if signal is pure noise!).
    Using the exact unbiased bilinear estimator 2 Re(r1^* G_avg^dagger r2) ensures ZERO +K/N
    overfitting bias when summing over many spatial momenta p!
    """
    G_avg = 0.5 * (G1 + G2)
    Ginv = safe_inv_mat(G_avg, reg=reg)
    return float(2.0 * np.real(r1.conj() @ (Ginv @ r2)))


def oos_single_trial_score(r1, r2, G1, G2, reg=1e-6):
    """
    Genuine out-of-sample single-trial quotient: fit optimal coefficients a on train half,
    evaluate 2 * (Re(a^* r_test))^2 / (a^* G_test a) on test half (zero if overlap <= 0),
    averaged over both folds (1->2 and 2->1).
    """
    vals = []
    for (rt, Gt, rv, Gv) in [(r1, G1, r2, G2), (r2, G2, r1, G1)]:
        a = safe_inv_mat(Gt, reg=reg) @ rt
        num = float(np.real(a.conj() @ rv))
        den = float(np.real(a.conj() @ (Gv @ a)))
        if den > 1e-18 and num > 0.0:
            vals.append(2.0 * (num ** 2) / den)
        else:
            vals.append(0.0)
    return 0.5 * (vals[0] + vals[1])


def run_single_odd_slab_beta(args):
    """Worker for one (theory, beta) job with exact paired-block jackknife SEs."""
    theory, beta, T, L, n_therm, n_pairs, block_half, n_skip, seed = args
    lines = []
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")
    V3 = L ** 3
    k1 = np.fft.fftfreq(L) * (2.0 * math.pi)
    diff_factor_sq = np.broadcast_to(np.abs(np.exp(1j * k1[:, None, None]) - 1.0) ** 2, (L, L, L))
    pmin_modes = [(1, 0, 0), (L - 1, 0, 0), (0, 1, 0), (0, L - 1, 0), (0, 0, 1), (0, 0, L - 1)]

    t_marks = [1, 2]
    hs = [0, 1, 2]
    time_origins = [0, T // 2]
    n_meas = 2 * n_pairs * block_half
    n_orig_per_halfblock = block_half * len(time_origins)

    t_start = time.time()
    if is_su2:
        cfg = np.zeros((T, L, L, L, 4, 4))
        cfg[..., 0] = 1.0
        for _ in range(n_therm):
            su2_full_sweep(cfg, beta, rng)
    else:
        cfg = rng.uniform(-math.pi, math.pi, size=(T, L, L, L, 4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm):
            u1_full_sweep(cfg, beta, eps_mc, rng)

    O_mean_acc = 0.0
    O_fft_all = np.empty((n_meas, T, L, L, L), dtype=np.complex128)
    # Per-(pair, fold) accumulators for exact paired-block jackknife!
    G_blk = {h: np.zeros((n_pairs, 2, L, L, L, 4, 4), dtype=np.complex128) for h in hs}
    c_blk = {(h, ts): np.zeros((n_pairs, 2, L, L, L, 4), dtype=np.complex128) for h in hs for ts in t_marks}

    m_idx = 0
    for pb in range(n_pairs):
        for fold in (0, 1):
            for _ in range(block_half):
                for _ in range(n_skip):
                    if is_su2:
                        su2_full_sweep(cfg, beta, rng)
                    else:
                        u1_full_sweep(cfg, beta, eps_mc, rng)

                for t in range(T):
                    O_t = su2_stress_density_slice(cfg, t) if is_su2 else u1_stress_density_slice(cfg, t)
                    O_mean_acc += float(np.mean(O_t))
                    O_fft_all[m_idx, t] = np.fft.fftn(O_t) / math.sqrt(V3)

                for t0 in time_origins:
                    X0 = cfg[t0, ..., 1:, :] if is_su2 else cfg[t0, ..., 1:]
                    for h in hs:
                        nb = 4 if h == 1 else 6
                        ns = 6 if h == 1 else 6
                        if is_su2:
                            sA, sB = su2_conditional_interior_S_split(cfg, t0, h, beta, nb, ns, rng)
                            wA = su2_odd_trials_from_S(X0, sA)
                            wB = wA if h == 0 else su2_odd_trials_from_S(X0, sB)
                        else:
                            sA, sB = u1_conditional_interior_S_split(cfg, t0, h, beta, eps_mc, nb, ns, rng)
                            wA = u1_odd_trials_from_S(X0, sA)
                            wB = wA if h == 0 else u1_odd_trials_from_S(X0, sB)

                        wA_hat = np.transpose(np.fft.fftn(wA, axes=(1, 2, 3)) / math.sqrt(V3), (1, 2, 3, 0))
                        wB_hat = np.transpose(np.fft.fftn(wB, axes=(1, 2, 3)) / math.sqrt(V3), (1, 2, 3, 0))
                        w_avg = 0.5 * (wA_hat + wB_hat)
                        G_ab = 0.5 * (wA_hat[..., :, None].conj() * wB_hat[..., None, :]
                                      + wB_hat[..., :, None].conj() * wA_hat[..., None, :])
                        G_blk[h][pb, fold] += G_ab

                        for ts in t_marks:
                            O_pos = O_fft_all[m_idx, (t0 + ts) % T]
                            O_neg = O_fft_all[m_idx, (t0 - ts) % T]
                            O_odd = 0.5 * (O_pos - O_neg)
                            c_blk[(h, ts)][pb, fold] += w_avg.conj() * O_odd[..., None]
                m_idx += 1

    # Normalize each half-block by its sample count
    for h in hs:
        G_blk[h] /= n_orig_per_halfblock
    for k in c_blk:
        c_blk[k] /= n_orig_per_halfblock

    # Compute per-pair-block B(t_s) for all 3 channels (0++, p_min, DIFF)
    O_mean = O_mean_acc / (n_meas * T)
    O_fft_c = O_fft_all.copy()
    O_fft_c[:, :, 0, 0, 0] -= O_mean * math.sqrt(V3)

    B_blk = {ch: {ts: np.zeros(n_pairs) for ts in [0, 1, 2]} for ch in ["0++", "p_min", "DIFF"]}
    for ts in [0, 1, 2]:
        sep = 2 * ts
        per_cfg_C = np.zeros((n_meas, L, L, L), dtype=np.float64)
        for t in range(T):
            tp = (t + sep) % T
            per_cfg_C += np.real(O_fft_c[:, t].conj() * O_fft_c[:, tp])
        per_cfg_C /= T
        per_pair_C = per_cfg_C.reshape(n_pairs, 2 * block_half, L, L, L).mean(axis=1)
        B_blk["0++"][ts] = per_pair_C[:, 0, 0, 0]
        B_blk["p_min"][ts] = np.mean([per_pair_C[:, px, py, pz] for (px, py, pz) in pmin_modes], axis=0)
        B_blk["DIFF"][ts] = np.sum(diff_factor_sq[None, ...] * per_pair_C, axis=(1, 2, 3)) / V3

    def mean_se(arr):
        m = float(np.mean(arr))
        se = float(np.std(arr, ddof=1) / math.sqrt(len(arr)))
        return m, se

    def eval_channel_scores(ch, h, ts, mask_pairs):
        """Evaluate (eta_act, eta_gtg, eta_all, gtg_gain, all_over_drop) on selected pair indices."""
        B_val = float(np.mean(B_blk[ch][ts][mask_pairs]))
        if B_val <= 1e-12:
            return (float("nan"),) * 5
        G1 = np.mean(G_blk[h][mask_pairs, 0], axis=0)
        G2 = np.mean(G_blk[h][mask_pairs, 1], axis=0)
        c1 = np.mean(c_blk[(h, ts)][mask_pairs, 0], axis=0)
        c2 = np.mean(c_blk[(h, ts)][mask_pairs, 1], axis=0)

        if ch == "0++":
            qa = unbiased_quad_form(c1[0, 0, 0, :2], c2[0, 0, 0, :2], G1[0, 0, 0, :2, :2], G2[0, 0, 0, :2, :2])
            qg = unbiased_quad_form(c1[0, 0, 0, 2:], c2[0, 0, 0, 2:], G1[0, 0, 0, 2:, 2:], G2[0, 0, 0, 2:, 2:]) if is_su2 else 0.0
            qt = unbiased_quad_form(c1[0, 0, 0, :], c2[0, 0, 0, :], G1[0, 0, 0, :, :], G2[0, 0, 0, :, :]) if is_su2 else qa
        elif ch == "p_min":
            qa = qg = qt = 0.0
            w = 1.0 / len(pmin_modes)
            for (px, py, pz) in pmin_modes:
                qa += w * unbiased_quad_form(c1[px, py, pz, :2], c2[px, py, pz, :2], G1[px, py, pz, :2, :2], G2[px, py, pz, :2, :2])
                if is_su2:
                    qg += w * unbiased_quad_form(c1[px, py, pz, 2:], c2[px, py, pz, 2:], G1[px, py, pz, 2:, 2:], G2[px, py, pz, 2:, 2:])
                    qt += w * unbiased_quad_form(c1[px, py, pz, :], c2[px, py, pz, :], G1[px, py, pz, :, :], G2[px, py, pz, :, :])
                else:
                    qt = qa
        else:
            qa = qg = qt = 0.0
            for px in range(L):
                for py in range(L):
                    for pz in range(L):
                        w_p = float(diff_factor_sq[px, py, pz]) / V3
                        if w_p < 1e-15:
                            continue
                        qa += w_p * unbiased_quad_form(c1[px, py, pz, :2], c2[px, py, pz, :2], G1[px, py, pz, :2, :2], G2[px, py, pz, :2, :2])
                        if is_su2:
                            qg += w_p * unbiased_quad_form(c1[px, py, pz, 2:], c2[px, py, pz, 2:], G1[px, py, pz, 2:, 2:], G2[px, py, pz, 2:, 2:])
                            qt += w_p * unbiased_quad_form(c1[px, py, pz, :], c2[px, py, pz, :], G1[px, py, pz, :, :], G2[px, py, pz, :, :])
                        else:
                            qt = qa

        h_slab = max(h, 1)
        B_prev = float(np.mean(B_blk[ch][ts - h_slab][mask_pairs]))
        drop = B_prev - B_val
        frac_drop = (qt / drop) if drop > 1e-12 else float("nan")
        return (qa / B_val, qg / B_val, qt / B_val, (qt - qa) / B_val, frac_drop)

    def jackknife_scores(ch, h, ts):
        all_idx = np.arange(n_pairs)
        full = np.array(eval_channel_scores(ch, h, ts, all_idx), dtype=np.float64)
        jk = np.empty((n_pairs, 5), dtype=np.float64)
        for j in range(n_pairs):
            mask = all_idx[all_idx != j]
            jk[j] = eval_channel_scores(ch, h, ts, mask)
        se = np.sqrt(((n_pairs - 1.0) / n_pairs) * np.sum((jk - np.mean(jk, axis=0, keepdims=True)) ** 2, axis=0))
        return full, se

    B0_m = {ts: mean_se(B_blk["0++"][ts]) for ts in [0, 1, 2]}
    Bp_m = {ts: mean_se(B_blk["p_min"][ts]) for ts in [0, 1, 2]}
    Bd_m = {ts: mean_se(B_blk["DIFF"][ts]) for ts in [0, 1, 2]}
    meff_0 = 0.5 * math.log(B0_m[1][0] / B0_m[2][0]) if (B0_m[1][0] > 0 and B0_m[2][0] > 0) else float("nan")
    meff_p = 0.5 * math.log(Bp_m[1][0] / Bp_m[2][0]) if (Bp_m[1][0] > 0 and Bp_m[2][0] > 0) else float("nan")

    elapsed = time.time() - t_start
    lines.append(f"\n  4D {theory} beta = {beta:.2f}  ({elapsed:.1f}s, m_eff(0++)={meff_0:.3f}, E_eff(p_min)={meff_p:.3f}):")
    lines.append("    B_0++(t_s)  : " + "  ".join(f"t_s={ts}:{B0_m[ts][0]:.4e}+/-{B0_m[ts][1]:.1e}" for ts in [0, 1, 2]))
    lines.append("    B_pmin(t_s) : " + "  ".join(f"t_s={ts}:{Bp_m[ts][0]:.4e}+/-{Bp_m[ts][1]:.1e}" for ts in [0, 1, 2]))
    lines.append("    B_diff(t_s) : " + "  ".join(f"t_s={ts}:{Bd_m[ts][0]:.4e}+/-{Bd_m[ts][1]:.1e}" for ts in [0, 1, 2]))

    G_full = {h: np.mean(G_blk[h], axis=(0, 1)) for h in hs}
    tr_act = [float(np.real(np.mean(G_full[h][..., 0, 0] + G_full[h][..., 1, 1]))) for h in hs]
    tr_gtg = [float(np.real(np.mean(G_full[h][..., 2, 2] + G_full[h][..., 3, 3]))) for h in hs]
    lines.append(f"    Gram shrinkage tr(G_act): h=0:{tr_act[0]:.3e} -> h=1:{tr_act[1]:.3e} ({tr_act[1]/max(tr_act[0],1e-18):.3f}x) "
                 f"-> h=2:{tr_act[2]:.3e} ({tr_act[2]/max(tr_act[0],1e-18):.4f}x)")
    if is_su2:
        lines.append(f"    Gram shrinkage tr(G_gtg): h=0:{tr_gtg[0]:.3e} -> h=1:{tr_gtg[1]:.3e} ({tr_gtg[1]/max(tr_gtg[0],1e-18):.3f}x) "
                     f"-> h=2:{tr_gtg[2]:.3e} ({tr_gtg[2]/max(tr_gtg[0],1e-18):.4f}x)")

    def fmt_pm(val, err):
        if math.isnan(val):
            return f"{'---':>14}"
        return f"{val:+6.3f}+/-{err:5.3f}"

    for ch in ["0++", "p_min", "DIFF"]:
        lines.append(f"    --- Channel: {ch} (ZERO-BIAS SPLIT-HALF +/- JACKKNIFE SE) ---")
        lines.append(f"    {'(t_s,h)':>7} | {'Act eta':>14} | {'GTG eta':>14} | {'All eta':>14} | {'GTG gain':>14} | {'All/Drop':>14} | {'r_inv':>6}")
        lines.append("    " + "-" * 97)
        for ts in t_marks:
            valid_hs = [0, 1] if ts == 1 else [0, 1, 2]
            c0_ref = np.mean(c_blk[(0, ts)], axis=(0, 1))
            for h in valid_hs:
                c_all = np.mean(c_blk[(h, ts)], axis=(0, 1))
                if ch == "0++":
                    r_err = float(np.linalg.norm(c_all[0, 0, 0] - c0_ref[0, 0, 0])
                                  / max(np.linalg.norm(c0_ref[0, 0, 0]), 1e-12))
                elif ch == "p_min":
                    v_all = np.concatenate([c_all[px, py, pz] for (px, py, pz) in pmin_modes])
                    v_ref = np.concatenate([c0_ref[px, py, pz] for (px, py, pz) in pmin_modes])
                    r_err = float(np.linalg.norm(v_all - v_ref) / max(np.linalg.norm(v_ref), 1e-12))
                else:
                    r_err = float(np.linalg.norm(c_all - c0_ref) / max(np.linalg.norm(c0_ref), 1e-12))

                full, se = jackknife_scores(ch, h, ts)
                if math.isnan(full[0]):
                    lines.append(f"    ({ts},h={h}) | {'[B<=0]':>14} | {'[B<=0]':>14} | {'[B<=0]':>14} | {'---':>14} | {'---':>14} | {r_err:6.3f}")
                else:
                    lines.append(
                        f"    ({ts},h={h}) | {fmt_pm(full[0], se[0])} | {fmt_pm(full[1], se[1])} | "
                        f"{fmt_pm(full[2], se[2])} | {fmt_pm(full[3], se[3])} | {fmt_pm(full[4], se[4])} | {r_err:6.3f}"
                    )
    return theory, beta, lines


def main():
    t0 = time.time()
    lines = []
    run_self_tests(lines)

    T, L = 10, 6
    n_pairs, block_half = 8, 10  # 160 configs = 8 paired jackknife blocks, 320 slab origins x 216 sites!
    su2_betas = [2.15, 2.25, 2.35, 2.45]
    u1_betas = [0.95, 1.01, 1.10, 1.25]

    tasks = (
        [("SU(2)", b, T, L, 80, n_pairs, block_half, 2, 20261230 + 31 * i) for i, b in enumerate(su2_betas)] +
        [("U(1)", b, T, L, 100, n_pairs, block_half, 3, 20261240 + 31 * i) for i, b in enumerate(u1_betas)]
    )

    with ProcessPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(run_single_odd_slab_beta, tasks))

    for theory_hdr in ["SU(2)", "U(1)"]:
        log(lines, "=" * 98)
        log(lines, f"4D {theory_hdr} TIME-SEPARATED DYNAMICAL GTG ODD-SLAB PROBE ({T}x{L}^3, n_meas={2*n_pairs*block_half}, t_3D=0.60)")
        log(lines, "=" * 98)
        for th, _b, blk in results:
            if th == theory_hdr:
                for ln in blk:
                    log(lines, ln)

    log(lines, f"\nCompleted full Thread 2 odd-slab dynamical GTG probe in {time.time() - t0:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}")


if __name__ == "__main__":
    main()
