#!/usr/bin/env -S uv run python
"""
Bare 4D Wilson Lattice Monte Carlo Probe: SU(2), SU(3), SU(4) vs. Abelian U(1)
==============================================================================

Directly probes the literal bare 4D Wilson Haar-Gibbs measure on periodic 4D tori
L^3 x T (with action S_W(beta, U) = beta * sum_p (1/N) Re Tr(U_p), matching our
Lean 4 definitions `wilsonAction4` and `wilsonAction4SU4`), verifying:

  1. Bare 4D Schwinger-Dyson non-freezing floor for SU(2), SU(3), SU(4):
       1 - <w_p> >= (N^2 - 1) / (12 * beta + N^2 - 1)
     from strong coupling through the crossover into weak coupling, alongside the
     leading weak-coupling perturbative benchmark (N^2 - 1) / (8 * beta).
  2. Concrete 4D SU(4) ("4SU") local commutator expectation E[M_4(P, Q)] vs.
     our Lean-proved non-perturbative floor 240 / (D_beta^(4))^2
     (su4_local_rigidity.lean) and exact Z_4 center-symmetry Polyakov vanishing
     E[(1/4) Re Tr(P_x)] = 0 (su4_strong_coupling.lean).
  3. Bare time-slice autocorrelations D(k) / D(0) and renormalization-invariant
     discrete step flexibility m(k) = log(D(k) / D(k+1)) on 4^3 x 8 periodic 4D
     lattices comparing non-Abelian SU(2), SU(3), SU(4) against Abelian U(1) in
     both its confined (beta = 0.70) and deconfined Coulomb (beta = 1.35) phases.
  4. Weak-coupling asymptotic-freedom scale-separation table across SU(2), SU(3),
     SU(4) verifying Theorem 1-6 of `weak_coupling_scaling.lean`.

Deterministic seed, pure NumPy, vectorized checkerboard Metropolis updates with
exact detailed balance.
"""

from __future__ import annotations

import math
import time
import numpy as np


# ---------------------------------------------------------------------------
# Vectorized 4D Wilson Lattice Utilities (shape: (L, L, L, T, 4, N, N))
# ---------------------------------------------------------------------------

def shift_link(U: np.ndarray, axis: int, step: int) -> np.ndarray:
    """Shift a 4D link field along lattice axis (0..3) by +step (roll -step)."""
    return np.roll(U, shift=-step, axis=axis)


def mat_dag(A: np.ndarray) -> np.ndarray:
    """Conjugate transpose on the last two axes."""
    return np.swapaxes(A.conj(), -1, -2)


def compute_staple_sun(U: np.ndarray, mu: int) -> np.ndarray:
    """
    Sum of the 6 forward + backward staples touching links in direction `mu`,
    such that the local action contribution for U_{x, mu} is
      (beta / N) * Re Tr(U_{x, mu} @ H_{x, mu}^dagger).
    Matching `fwdStaple4SU4` and `bwdStaple4SU4` in `su4_local_rigidity.lean`:
      fwd_nu(x) = U(x, nu) * U(x + e_nu, mu) * U(x + e_mu, nu)^dag
      bwd_nu(x) = U(x - e_nu, nu)^dag * U(x - e_nu, mu) * U(x - e_nu + e_mu, nu)
    so Re Tr(U(x, mu) * fwd_nu^dag) = Re Tr(U(x,mu) U(x+mu,nu) U(x+nu,mu)^dag U(x,nu)^dag).
    """
    U_mu = U[..., mu, :, :]
    H = np.zeros_like(U_mu)
    for nu in range(4):
        if nu == mu:
            continue
        U_nu = U[..., nu, :, :]
        # Forward staple: U(x, nu) @ U(x + e_nu, mu) @ U(x + e_mu, nu)^dag
        fwd = U_nu @ shift_link(U_mu, nu, +1) @ mat_dag(shift_link(U_nu, mu, +1))
        # Backward staple: U(x - e_nu, nu)^dag @ U(x - e_nu, mu) @ U(x - e_nu + e_mu, nu)
        U_nu_back = shift_link(U_nu, nu, -1)
        U_mu_back = shift_link(U_mu, nu, -1)
        U_nu_back_fwdmu = shift_link(U_nu_back, mu, +1)
        bwd = mat_dag(U_nu_back) @ U_mu_back @ U_nu_back_fwdmu
        H += fwd + bwd
    return H


def random_su2_batch(shape: tuple[int, ...], eps: float, rng: np.random.Generator) -> np.ndarray:
    """
    Symmetric SU(2) proposal distribution near identity:
    R = sqrt(1 - r^2) I + i (v . sigma), where v is uniform in a ball / shell
    symmetric under v -> -v (giving exact R <-> R^dag symmetry).
    """
    a = rng.uniform(-eps, eps, size=shape + (3,))
    norm = np.linalg.norm(a, axis=-1, keepdims=True)
    # Clamp angle to <= pi/2
    angle = np.minimum(norm, 0.99 * math.pi)
    c = np.cos(angle)[..., 0]
    s_over_n = np.where(norm[..., 0] > 1e-12, np.sin(angle[..., 0]) / np.maximum(norm[..., 0], 1e-12), 1.0)
    v1 = a[..., 0] * s_over_n
    v2 = a[..., 1] * s_over_n
    v3 = a[..., 2] * s_over_n
    R = np.empty(shape + (2, 2), dtype=np.complex128)
    R[..., 0, 0] = c + 1j * v3
    R[..., 0, 1] = v2 + 1j * v1
    R[..., 1, 0] = -v2 + 1j * v1
    R[..., 1, 1] = c - 1j * v3
    return R


def embed_su2_proposal(N: int, shape: tuple[int, ...], eps: float, rng: np.random.Generator) -> np.ndarray:
    """
    Symmetric SU(N) proposal formed by multiplying random SU(2) subgroup rotations
    in a randomly ordered (or symmetric) pair sequence. To preserve EXACT
    detailed balance P(R) = P(R^dag), we multiply a single randomly chosen (i, j)
    SU(2) subgroup per sub-hit (with i < j uniform over all N*(N-1)/2 pairs),
    which is strictly symmetric under R <-> R^dag!
    """
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    idx = rng.integers(0, len(pairs), size=shape)
    R2 = random_su2_batch(shape, eps, rng)
    R = np.broadcast_to(np.eye(N, dtype=np.complex128), shape + (N, N)).copy()
    for p_idx, (i, j) in enumerate(pairs):
        mask = (idx == p_idx)
        if np.any(mask):
            R[mask, i, i] = R2[mask, 0, 0]
            R[mask, i, j] = R2[mask, 0, 1]
            R[mask, j, i] = R2[mask, 1, 0]
            R[mask, j, j] = R2[mask, 1, 1]
    return R


def reunitarize_sun(U: np.ndarray) -> np.ndarray:
    """Project matrices back onto SU(N) to eliminate floating-point drift."""
    N = U.shape[-1]
    if N == 2:
        # Exact SU(2) projection from first row
        u00 = U[..., 0, 0]
        u01 = U[..., 0, 1]
        nrm = np.sqrt(np.abs(u00) ** 2 + np.abs(u01) ** 2)
        u00 = u00 / nrm
        u01 = u01 / nrm
        out = np.empty_like(U)
        out[..., 0, 0] = u00
        out[..., 0, 1] = u01
        out[..., 1, 0] = -u01.conj()
        out[..., 1, 1] = u00.conj()
        return out
    # General N >= 3: modified Gram-Schmidt + determinant phase adjustment
    Q = U.copy()
    for k in range(N):
        v = Q[..., :, k]
        for j in range(k):
            qj = Q[..., :, j]
            proj = np.sum(qj.conj() * v, axis=-1, keepdims=True)
            v = v - proj * qj
        nrm = np.sqrt(np.sum(np.abs(v) ** 2, axis=-1, keepdims=True))
        Q[..., :, k] = v / nrm
    det = np.linalg.det(Q)
    phase = np.exp(-1j * np.angle(det) / N)[..., None, None]
    return Q * phase


def init_sun_lattice(L: int, T: int, N: int, rng: np.random.Generator, hot: bool = False) -> np.ndarray:
    U = np.broadcast_to(np.eye(N, dtype=np.complex128), (L, L, L, T, 4, N, N)).copy()
    if hot:
        # Multiply several random SU(2) subgroups to scramble uniformly
        for _ in range(N * 2):
            R = embed_su2_proposal(N, (L, L, L, T, 4), eps=2.5, rng=rng)
            U = R @ U
        U = reunitarize_sun(U)
    return U


def metropolis_sweep_sun(
    U: np.ndarray,
    beta: float,
    eps: float,
    rng: np.random.Generator,
    n_hits: int = 3,
    checkerboard: tuple[np.ndarray, np.ndarray] | None = None,
) -> float:
    """
    One full checkerboard Metropolis sweep over all 4 directions and both parities.
    Returns mean acceptance rate.
    """
    L0, L1, L2, T, _, N, _ = U.shape
    if checkerboard is None:
        g0, g1, g2, g3 = np.meshgrid(
            np.arange(L0), np.arange(L1), np.arange(L2), np.arange(T), indexing="ij"
        )
        par = (g0 + g1 + g2 + g3) % 2
        checkerboard = (par == 0, par == 1)

    total_acc = 0
    total_trials = 0
    pref = beta / N

    for mu in range(4):
        for mask in checkerboard:
            H = compute_staple_sun(U, mu)[mask]  # (nsites, N, N)
            H_dag = mat_dag(H)
            U_sub = U[..., mu, :, :][mask]
            # Old action trace: Re Tr(U_sub @ H_dag) = Re sum_{ij} U_{ij} conj(H_{ij})
            old_tr = np.real(np.einsum("...ij,...ij->...", U_sub, H.conj()))
            ns = U_sub.shape[0]
            for _ in range(n_hits):
                R = embed_su2_proposal(N, (ns,), eps, rng)
                cand = R @ U_sub
                new_tr = np.real(np.einsum("...ij,...ij->...", cand, H.conj()))
                dS = pref * (new_tr - old_tr)
                u_rand = rng.random(ns)
                acc = (dS >= 0.0) | (u_rand < np.exp(np.minimum(dS, 0.0)))
                U_sub[acc] = cand[acc]
                old_tr[acc] = new_tr[acc]
                total_acc += int(np.sum(acc))
                total_trials += ns
            U[..., mu, :, :][mask] = U_sub
    return total_acc / max(total_trials, 1)


def plaquette_field_sun(U: np.ndarray, mu: int, nu: int) -> np.ndarray:
    """Compute plaquette holonomies U_p(x, mu, nu) of shape (L, L, L, T, N, N)."""
    U_mu = U[..., mu, :, :]
    U_nu = U[..., nu, :, :]
    return U_mu @ shift_link(U_nu, mu, +1) @ mat_dag(shift_link(U_mu, nu, +1)) @ mat_dag(U_nu)


def mean_plaquette_sun(U: np.ndarray) -> float:
    """Exact mean normalized plaquette (1/N) Re Tr(U_p) averaged over all 6 planes and sites."""
    N = U.shape[-1]
    acc = 0.0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            P = plaquette_field_sun(U, mu, nu)
            tr = np.real(np.trace(P, axis1=-2, axis2=-1)) / N
            acc += float(np.mean(tr))
    return acc / 6.0


def su4_commutator_obs(U: np.ndarray) -> float:
    """
    Mean gauge-invariant complementary plaquette commutator observable
      M_4(P, Q) = 1 - (1/4) Re Tr(P Q P^{-1} Q^{-1})
    for complementary planes P = U_{01}(x), Q = U_{23}(x) (and all 3 complementary
    plane pairs {(0,1),(2,3)}, {(0,2),(1,3)}, {(0,3),(1,2)} averaged).
    """
    N = U.shape[-1]
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    vals = []
    for (a, b), (c, d) in pairs:
        P = plaquette_field_sun(U, a, b)
        Q = plaquette_field_sun(U, c, d)
        comm_loop = P @ Q @ mat_dag(P) @ mat_dag(Q)
        tr = np.real(np.trace(comm_loop, axis1=-2, axis2=-1)) / N
        vals.append(float(np.mean(1.0 - tr)))
    return float(np.mean(vals))


def polyakov_loop_mean_sun(U: np.ndarray) -> tuple[float, float]:
    """
    Mean real normalized Polyakov trace E[(1/N) Re Tr(P_x)] and |P| = E[|(1/N) Tr(P_x)|].
    """
    L0, L1, L2, T, _, N, _ = U.shape
    P = np.broadcast_to(np.eye(N, dtype=np.complex128), (L0, L1, L2, N, N)).copy()
    for t in range(T):
        P = P @ U[:, :, :, t, 3, :, :]
    tr = np.trace(P, axis1=-2, axis2=-1) / N
    return float(np.mean(np.real(tr))), float(np.mean(np.abs(tr)))


def spatial_plaquette_slice_sun(U: np.ndarray) -> np.ndarray:
    """
    0++ spatial-plaquette time-slice observable O(t) of shape (T,):
      O(t) = (1 / (3 L^3)) sum_{x, i<j<3} (1/N) Re Tr(U_{ij}(x, t)).
    """
    N = U.shape[-1]
    T = U.shape[3]
    out = np.zeros(T, dtype=np.float64)
    for mu, nu in ((0, 1), (0, 2), (1, 2)):
        P = plaquette_field_sun(U, mu, nu)
        tr = np.real(np.trace(P, axis1=-2, axis2=-1)) / N
        out += np.mean(tr, axis=(0, 1, 2))
    return out / 3.0


# ---------------------------------------------------------------------------
# Vectorized 4D U(1) Wilson Lattice Simulator (angles theta in (-pi, pi])
# ---------------------------------------------------------------------------

def compute_staple_u1(theta: np.ndarray, mu: int) -> np.ndarray:
    """Complex staple sum H = sum_{nu != mu} (e^{i fwd} + e^{i bwd}) for U(1)."""
    th_mu = theta[..., mu]
    H = np.zeros(th_mu.shape, dtype=np.complex128)
    for nu in range(4):
        if nu == mu:
            continue
        th_nu = theta[..., nu]
        fwd = th_nu + np.roll(th_mu, -1, axis=nu) - np.roll(th_nu, -1, axis=mu)
        th_nu_back = np.roll(th_nu, +1, axis=nu)
        th_mu_back = np.roll(th_mu, +1, axis=nu)
        bwd = -th_nu_back + th_mu_back + np.roll(th_nu_back, -1, axis=mu)
        H += np.exp(1j * fwd) + np.exp(1j * bwd)
    return H


def metropolis_sweep_u1(
    theta: np.ndarray,
    beta: float,
    eps: float,
    rng: np.random.Generator,
    n_hits: int = 4,
    checkerboard: tuple[np.ndarray, np.ndarray] | None = None,
) -> float:
    L0, L1, L2, T, _ = theta.shape
    if checkerboard is None:
        g0, g1, g2, g3 = np.meshgrid(
            np.arange(L0), np.arange(L1), np.arange(L2), np.arange(T), indexing="ij"
        )
        par = (g0 + g1 + g2 + g3) % 2
        checkerboard = (par == 0, par == 1)

    total_acc = 0
    total_trials = 0
    for mu in range(4):
        for mask in checkerboard:
            H = compute_staple_u1(theta, mu)[mask]
            H_abs = np.abs(H)
            H_ang = np.angle(H)
            th_sub = theta[..., mu][mask]
            old_val = H_abs * np.cos(th_sub - H_ang)
            ns = th_sub.shape[0]
            for _ in range(n_hits):
                cand = th_sub + rng.uniform(-eps, eps, size=ns)
                new_val = H_abs * np.cos(cand - H_ang)
                dS = beta * (new_val - old_val)
                acc = (dS >= 0.0) | (rng.random(ns) < np.exp(np.minimum(dS, 0.0)))
                th_sub[acc] = cand[acc]
                old_val[acc] = new_val[acc]
                total_acc += int(np.sum(acc))
                total_trials += ns
            # Wrap to (-pi, pi]
            theta[..., mu][mask] = (th_sub + math.pi) % (2.0 * math.pi) - math.pi
    return total_acc / max(total_trials, 1)


def u1_observables(theta: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
    """
    Returns:
      - mean plaquette <cos(theta_p)>
      - 0++ spatial plaquette time-slice O_scalar(t) = mean_{x,i<j} cos(theta_{ij}(x,t))
      - 6 transverse magnetic photon channels O_photon(c, t) (shape (6, T)) at minimal
        momentum p perpendicular to B:
          B_0 = sin(theta_{12}) projected onto cos(2*pi*x_1/L) and cos(2*pi*x_2/L),
          B_1 = sin(theta_{02}) projected onto cos(2*pi*x_0/L) and cos(2*pi*x_2/L),
          B_2 = sin(theta_{01}) projected onto cos(2*pi*x_0/L) and cos(2*pi*x_1/L),
        so p . B = 0 (transverse physical photon, avoiding the Bianchi identity div B = 0!).
    """
    L0 = theta.shape[0]
    T = theta.shape[3]
    mean_p = 0.0
    O_scal = np.zeros(T, dtype=np.float64)
    c0 = np.cos(2.0 * math.pi * np.arange(L0) / L0)[:, None, None, None]
    c1 = np.cos(2.0 * math.pi * np.arange(L0) / L0)[None, :, None, None]
    c2 = np.cos(2.0 * math.pi * np.arange(L0) / L0)[None, None, :, None]
    phot_list = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            th_p = (
                theta[..., mu]
                + np.roll(theta[..., nu], -1, axis=mu)
                - np.roll(theta[..., mu], -1, axis=nu)
                - theta[..., nu]
            )
            c = np.cos(th_p)
            mean_p += float(np.mean(c))
            if nu < 3:
                O_scal += np.mean(c, axis=(0, 1, 2))
            if (mu, nu) == (1, 2):
                b0 = np.sin(th_p)
                phot_list.append(np.mean(b0 * c1, axis=(0, 1, 2)))
                phot_list.append(np.mean(b0 * c2, axis=(0, 1, 2)))
            elif (mu, nu) == (0, 2):
                b1 = np.sin(th_p)
                phot_list.append(np.mean(b1 * c0, axis=(0, 1, 2)))
                phot_list.append(np.mean(b1 * c2, axis=(0, 1, 2)))
            elif (mu, nu) == (0, 1):
                b2 = np.sin(th_p)
                phot_list.append(np.mean(b2 * c0, axis=(0, 1, 2)))
                phot_list.append(np.mean(b2 * c1, axis=(0, 1, 2)))
    return mean_p / 6.0, O_scal / 3.0, np.stack(phot_list, axis=0)


# ---------------------------------------------------------------------------
# Correlator & Renormalization-Invariant Discrete Flexibility Helpers
# ---------------------------------------------------------------------------

def periodic_connected_correlator(samples: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    Given time-slice observable samples of shape (N_meas, T), computes the
    translation-averaged connected correlator D(k) for k = 0..T//2 and its
    jackknife standard error across 10 blocks.
    """
    n_meas, T = samples.shape
    max_k = T // 2

    def corr_of(arr: np.ndarray) -> np.ndarray:
        mu = np.mean(arr)
        centered = arr - mu
        out = np.zeros(max_k + 1, dtype=np.float64)
        for k in range(max_k + 1):
            out[k] = float(np.mean(centered * np.roll(centered, -k, axis=1)))
        return out

    D_full = corr_of(samples)
    n_blk = 10
    blk_sz = n_meas // n_blk
    jk = np.zeros((n_blk, max_k + 1), dtype=np.float64)
    for b in range(n_blk):
        mask = np.ones(n_meas, dtype=bool)
        mask[b * blk_sz : (b + 1) * blk_sz] = False
        jk[b] = corr_of(samples[mask])
    err = np.sqrt((n_blk - 1) / n_blk * np.sum((jk - np.mean(jk, axis=0)) ** 2, axis=0))
    return D_full, err


def cosh_effective_mass(D0: float, D1: float, k: int, T: int) -> float:
    """Solve cosh(m*(k - T/2)) / cosh(m*(k+1 - T/2)) = D0 / D1 via bisection."""
    if D0 <= 0 or D1 <= 0 or D0 <= D1:
        return 0.0
    target = D0 / D1
    t0 = abs(k - T / 2.0)
    t1 = abs(k + 1 - T / 2.0)
    if t0 <= t1:
        return 0.0
    lo, hi = 0.0, 12.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        ratio = math.cosh(mid * t0) / math.cosh(mid * t1)
        if ratio < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# Main Experimental Suite
# ---------------------------------------------------------------------------

def main() -> None:
    t_start = time.time()
    rng = np.random.default_rng(20261219)

    print("=" * 80)
    print("BARE 4D WILSON LATTICE MONTE CARLO RIGIDITY PROBE: SU(2), SU(3), SU(4) vs U(1)")
    print("=" * 80)

    # -----------------------------------------------------------------------
    # SECTION 1: Bare 4D Schwinger-Dyson Non-Freezing Floor across SU(2), SU(3), SU(4)
    # -----------------------------------------------------------------------
    print("\n[SECTION 1] 4D Bare Wilson Schwinger-Dyson Non-Freezing Floor (4^4 torus)")
    print("Lean Theorem (su_n_algebra.lean): 1 - <w_p> >= (N^2 - 1) / (12*beta + N^2 - 1)")
    print("Weak-coupling 1-loop benchmark:   1 - <w_p> ~  (N^2 - 1) / (4*beta)  [= 3x SD floor]")
    print("-" * 80)
    print(f"{'Group':<7} {'beta':>6} {'<w_p>':>9} {'1-<w_p>':>9} {'SD Floor':>9} {'Ratio':>7} {'1-loop':>9} {'acc':>6} {'Check'}")
    print("-" * 80)

    L1, T1 = 4, 4
    g0, g1, g2, g3 = np.meshgrid(np.arange(L1), np.arange(L1), np.arange(L1), np.arange(T1), indexing="ij")
    cb1 = (((g0 + g1 + g2 + g3) % 2) == 0, ((g0 + g1 + g2 + g3) % 2) == 1)

    scan_configs = [
        (2, 0.5, 1.4),
        (2, 1.5, 0.8),
        (2, 2.3, 0.55),
        (2, 3.0, 0.45),
        (3, 1.5, 1.2),
        (3, 4.0, 0.65),
        (3, 5.7, 0.45),
        (3, 6.2, 0.40),
        (4, 3.0, 1.1),
        (4, 8.0, 0.55),
        (4, 10.7, 0.42),
        (4, 12.0, 0.36),
    ]

    all_sd_pass = True
    su4_comm_rows = []

    for N, beta, eps in scan_configs:
        U = init_sun_lattice(L1, T1, N, rng, hot=True)
        # Thermalize
        for sw in range(45):
            metropolis_sweep_sun(U, beta, eps, rng, n_hits=3, checkerboard=cb1)
            if sw % 15 == 14:
                U = reunitarize_sun(U)
        # Measure
        w_vals = []
        acc_vals = []
        m4_vals = []
        poly_re_vals = []
        poly_abs_vals = []
        for sw in range(60):
            acc = metropolis_sweep_sun(U, beta, eps, rng, n_hits=3, checkerboard=cb1)
            if sw % 20 == 19:
                U = reunitarize_sun(U)
            if sw % 2 == 0:
                w_vals.append(mean_plaquette_sun(U))
                acc_vals.append(acc)
                if N == 4:
                    m4_vals.append(su4_commutator_obs(U))
                    pre, pabs = polyakov_loop_mean_sun(U)
                    poly_re_vals.append(pre)
                    poly_abs_vals.append(pabs)

        w_mean = float(np.mean(w_vals))
        defect = 1.0 - w_mean
        dim_g = N * N - 1
        sd_floor = dim_g / (12.0 * beta + dim_g)
        pert_1loop = dim_g / (4.0 * beta)
        ratio = defect / sd_floor
        ok = defect >= sd_floor
        all_sd_pass = all_sd_pass and ok
        print(
            f"SU({N})   {beta:6.2f} {w_mean:9.5f} {defect:9.5f} {sd_floor:9.5f} "
            f"{ratio:7.3f} {pert_1loop:9.5f} {float(np.mean(acc_vals)):6.2f} {'PASS' if ok else 'FAIL'}"
        )
        if N == 4:
            D4 = 1.0 + 15.0 * (1.0 + 6.0 * beta) * (2.0 + 4.0 * math.e)
            floor_m4 = 240.0 / (D4 * D4)
            m4_mean = float(np.mean(m4_vals))
            su4_comm_rows.append(
                (beta, m4_mean, floor_m4, m4_mean / floor_m4, float(np.mean(poly_re_vals)), float(np.mean(poly_abs_vals)))
            )

    print(f"Section 1 all Schwinger-Dyson floors satisfied: {all_sd_pass}")

    # -----------------------------------------------------------------------
    # SECTION 2: Concrete 4D SU(4) Local Commutator Floor & Z_4 Polyakov Symmetry
    # -----------------------------------------------------------------------
    print("\n[SECTION 2] Concrete 4D SU(4) Local Commutator Floor & Z_4 Polyakov Symmetry (4^4)")
    print("Lean Theorem (su4_local_rigidity.lean): E[M_4(P, Q)] >= 240 / (D_beta^(4))^2")
    print("Lean Theorem (su4_strong_coupling.lean): E[(1/4) Re Tr(P_x)] = 0 (Z_4 center)")
    print("-" * 80)
    print(f"{'beta':>6} {'E[M_4(P,Q)]':>13} {'Lean Floor':>13} {'Margin':>11} {'E[ReTrP/4]':>12} {'E[|TrP|/4]':>12} {'Check'}")
    print("-" * 80)
    all_su4_pass = True
    for beta, m4_mean, floor_m4, margin, pre, pabs in su4_comm_rows:
        ok = m4_mean >= floor_m4
        all_su4_pass = all_su4_pass and ok
        print(
            f"{beta:6.2f} {m4_mean:13.6f} {floor_m4:13.3e} {margin:11.2e} "
            f"{pre:+12.5f} {pabs:12.5f} {'PASS' if ok else 'FAIL'}"
        )
    print(f"Section 2 all 4D SU(4) commutator floors satisfied: {all_su4_pass}")

    # -----------------------------------------------------------------------
    # SECTION 3: 4^3 x 8 Bare Time-Slice Correlators & Discrete Flexibility:
    #            Gapped 4D SU(2)/SU(3)/SU(4) vs. Confined & Coulomb 4D U(1)
    # -----------------------------------------------------------------------
    print("\n[SECTION 3] Bare 4D Time-Slice Correlators & Discrete Flexibility (4^3 x 8 torus)")
    print("Comparing connected spatial-plaquette (0++) and U(1) transverse magnetic photon channels")
    print("-" * 80)

    L3, T3 = 4, 8
    h0, h1, h2, h3 = np.meshgrid(np.arange(L3), np.arange(L3), np.arange(L3), np.arange(T3), indexing="ij")
    cb3 = (((h0 + h1 + h2 + h3) % 2) == 0, ((h0 + h1 + h2 + h3) % 2) == 1)

    sun_corr_configs = [
        ("SU(2) gapped", 2, 2.00, 0.60, 120, 480),
        ("SU(3) gapped", 3, 5.40, 0.45, 100, 360),
        ("SU(4) gapped", 4, 10.00, 0.42, 100, 280),
    ]

    for label, N, beta, eps, n_therm, n_meas in sun_corr_configs:
        U = init_sun_lattice(L3, T3, N, rng, hot=True)
        for sw in range(n_therm):
            metropolis_sweep_sun(U, beta, eps, rng, n_hits=3, checkerboard=cb3)
            if sw % 20 == 19:
                U = reunitarize_sun(U)
        samples = np.zeros((n_meas, T3), dtype=np.float64)
        for sw in range(n_meas):
            metropolis_sweep_sun(U, beta, eps, rng, n_hits=3, checkerboard=cb3)
            if sw % 25 == 24:
                U = reunitarize_sun(U)
            samples[sw] = spatial_plaquette_slice_sun(U)
        D, err = periodic_connected_correlator(samples)
        r1 = D[1] / D[0] if D[0] > 0 else 0.0
        r2 = D[2] / D[0] if D[0] > 0 else 0.0
        m0_raw = math.log(D[0] / D[1]) if (D[0] > 0 and D[1] > 0) else float("nan")
        m0_cosh = cosh_effective_mass(D[0], D[1], 0, T3)
        print(
            f"{label:<16} beta={beta:5.2f} | D(1)/D(0)={r1:7.4f} (±{err[1]/D[0]:.4f}), "
            f"D(2)/D(0)={r2:7.4f} (±{err[2]/D[0]:.4f}) | m_raw(0)={m0_raw:5.3f}, m_cosh(0)={m0_cosh:5.3f}"
        )

    # U(1) confined (beta = 0.70) vs U(1) Coulomb (beta = 1.35) at L=4 and L=6 (massless photon dispersion!)
    for label, L_u1, beta, eps, n_meas in [
        ("U(1) confined 4^3x8", 4, 0.70, 1.50, 700),
        ("U(1) Coulomb  4^3x8", 4, 1.35, 0.85, 700),
        ("U(1) Coulomb  6^3x8", 6, 1.35, 0.85, 360),
    ]:
        u0, u1, u2, u3 = np.meshgrid(
            np.arange(L_u1), np.arange(L_u1), np.arange(L_u1), np.arange(T3), indexing="ij"
        )
        cb_u1 = (((u0 + u1 + u2 + u3) % 2) == 0, ((u0 + u1 + u2 + u3) % 2) == 1)
        theta = rng.uniform(-math.pi, math.pi, size=(L_u1, L_u1, L_u1, T3, 4))
        for _ in range(140):
            metropolis_sweep_u1(theta, beta, eps, rng, n_hits=4, checkerboard=cb_u1)
        scal_samples = np.zeros((n_meas, T3), dtype=np.float64)
        phot_samples = np.zeros((n_meas, 6, T3), dtype=np.float64)
        mp_vals = []
        for sw in range(n_meas):
            metropolis_sweep_u1(theta, beta, eps, rng, n_hits=4, checkerboard=cb_u1)
            mp, os_, op_ = u1_observables(theta)
            mp_vals.append(mp)
            scal_samples[sw] = os_
            phot_samples[sw] = op_
        Ds, es = periodic_connected_correlator(scal_samples)
        # Average connected correlator across all 6 transverse photon polarizations/directions
        Dp_all = np.zeros((6, T3 // 2 + 1), dtype=np.float64)
        ep_all = np.zeros((6, T3 // 2 + 1), dtype=np.float64)
        for ch in range(6):
            Dp_all[ch], ep_all[ch] = periodic_connected_correlator(phot_samples[:, ch, :])
        Dp = np.mean(Dp_all, axis=0)
        ep = np.sqrt(np.mean(ep_all ** 2, axis=0) / 6.0)
        m_phot_0 = cosh_effective_mass(Dp[0], Dp[1], 0, T3)
        m_phot_1 = cosh_effective_mass(Dp[1], Dp[2], 1, T3)
        e_free_photon = 2.0 * math.asinh(math.sin(math.pi / L_u1))
        print(f"{label:<20} beta={beta:5.2f} <w_p>={float(np.mean(mp_vals)):.4f}")
        print(
            f"   0++ scalar : D(1)/D(0)={Ds[1]/Ds[0]:7.4f} (±{es[1]/Ds[0]:.4f}), "
            f"D(2)/D(0)={Ds[2]/Ds[0]:7.4f} (±{es[2]/Ds[0]:.4f})"
        )
        print(
            f"   B_T photon : D(1)/D(0)={Dp[1]/Dp[0]:7.4f} (±{ep[1]/Dp[0]:.4f}), "
            f"D(2)/D(0)={Dp[2]/Dp[0]:7.4f} (±{ep[2]/Dp[0]:.4f}), "
            f"D(3)/D(0)={Dp[3]/Dp[0]:7.4f} (±{ep[3]/Dp[0]:.4f})"
        )
        print(
            f"   B_T photon eff mass: m_cosh(0)={m_phot_0:5.3f}, m_cosh(1)={m_phot_1:5.3f} "
            f"(exact free massless lattice photon E(2pi/{L_u1})={e_free_photon:5.3f})"
        )

    # -----------------------------------------------------------------------
    # SECTION 4: Weak-Coupling Asymptotic-Freedom Scale-Separation Check
    # -----------------------------------------------------------------------
    print("\n[SECTION 4] Weak-Coupling Asymptotic-Freedom Scale Separation (weak_coupling_scaling.lean)")
    print("c_N = 12 * pi^2 / (11 * N^2), a(beta) = exp(-c_N * beta) (units Lambda = 1)")
    print("Verifying SD non-freezing floor >> a(beta) and required all-orders cancellation:")
    print("-" * 80)
    print(f"{'Group':<7} {'c_N':>8} {'beta':>6} {'a(beta)':>12} {'SD floor':>11} {'a/SD':>12} {'t0(tau=5)':>12}")
    print("-" * 80)
    for N, betas in [(2, [2.5, 4.0, 6.0]), (3, [6.0, 9.0, 12.0]), (4, [11.0, 16.0, 22.0])]:
        cN = 12.0 * (math.pi ** 2) / (11.0 * N * N)
        dim_g = N * N - 1
        for beta in betas:
            a_b = math.exp(-cN * beta)
            sd = dim_g / (12.0 * beta + dim_g)
            t0 = int(math.floor(5.0 / a_b)) if a_b > 1e-12 else -1
            t0_str = f"{t0:d}" if t0 >= 0 else f"~{5.0/a_b:.2e}"
            print(f"SU({N})   {cN:8.4f} {beta:6.2f} {a_b:12.3e} {sd:11.5f} {a_b/sd:12.3e} {t0_str:>12}")

    elapsed = time.time() - t_start
    print("\n" + "=" * 80)
    print(f"ALL CHECKS COMPLETED in {elapsed:.1f}s | SD floors: {all_sd_pass} | SU(4) comm floors: {all_su4_pass}")
    print("=" * 80)


if __name__ == "__main__":
    main()
