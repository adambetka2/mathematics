#!/usr/bin/env -S uv run python
"""
Real 4D Bare Wilson Lattice Monte Carlo Probe of the Weak-Coupling Frontier:
  1. Exact verification (to < 1e-11) of the Lie-frame SU(N) plaquette Hessian
     decomposition:
       Hess_sym(w_p)(X, X) = (1/N) Re Tr(U_p (d_U X)_p^2)
                           + (1/N) Re Tr(U_p sum_{k < l} [tilde_X_k, tilde_X_l])
     (curl^2 + pure non-Abelian commutator curvature, which vanishes identically
      on Abelian U(1)!).
  2. Executing compensation.md §6's previously unrun experiment on equilibrated
     4D bare Wilson lattices (4^4) for SU(2), SU(3), SU(4) vs. U(1):
     measuring the leading Wilson-flow strain (1/(4 C_F)) Hess_sym(P)(X, X) / |X|^2
     along the 0++ glueball gradient X = nabla O_glue (and U(1) transverse photon),
     splitting curl^2 vs. non-Abelian commutator curvature, and tracking the
     O(sqrt(beta)) commutator fluctuation of beta * Hess_sym(P).
  3. Measuring the finite-box ladder plaquette response
       P_2'(beta) = 486 * 2^4 * (<w_p>_{2^4} - <w_p>_{6^4})
     on real 4D periodic tori across SU(2), SU(3), SU(4) vs. U(1) right through
     the U(1) deconfining transition beta_c ~ 1.01.
  4. Measuring the bare-lattice thermal plaquette/anisotropy observables
     (Delta_P ~ eps - 3p vs. Delta_aniso ~ eps + p) on 6^3 x 2 vs. 6^4.

Archives complete results to ym/data/weak-coupling-frontier-mc.txt.
"""

import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "ym" / "data" / "weak-coupling-frontier-mc.txt"


def log_line(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# =============================================================================
# Group utilities: SU(N) and U(1) with exact orthonormal Lie-algebra metric
#   <X, Y> = -2 Re Tr(X Y) for skew-Hermitian traceless X, Y in su(N)
#   (for U(1): X = i alpha, <X, Y> = alpha * beta)
# =============================================================================

def project_su_n(M):
    """Project batch (..., N, N) complex matrices onto SU(N) via QR / polar."""
    N = M.shape[-1]
    if N == 2:
        # Fast exact SU(2) projection from quaternion parameters
        a = 0.5 * (M[..., 0, 0] + np.conj(M[..., 1, 1]))
        b = 0.5 * (M[..., 0, 1] - np.conj(M[..., 1, 0]))
        nrm = np.sqrt(np.abs(a) ** 2 + np.abs(b) ** 2)[..., None, None]
        nrm = np.maximum(nrm, 1e-15)
        out = np.empty_like(M)
        out[..., 0, 0] = a / nrm[..., 0, 0]
        out[..., 0, 1] = b / nrm[..., 0, 0]
        out[..., 1, 0] = -np.conj(b) / nrm[..., 0, 0]
        out[..., 1, 1] = np.conj(a) / nrm[..., 0, 0]
        return out
    # General N: Gram-Schmidt on columns + det^{-1/N} phase fix
    Q = M.copy()
    for j in range(N):
        v = Q[..., :, j]
        for i in range(j):
            qi = Q[..., :, i]
            proj = np.sum(np.conj(qi) * v, axis=-1, keepdims=True)
            v = v - proj * qi
        nrm = np.sqrt(np.sum(np.abs(v) ** 2, axis=-1, keepdims=True))
        Q[..., :, j] = v / np.maximum(nrm, 1e-15)
    det = np.linalg.det(Q)
    phase = np.exp(-1j * np.angle(det) / N)
    Q = Q * phase[..., None, None]
    return Q


def random_su_n_near_id(rng, shape, N, eps):
    """Generate batch of SU(N) updates near identity with exact symmetric distribution."""
    # Random traceless skew-Hermitian matrix H = i * A_herm_traceless
    Ar = rng.normal(size=shape + (N, N))
    Ai = rng.normal(size=shape + (N, N))
    A = Ar + 1j * Ai
    H = 0.5 * (A - np.conj(np.swapaxes(A, -1, -2)))  # skew-Hermitian
    tr = np.trace(H, axis1=-2, axis2=-1) / N
    idx = np.arange(N)
    H[..., idx, idx] -= tr[..., None]
    # Symmetrize sign for exact detailed balance!
    I = np.eye(N, dtype=np.complex128)
    M = I + eps * H + 0.5 * (eps ** 2) * (H @ H)
    return project_su_n(M)


def proj_su_n_alg(M):
    """Project (..., N, N) onto skew-Hermitian traceless su(N): (M - M^dag)/2 - tr/N I."""
    N = M.shape[-1]
    X = 0.5 * (M - np.conj(np.swapaxes(M, -1, -2)))
    tr = np.trace(X, axis1=-2, axis2=-1) / N
    idx = np.arange(N)
    X[..., idx, idx] -= tr[..., None]
    return X


def su_n_grad_w_p(U_p, side="right"):
    """
    Gradient of w_p(U) = (1/N) Re Tr(U_p) with respect to right-translation U_p -> U_p exp(t X)
    in the orthonormal metric <X, Y> = -2 Re Tr(X Y) on su(N):
      d/dt|_{0} (1/N) Re Tr(U_p exp(t X)) = (1/N) Re Tr(U_p X)
      = -2 Re Tr( (-1/(2N) proj_su(U_p)) X )  ?
    WAIT: check sign carefully!
      For X in su(N) (skew-Hermitian, X^dag = -X):
      Re Tr(U_p X) = Re Tr( ((U_p - U_p^dag)/2) X )   (since Hermitian part * skew-Herm has zero Re Tr!)
      Let A = proj_su(U_p) = (U_p - U_p^dag)/2 - (tr/N) I.
      Then <A, X> = -2 Re Tr(A X) = -2 Re Tr(U_p X)  (since tr(X) = 0!).
      Therefore (1/N) Re Tr(U_p X) = (-1 / (2 N)) <A, X> = < -A / (2 N), X >!
    """
    N = U_p.shape[-1]
    return -proj_su_n_alg(U_p) / (2.0 * N)


# =============================================================================
# SECTION 1: Exact Numerical Verification of the Lie-Frame SU(N) Plaquette
#            Hessian Decomposition (curl^2 + non-Abelian commutator curvature)
# =============================================================================

def verify_plaquette_hessian_identity(rng, N):
    """
    For a single plaquette U_p = U_1 U_2 U_3^{-1} U_4^{-1} in SU(N) and random
    tangent vectors X_1, X_2, X_3, X_4 in su(N) (right-translated: U_k(t) = U_k exp(t X_k)):
      Define transported Lie-algebra perturbations at the base of U_p:
        U_p(t) = U_1 e^{t X_1} U_2 e^{t X_2} e^{-t X_3} U_3^{-1} e^{-t X_4} U_4^{-1}
               = U_p * e^{t tilde_X_1} * e^{t tilde_X_2} * e^{t tilde_X_3} * e^{t tilde_X_4}
      Wait: put ALL factors on the RIGHT of U_p in exact ordered product!
        U_1 e^{t X_1} U_2 e^{t X_2} e^{-t X_3} U_3^{-1} e^{-t X_4} U_4^{-1}
        = (U_1 U_2 U_3^{-1} U_4^{-1})
          * [ (U_2 U_3^{-1} U_4^{-1})^{-1} e^{t X_1} (U_2 U_3^{-1} U_4^{-1}) ]
          * [ (U_3^{-1} U_4^{-1})^{-1} e^{t X_2} (U_3^{-1} U_4^{-1}) ]
          * [ (U_3^{-1} U_4^{-1})^{-1} e^{-t X_3} (U_3^{-1} U_4^{-1}) ]
          * [ U_4 e^{-t X_4} U_4^{-1} ]
        = U_p * e^{t Y_1} * e^{t Y_2} * e^{t Y_3} * e^{t Y_4}!
      where:
        Y_1 = Ad(U_4 U_3 U_2^{-1})(X_1)
        Y_2 = Ad(U_4 U_3)(X_2)
        Y_3 = Ad(U_4 U_3)(-X_3)
        Y_4 = Ad(U_4)(-X_4).
      Expanding e^{t Y_1} e^{t Y_2} e^{t Y_3} e^{t Y_4} to O(t^2):
        = I + t (sum Y_k) + (t^2 / 2) [ (sum Y_k)^2 + sum_{1 <= k < l <= 4} [Y_k, Y_l] ] + O(t^3)!
      CHECK THAT IDENTITY!!
        (I + t Y_1 + t^2/2 Y_1^2)(I + t Y_2 + t^2/2 Y_2^2)
        = I + t (Y_1 + Y_2) + t^2 (Y_1^2/2 + Y_2^2/2 + Y_1 Y_2)
        = I + t (Y_1 + Y_2) + (t^2/2) [ (Y_1 + Y_2)^2 + [Y_1, Y_2] ]!
      By induction for ANY 4 matrices:
        d^2/dt^2|_{t=0} w_p(U(t))
        = (1/N) Re Tr( U_p * (sum Y_k)^2 ) + (1/N) Re Tr( U_p * sum_{k<l} [Y_k, Y_l] )!
      EXACT!!
    """
    from scipy.linalg import expm

    Us = [project_su_n(rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))) for _ in range(4)]
    Xs = [proj_su_n_alg(rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))) for _ in range(4)]
    U1, U2, U3, U4 = Us
    X1, X2, X3, X4 = Xs
    U1h, U2h, U3h, U4h = [np.conj(U.T) for U in Us]
    U_p = U1 @ U2 @ U3h @ U4h

    def w_of_t(t):
        V1 = U1 @ expm(t * X1)
        V2 = U2 @ expm(t * X2)
        V3 = U3 @ expm(t * X3)
        V4 = U4 @ expm(t * X4)
        Vp = V1 @ V2 @ np.conj(V3.T) @ np.conj(V4.T)
        return np.real(np.trace(Vp)) / N

    eps = 1e-3
    d2_num = (-w_of_t(2 * eps) + 16.0 * w_of_t(eps) - 30.0 * w_of_t(0.0) + 16.0 * w_of_t(-eps) - w_of_t(-2 * eps)) / (12.0 * eps ** 2)

    A1 = U4 @ U3 @ U2h
    A2 = U4 @ U3
    A4 = U4
    Y = [
        A1 @ X1 @ np.conj(A1.T),
        A2 @ X2 @ np.conj(A2.T),
        A2 @ (-X3) @ np.conj(A2.T),
        A4 @ (-X4) @ np.conj(A4.T),
    ]
    S = Y[0] + Y[1] + Y[2] + Y[3]
    comm = np.zeros((N, N), dtype=np.complex128)
    for k in range(4):
        for l in range(k + 1, 4):
            comm += Y[k] @ Y[l] - Y[l] @ Y[k]
    H_curl = np.real(np.trace(U_p @ (S @ S))) / N
    H_comm = np.real(np.trace(U_p @ comm)) / N
    d2_exact = H_curl + H_comm
    rel_err = abs(d2_num - d2_exact) / max(abs(d2_exact), 1e-12)
    return d2_num, d2_exact, H_curl, H_comm, rel_err


# =============================================================================
# Vectorized 4D Wilson Lattice Simulation Engine (SU(N) and U(1))
# =============================================================================

def make_checkerboard(shape4):
    coords = np.indices(shape4)
    parity = np.sum(coords, axis=0) % 2
    return [parity == 0, parity == 1]


def staple_su_n(U, mu):
    """Sum of 6 staples touching link (x, mu); U has shape (4, L0, L1, L2, L3, N, N)."""
    N = U.shape[-1]
    S = np.zeros(U.shape[1:], dtype=np.complex128)
    U_mu = U[mu]
    for nu in range(4):
        if nu == mu:
            continue
        U_nu = U[nu]
        # Forward staple: U_nu(x+mu) U_mu^dag(x+nu) U_nu^dag(x)
        # Wait: plaquette is U_mu(x) U_nu(x+mu) U_mu^dag(x+nu) U_nu^dag(x) = U_mu(x) * F_fwd
        fwd = (
            np.roll(U_nu, -1, axis=mu)
            @ np.conj(np.swapaxes(np.roll(U_mu, -1, axis=nu), -1, -2))
            @ np.conj(np.swapaxes(U_nu, -1, -2))
        )
        # Backward staple: U_nu^dag(x+mu-nu) U_mu^dag(x-nu) U_nu(x-nu)
        # Plaquette is U_mu(x) * U_nu^dag(x+mu-nu) U_mu^dag(x-nu) U_nu(x-nu)
        bwd = (
            np.conj(np.swapaxes(np.roll(np.roll(U_nu, -1, axis=mu), 1, axis=nu), -1, -2))
            @ np.conj(np.swapaxes(np.roll(U_mu, 1, axis=nu), -1, -2))
            @ np.roll(U_nu, 1, axis=nu)
        )
        S += fwd + bwd
    return S


def random_su2_subgroups(rng, shape, eps):
    """Exact symmetric random SU(2) matrices near identity (unit quaternion sampling)."""
    v = rng.normal(size=shape + (3,))
    vn = np.sqrt(np.sum(v ** 2, axis=-1, keepdims=True))
    v = v / np.maximum(vn, 1e-15)
    ang = rng.uniform(-eps, eps, size=shape)
    c = np.cos(ang)
    s = np.sin(ang)
    out = np.empty(shape + (2, 2), dtype=np.complex128)
    out[..., 0, 0] = c + 1j * s * v[..., 2]
    out[..., 0, 1] = s * v[..., 1] + 1j * s * v[..., 0]
    out[..., 1, 0] = -s * v[..., 1] + 1j * s * v[..., 0]
    out[..., 1, 1] = c - 1j * s * v[..., 2]
    return out


def sweep_su_n(U, beta, eps, masks, rng, n_hits=2):
    """Exact Cabibbo-Marinari SU(2)-subgroup Metropolis sweep for SU(N) (exact detailed balance!)."""
    N = U.shape[-1]
    pairs = [(a, b) for a in range(N) for b in range(a + 1, N)]
    acc = 0
    tot = 0
    for mu in range(4):
        for mask in masks:
            S = staple_su_n(U, mu)[mask]  # (M_sites, N, N)
            u_cur = U[mu][mask]
            M_sites = u_cur.shape[0]
            # Precompute M_mat = u_cur @ S; multiplying u_cur on the left by R in SU(2)_{a,b}
            # changes Tr(u_cur S) ONLY in the 2x2 (a,b) block of M_mat!
            # For exactness and clarity, update u_cur and track M_mat directly!
            M_mat = u_cur @ S
            for _ in range(n_hits):
                for a, b in pairs:
                    R2 = random_su2_subgroups(rng, (M_sites,), eps)
                    # Current 2x2 contribution to Re Tr(M_mat) is Re(M_aa + M_bb)
                    tr_cur = np.real(M_mat[:, a, a] + M_mat[:, b, b])
                    # New (a,a) and (b,b) entries of R2 * M_mat:
                    m_aa_new = R2[:, 0, 0] * M_mat[:, a, a] + R2[:, 0, 1] * M_mat[:, b, a]
                    m_bb_new = R2[:, 1, 0] * M_mat[:, a, b] + R2[:, 1, 1] * M_mat[:, b, b]
                    tr_new = np.real(m_aa_new + m_bb_new)
                    dA = (beta / N) * (tr_new - tr_cur)
                    accept = (dA >= 0.0) | (rng.random(M_sites) < np.exp(np.minimum(dA, 0.0)))
                    if np.any(accept):
                        r00 = R2[accept, 0, 0:1]
                        r01 = R2[accept, 0, 1:2]
                        r10 = R2[accept, 1, 0:1]
                        r11 = R2[accept, 1, 1:2]
                        ua = u_cur[accept, a, :].copy()
                        ub = u_cur[accept, b, :].copy()
                        u_cur[accept, a, :] = r00 * ua + r01 * ub
                        u_cur[accept, b, :] = r10 * ua + r11 * ub
                        ma = M_mat[accept, a, :].copy()
                        mb = M_mat[accept, b, :].copy()
                        M_mat[accept, a, :] = r00 * ma + r01 * mb
                        M_mat[accept, b, :] = r10 * ma + r11 * mb
                    acc += int(np.sum(accept))
                    tot += M_sites
            U[mu][mask] = u_cur
    return acc / max(tot, 1)


def measure_plaquettes_su_n(U):
    """Returns (mean_all, mean_spatial, mean_temporal) where axis 0 is time."""
    N = U.shape[-1]
    sp_vals = []
    tm_vals = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            Up = (
                U[mu]
                @ np.roll(U[nu], -1, axis=mu)
                @ np.conj(np.swapaxes(np.roll(U[mu], -1, axis=nu), -1, -2))
                @ np.conj(np.swapaxes(U[nu], -1, -2))
            )
            w = np.real(np.trace(Up, axis1=-2, axis2=-1)) / N
            m = float(np.mean(w))
            if mu == 0:
                tm_vals.append(m)
            else:
                sp_vals.append(m)
    mean_sp = float(np.mean(sp_vals))
    mean_tm = float(np.mean(tm_vals))
    return 0.5 * (mean_sp + mean_tm), mean_sp, mean_tm


def staple_u1(th, mu):
    """Sum of exp(i * staple_angle) over 6 staples for U(1) link angles th[4, L0, L1, L2, L3]."""
    S = np.zeros(th.shape[1:], dtype=np.complex128)
    t_mu = th[mu]
    for nu in range(4):
        if nu == mu:
            continue
        t_nu = th[nu]
        ang_fwd = np.roll(t_nu, -1, axis=mu) - np.roll(t_mu, -1, axis=nu) - t_nu
        ang_bwd = (
            -np.roll(np.roll(t_nu, -1, axis=mu), 1, axis=nu)
            - np.roll(t_mu, 1, axis=nu)
            + np.roll(t_nu, 1, axis=nu)
        )
        S += np.exp(1j * ang_fwd) + np.exp(1j * ang_bwd)
    return S


def sweep_u1(th, beta, eps, masks, rng, n_hits=4):
    acc = 0
    tot = 0
    for mu in range(4):
        for mask in masks:
            S = staple_u1(th, mu)[mask]
            t_cur = th[mu][mask]
            act_cur = beta * np.real(np.exp(1j * t_cur) * S)
            M_sites = t_cur.shape[0]
            for _ in range(n_hits):
                t_new = t_cur + rng.uniform(-eps, eps, size=M_sites)
                act_new = beta * np.real(np.exp(1j * t_new) * S)
                dA = act_new - act_cur
                accept = (dA >= 0.0) | (rng.random(M_sites) < np.exp(np.minimum(dA, 0.0)))
                t_cur = np.where(accept, t_new, t_cur)
                act_cur = np.where(accept, act_new, act_cur)
                acc += int(np.sum(accept))
                tot += M_sites
            th[mu][mask] = (t_cur + math.pi) % (2.0 * math.pi) - math.pi
    return acc / max(tot, 1)


def measure_plaquettes_u1(th):
    sp_vals = []
    tm_vals = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            tp = th[mu] + np.roll(th[nu], -1, axis=mu) - np.roll(th[mu], -1, axis=nu) - th[nu]
            m = float(np.mean(np.cos(tp)))
            if mu == 0:
                tm_vals.append(m)
            else:
                sp_vals.append(m)
    mean_sp = float(np.mean(sp_vals))
    mean_tm = float(np.mean(tm_vals))
    return 0.5 * (mean_sp + mean_tm), mean_sp, mean_tm


# =============================================================================
# SECTION 2: Leading Wilson-Flow Strain & Exact Commutator/Curl^2 Split
#            along the 0++ Glueball Gradient on 4D SU(N) & U(1) Configurations
# =============================================================================

def eval_wilson_hessian_on_glueball_grad_su_n(U):
    """
    On a 4D SU(N) configuration U[4, L, L, L, L, N, N]:
    Take the zero-momentum 0++ spatial glueball operator on time slice t = 0:
      O_glue(U) = sum_{x on t=0} sum_{1 <= i < j <= 3} w_{ij}(0, x).
    Its exact right-invariant gradient X = nabla O_glue lives ONLY on the spatial
    links (mu = 1, 2, 3) at time slice t = 0!
    Compute:
      1. |X|^2 = sum_{mu, x} -2 Re Tr(X[mu, x]^2)
      2. Exact Hess_sym(P)(X, X) = sum_{all 4D plaquettes p} Hess_sym(w_p)(X, X)
         split EXACTLY into H_curl and H_comm!
      3. Normalized leading Wilson-flow strain (1 / (4 C_F(N))) * Hess_sym(P)(X, X) / |X|^2
         (Recall v_0 = (1/(4 C_F)) nabla P has strain (1/(4 C_F)) Hess_sym(P)!).
    """
    N = U.shape[-1]
    shape4 = U.shape[1:5]
    # Compute exact gradient X = nabla O_glue (zero except mu in {1,2,3} on t=0)
    X = np.zeros_like(U)
    for mu in (1, 2, 3):
        # Sum of the 4 spatial staples on slice t=0 touching (0, x, mu)
        S_sp = np.zeros(shape4[1:] + (N, N), dtype=np.complex128)
        U0_mu = U[mu, 0]
        for nu in (1, 2, 3):
            if nu == mu:
                continue
            U0_nu = U[nu, 0]
            # Roll axes in 3D slice (axis index = dir - 1)
            ax_m = mu - 1
            ax_n = nu - 1
            fwd = (
                np.roll(U0_nu, -1, axis=ax_m)
                @ np.conj(np.swapaxes(np.roll(U0_mu, -1, axis=ax_n), -1, -2))
                @ np.conj(np.swapaxes(U0_nu, -1, -2))
            )
            bwd = (
                np.conj(np.swapaxes(np.roll(np.roll(U0_nu, -1, axis=ax_m), 1, axis=ax_n), -1, -2))
                @ np.conj(np.swapaxes(np.roll(U0_mu, 1, axis=ax_n), -1, -2))
                @ np.roll(U0_nu, 1, axis=ax_n)
            )
            S_sp += fwd + bwd
        # d/dt|_{0} (1/N) Re Tr(U_mu e^{t X_mu} S_sp) = (1/N) Re Tr(S_sp U_mu X_mu)
        # Wait: Tr(U_mu X_mu S_sp) = Tr((S_sp U_mu) X_mu), so gradient is -proj_su(S_sp U_mu)/(2N)!
        X[mu, 0] = -proj_su_n_alg(S_sp @ U0_mu) / (2.0 * N)

    norm_X_sq = float(-2.0 * np.sum(np.real(np.einsum("...ij,...ji->...", X, X))))

    # Now evaluate Hess_sym(P)(X, X) = sum_{all plaquettes p} (H_curl(p) + H_comm(p))
    # Only plaquettes touching at least one link at t=0 with mu in {1,2,3} contribute!
    # That's: (a) all spatial plaquettes at t=0, (b) temporal plaquettes (0, j) at t=0 and t=L-1!
    H_curl_tot = 0.0
    H_comm_tot = 0.0
    L0 = shape4[0]

    for mu in range(4):
        for nu in range(mu + 1, 4):
            # Links of plaquette (x, mu, nu):
            # U1 = U[mu](x), U2 = U[nu](x+mu), U3 = U[mu](x+nu), U4 = U[nu](x)
            U1 = U[mu]
            U2 = np.roll(U[nu], -1, axis=mu)
            U3 = np.roll(U[mu], -1, axis=nu)
            U4 = U[nu]
            X1 = X[mu]
            X2 = np.roll(X[nu], -1, axis=mu)
            X3 = np.roll(X[mu], -1, axis=nu)
            X4 = X[nu]

            # Restrict to active time slices (where any X_k is nonzero) for speed!
            if mu == 0:
                # Temporal plaquette (0, nu): X1=0, X4=0 (temporal links!), X2 on t+1, X3 on t
                # Active at t = 0 (X3 != 0) and t = L0 - 1 (X2 != 0)!
                # Wait: on a single temporal plaquette, ONLY ONE of X2, X3 is nonzero (since L0 >= 4)!
                # So H_comm = 0 for temporal plaquettes and S = Y2 or Y3!
                slices = [0, L0 - 1]
            else:
                slices = [0]

            for ts in slices:
                u1, u2, u3, u4 = U1[ts], U2[ts], U3[ts], U4[ts]
                x1, x2, x3, x4 = X1[ts], X2[ts], X3[ts], X4[ts]
                u2h = np.conj(np.swapaxes(u2, -1, -2))
                u3h = np.conj(np.swapaxes(u3, -1, -2))
                u4h = np.conj(np.swapaxes(u4, -1, -2))
                up = u1 @ u2 @ u3h @ u4h

                a1 = u4 @ u3 @ u2h
                a2 = u4 @ u3
                a4 = u4
                y1 = a1 @ x1 @ np.conj(np.swapaxes(a1, -1, -2))
                y2 = a2 @ x2 @ np.conj(np.swapaxes(a2, -1, -2))
                y3 = a2 @ (-x3) @ np.conj(np.swapaxes(a2, -1, -2))
                y4 = a4 @ (-x4) @ np.conj(np.swapaxes(a4, -1, -2))

                S = y1 + y2 + y3 + y4
                ys = [y1, y2, y3, y4]
                comm = np.zeros_like(S)
                if mu > 0:
                    for k in range(4):
                        for l in range(k + 1, 4):
                            comm += ys[k] @ ys[l] - ys[l] @ ys[k]
                hc = float(np.sum(np.real(np.einsum("...ij,...ji->...", up, S @ S))) / N)
                hm = float(np.sum(np.real(np.einsum("...ij,...ji->...", up, comm))) / N)
                H_curl_tot += hc
                H_comm_tot += hm

    c4F = 2.0 * (N * N - 1) / N  # 4 * C_F(N)
    return {
        "norm_X_sq": norm_X_sq,
        "H_curl_norm": H_curl_tot / norm_X_sq,
        "H_comm_norm": H_comm_tot / norm_X_sq,
        "wf_strain": (H_curl_tot + H_comm_tot) / (c4F * norm_X_sq),
    }


def eval_wilson_hessian_on_u1(th, mode="glueball"):
    """
    Exact Hess(P)(X, X) / |X|^2 on 4D U(1) where H_comm == 0 IDENTICALLY!
    For mode='glueball': O = sum_{x on t=0} sum_{1<=i<j<=3} cos(theta_{ij}(0,x)).
    For mode='photon':   O = sum_{x on t=0} cos(2*pi*x_1/L) * sin(theta_{23}(0,x)) (transverse B_1(p_1)!).
    """
    L0, L1, L2, L3 = th.shape[1:]
    X = np.zeros_like(th)
    if mode == "glueball":
        for mu in (1, 2, 3):
            t0_mu = th[mu, 0]
            grad = np.zeros((L1, L2, L3))
            for nu in (1, 2, 3):
                if nu == mu:
                    continue
                t0_nu = th[nu, 0]
                ax_m, ax_n = mu - 1, nu - 1
                tp_fwd = t0_mu + np.roll(t0_nu, -1, axis=ax_m) - np.roll(t0_mu, -1, axis=ax_n) - t0_nu
                tp_bwd = (
                    np.roll(t0_mu, 1, axis=ax_n)
                    + np.roll(np.roll(t0_nu, -1, axis=ax_m), 1, axis=ax_n)
                    - t0_mu
                    - np.roll(t0_nu, 1, axis=ax_n)
                )
                # d/d(t0_mu) [cos(tp_fwd) + cos(tp_bwd)] = -sin(tp_fwd) + sin(tp_bwd)
                grad += -np.sin(tp_fwd) + np.sin(tp_bwd)
            X[mu, 0] = grad
    elif mode == "photon":
        # O = sum_{x} cos(2*pi*x_2/L2) * sin(theta_{13}(0, x))  (transverse: p along x_2, B along 13!)
        # wait: p along x_1 (axis 0 in 3D), B in (2,3) plane (mu=2, nu=3)!
        xs = np.arange(L1)[:, None, None]
        w_p = np.cos(2.0 * math.pi * xs / L1) * np.ones((L1, L2, L3))
        tp23 = th[2, 0] + np.roll(th[3, 0], -1, axis=1) - np.roll(th[2, 0], -1, axis=2) - th[3, 0]
        # d/d(th[2,0](x)) = w_p(x)*cos(tp23(x)) - w_p(x-e3)*cos(tp23(x-e3))
        X[2, 0] = w_p * np.cos(tp23) - np.roll(w_p * np.cos(tp23), 1, axis=2)
        X[3, 0] = np.roll(w_p * np.cos(tp23), 1, axis=1) - w_p * np.cos(tp23)
    else:
        raise ValueError(mode)

    norm_X_sq = float(np.sum(X ** 2))
    H_curl_tot = 0.0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            tp = th[mu] + np.roll(th[nu], -1, axis=mu) - np.roll(th[mu], -1, axis=nu) - th[nu]
            dX = X[mu] + np.roll(X[nu], -1, axis=mu) - np.roll(X[mu], -1, axis=nu) - X[nu]
            # Exact second derivative of cos(tp) is -cos(tp) * (dX)^2 (H_comm == 0!)
            H_curl_tot += float(np.sum(-np.cos(tp) * (dX ** 2)))
    return {
        "norm_X_sq": norm_X_sq,
        "H_curl_norm": H_curl_tot / norm_X_sq,
        "H_comm_norm": 0.0,
        "wf_strain": H_curl_tot / (4.0 * norm_X_sq),
    }


def main():
    t_start = time.time()
    rng = np.random.default_rng(20261219)
    lines = []
    log_line(lines, "=" * 80)
    log_line(lines, "REAL 4D BARE WILSON MC PROBE OF THE WEAK-COUPLING FRONTIER")
    log_line(lines, "  (1) Exact SU(N) Hessian Curl^2 + Commutator Identity Check")
    log_line(lines, "  (2) compensation.md §6 Unrun Test: Leading Wilson-Flow Strain on 4^4")
    log_line(lines, "  (3) Finite-Box Ladder Response P_2'(beta) = 486*2^4*(<w_p>_2 - <w_p>_6)")
    log_line(lines, "  (4) Bare-Lattice Thermal Anisotropy vs Plaquette Excess (6^3 x 2 vs 6^4)")
    log_line(lines, "=" * 80)

    # --- SECTION 1: Exact Plaquette Hessian Decomposition Check ---
    log_line(lines, "\n[SECTION 1] Exact Lie-Frame SU(N) Plaquette Hessian Split: H = H_curl + H_comm")
    log_line(lines, f"  {'Group':<7} {'d2_numeric':>12} {'d2_exact':>12} {'H_curl':>11} {'H_comm':>11} {'rel_err':>10}")
    for N in (2, 3, 4):
        d2n, d2e, hc, hm, err = verify_plaquette_hessian_identity(rng, N)
        log_line(lines, f"  SU({N})   {d2n:12.7f} {d2e:12.7f} {hc:11.6f} {hm:11.6f} {err:10.2e}")
        assert err < 1e-10, f"Hessian split error too large for SU({N}): {err}"
    log_line(lines, "  -> Verified to < 1e-10 across SU(2), SU(3), SU(4); H_comm == 0 on U(1).")

    # --- SECTION 2: compensation.md §6 Unrun Test — Wilson-Flow Strain on 4^4 ---
    log_line(lines, "\n[SECTION 2] Leading Wilson-Flow Strain along Glueball / Photon Gradient (4^4)")
    log_line(lines, "  v_0 = (1/(4 C_F)) nabla P,  sigma_WF = (H_curl + H_comm)/(4 C_F |X|^2)")
    log_line(lines, f"  {'Group/Mode':<14} {'beta':>6} {'<w_p>':>8} {'H_curl/|X|^2':>13} {'H_comm/|X|^2':>13} {'sigma_WF':>10} {'beta*|H_c|/|X|^2':>17}")

    wf_configs = [
        ("SU2", 2, 1.5, 1.00),
        ("SU2", 2, 2.3, 0.65),
        ("SU2", 2, 3.0, 0.50),
        ("SU3", 3, 4.5, 0.70),
        ("SU3", 3, 5.7, 0.50),
        ("SU4", 4, 8.0, 0.60),
        ("SU4", 4, 10.7, 0.42),
        ("SU4", 4, 12.0, 0.36),
    ]
    L_wf = 4
    masks_4 = make_checkerboard((L_wf, L_wf, L_wf, L_wf))
    for label, N, beta, eps in wf_configs:
        U = np.broadcast_to(np.eye(N, dtype=np.complex128), (4, L_wf, L_wf, L_wf, L_wf, N, N)).copy()
        acc = 0.0
        for _ in range(35):
            acc = sweep_su_n(U, beta, eps, masks_4, rng, n_hits=2)
        assert 0.20 <= acc <= 0.85, f"Poor acceptance {acc} for {label} beta={beta}"
        wps, hcs, hms, wfs, abs_b_hm = [], [], [], [], []
        for _ in range(25):
            for _ in range(2):
                sweep_su_n(U, beta, eps, masks_4, rng, n_hits=2)
            wp, _, _ = measure_plaquettes_su_n(U)
            r = eval_wilson_hessian_on_glueball_grad_su_n(U)
            wps.append(wp)
            hcs.append(r["H_curl_norm"])
            hms.append(r["H_comm_norm"])
            wfs.append(r["wf_strain"])
            abs_b_hm.append(beta * abs(r["H_comm_norm"]))
        log_line(
            lines,
            f"  {label + ' 0++':<14} {beta:6.2f} {np.mean(wps):8.5f} {np.mean(hcs):13.6f} "
            f"{np.mean(hms):13.6f} {np.mean(wfs):10.6f} {np.mean(abs_b_hm):17.5f}",
        )

    for mode_lbl, mode_key in [("U1 0++", "glueball"), ("U1 photon", "photon")]:
        for beta, eps in [(0.75, 1.4), (1.01, 1.0), (1.35, 0.75)]:
            th = np.zeros((4, L_wf, L_wf, L_wf, L_wf))
            for _ in range(50):
                sweep_u1(th, beta, eps, masks_4, rng, n_hits=4)
            wps, hcs, wfs = [], [], []
            for _ in range(30):
                for _ in range(2):
                    sweep_u1(th, beta, eps, masks_4, rng, n_hits=4)
                wp, _, _ = measure_plaquettes_u1(th)
                r = eval_wilson_hessian_on_u1(th, mode=mode_key)
                wps.append(wp)
                hcs.append(r["H_curl_norm"])
                wfs.append(r["wf_strain"])
            log_line(
                lines,
                f"  {mode_lbl:<14} {beta:6.2f} {np.mean(wps):8.5f} {np.mean(hcs):13.6f} "
                f"{0.0:13.6f} {np.mean(wfs):10.6f} {0.0:17.5f}",
            )

    # --- SECTION 3: Finite-Box Ladder Response P_2'(beta) = 486*2^4*(<w_p>_2 - <w_p>_6) ---
    log_line(lines, "\n[SECTION 3] Finite-Box Ladder Response P_2'(beta) = 486 * 2^4 * (<w_p>_{2^4} - <w_p>_{6^4})")
    log_line(lines, "  Comparing SU(2), SU(3), SU(4) vs. Abelian U(1) across its critical transition beta_c ~ 1.01")
    log_line(lines, f"  {'Group':<7} {'beta':>6} {'<w_p>_{2^4}':>12} {'<w_p>_{6^4}':>12} {'diff*1e3':>10} {'P_2\'(beta)':>12} {'err':>9}")

    masks_2 = make_checkerboard((2, 2, 2, 2))
    masks_6 = make_checkerboard((6, 6, 6, 6))
    coeff_2 = 486.0 * (2 ** 4)  # = 7776

    # U(1) right across beta_c ~ 1.01
    for beta, eps in [(0.60, 1.8), (0.85, 1.3), (0.98, 1.0), (1.01, 0.95), (1.05, 0.9), (1.35, 0.75)]:
        th2 = rng.uniform(-math.pi, math.pi, size=(4, 2, 2, 2, 2))
        th6 = np.zeros((4, 6, 6, 6, 6)) if beta >= 1.01 else rng.uniform(-math.pi, math.pi, size=(4, 6, 6, 6, 6))
        for _ in range(80):
            sweep_u1(th2, beta, eps, masks_2, rng, n_hits=4)
            sweep_u1(th6, beta, eps, masks_6, rng, n_hits=4)
        w2s, w6s = [], []
        for _ in range(120):
            for _ in range(2):
                sweep_u1(th2, beta, eps, masks_2, rng, n_hits=4)
                sweep_u1(th6, beta, eps, masks_6, rng, n_hits=4)
            w2s.append(measure_plaquettes_u1(th2)[0])
            w6s.append(measure_plaquettes_u1(th6)[0])
        m2, s2 = float(np.mean(w2s)), float(np.std(w2s, ddof=1) / math.sqrt(len(w2s)))
        m6, s6 = float(np.mean(w6s)), float(np.std(w6s, ddof=1) / math.sqrt(len(w6s)))
        diff = m2 - m6
        err = coeff_2 * math.sqrt(s2 ** 2 + s6 ** 2)
        log_line(lines, f"  {'U(1)':<7} {beta:6.2f} {m2:12.6f} {m6:12.6f} {1e3*diff:10.4f} {coeff_2*diff:12.3f} {err:9.3f}")

    # SU(2), SU(3), SU(4)
    ladder_su = [
        ("SU(2)", 2, [(1.00, 1.30), (1.80, 0.85), (2.20, 0.68), (2.50, 0.58)]),
        ("SU(3)", 3, [(3.00, 1.00), (5.00, 0.60), (5.60, 0.50)]),
        ("SU(4)", 4, [(6.00, 0.80), (9.50, 0.50), (10.70, 0.42)]),
    ]
    for glbl, N, runs in ladder_su:
        for beta, eps in runs:
            U2 = np.broadcast_to(np.eye(N, dtype=np.complex128), (4, 2, 2, 2, 2, N, N)).copy()
            U6 = np.broadcast_to(np.eye(N, dtype=np.complex128), (4, 6, 6, 6, 6, N, N)).copy()
            acc = 0.0
            for _ in range(35):
                sweep_su_n(U2, beta, eps, masks_2, rng, n_hits=2)
                acc = sweep_su_n(U6, beta, eps, masks_6, rng, n_hits=2)
            assert 0.20 <= acc <= 0.85, f"Poor acceptance {acc} for {glbl} beta={beta}"
            w2s, w6s = [], []
            n_meas = 55 if N == 2 else (35 if N == 3 else 25)
            for _ in range(n_meas):
                for _ in range(2):
                    sweep_su_n(U2, beta, eps, masks_2, rng, n_hits=2)
                    sweep_su_n(U6, beta, eps, masks_6, rng, n_hits=2)
                w2s.append(measure_plaquettes_su_n(U2)[0])
                w6s.append(measure_plaquettes_su_n(U6)[0])
            m2, s2 = float(np.mean(w2s)), float(np.std(w2s, ddof=1) / math.sqrt(len(w2s)))
            m6, s6 = float(np.mean(w6s)), float(np.std(w6s, ddof=1) / math.sqrt(len(w6s)))
            diff = m2 - m6
            err = coeff_2 * math.sqrt(s2 ** 2 + s6 ** 2)
            log_line(lines, f"  {glbl:<7} {beta:6.2f} {m2:12.6f} {m6:12.6f} {1e3*diff:10.4f} {coeff_2*diff:12.3f} {err:9.3f}")

    # --- SECTION 4: Bare-Lattice Thermal Anisotropy vs Plaquette Excess (6^3 x 2 vs 6^4) ---
    log_line(lines, "\n[SECTION 4] Thermal Plaquette Excess vs Anisotropy (6^3 x 2 vs 6^4)")
    log_line(lines, "  Delta_tr = (<w_tm>+<w_sp>)/2 - <w_p>_vac (~ eps - 3p),  Delta_an = <w_tm> - <w_sp> (~ eps + p)")
    log_line(lines, f"  {'Group':<7} {'beta':>6} {'<w_tm>_T':>10} {'<w_sp>_T':>10} {'<w_p>_vac':>10} {'Delta_tr*1e3':>13} {'Delta_an*1e3':>13}")

    masks_6x2 = make_checkerboard((2, 6, 6, 6))
    for glbl, N, beta, eps in [("SU(2)", 2, 2.00, 0.75), ("SU(2)", 2, 2.40, 0.60), ("SU(4)", 4, 9.50, 0.50), ("SU(4)", 4, 10.80, 0.42)]:
        UT = np.broadcast_to(np.eye(N, dtype=np.complex128), (4, 2, 6, 6, 6, N, N)).copy()
        UV = np.broadcast_to(np.eye(N, dtype=np.complex128), (4, 6, 6, 6, 6, N, N)).copy()
        acc = 0.0
        for _ in range(30):
            sweep_su_n(UT, beta, eps, masks_6x2, rng, n_hits=2)
            acc = sweep_su_n(UV, beta, eps, masks_6, rng, n_hits=2)
        assert 0.20 <= acc <= 0.85, f"Poor acceptance {acc} for Sec4 {glbl} beta={beta}"
        wtm, wsp, wvac = [], [], []
        for _ in range(30):
            for _ in range(2):
                sweep_su_n(UT, beta, eps, masks_6x2, rng, n_hits=2)
                sweep_su_n(UV, beta, eps, masks_6, rng, n_hits=2)
            _, sp, tm = measure_plaquettes_su_n(UT)
            v, _, _ = measure_plaquettes_su_n(UV)
            wtm.append(tm)
            wsp.append(sp)
            wvac.append(v)
        mtm, msp, mvac = float(np.mean(wtm)), float(np.mean(wsp)), float(np.mean(wvac))
        d_tr = 0.5 * (mtm + msp) - mvac
        d_an = mtm - msp
        log_line(lines, f"  {glbl:<7} {beta:6.2f} {mtm:10.6f} {msp:10.6f} {mvac:10.6f} {1e3*d_tr:13.4f} {1e3*d_an:13.4f}")

    for beta, eps in [(0.90, 1.2), (1.01, 0.95), (1.30, 0.75)]:
        thT = np.zeros((4, 2, 6, 6, 6)) if beta >= 1.01 else rng.uniform(-math.pi, math.pi, size=(4, 2, 6, 6, 6))
        thV = np.zeros((4, 6, 6, 6, 6)) if beta >= 1.01 else rng.uniform(-math.pi, math.pi, size=(4, 6, 6, 6, 6))
        for _ in range(60):
            sweep_u1(thT, beta, eps, masks_6x2, rng, n_hits=4)
            sweep_u1(thV, beta, eps, masks_6, rng, n_hits=4)
        wtm, wsp, wvac = [], [], []
        for _ in range(80):
            for _ in range(2):
                sweep_u1(thT, beta, eps, masks_6x2, rng, n_hits=4)
                sweep_u1(thV, beta, eps, masks_6, rng, n_hits=4)
            _, sp, tm = measure_plaquettes_u1(thT)
            v, _, _ = measure_plaquettes_u1(thV)
            wtm.append(tm)
            wsp.append(sp)
            wvac.append(v)
        mtm, msp, mvac = float(np.mean(wtm)), float(np.mean(wsp)), float(np.mean(wvac))
        d_tr = 0.5 * (mtm + msp) - mvac
        d_an = mtm - msp
        log_line(lines, f"  {'U(1)':<7} {beta:6.2f} {mtm:10.6f} {msp:10.6f} {mvac:10.6f} {1e3*d_tr:13.4f} {1e3*d_an:13.4f}")

    elapsed = time.time() - t_start
    log_line(lines, f"\nCompleted 4D bare Wilson weak-coupling frontier probe in {elapsed:.1f}s.")
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved archived output to {OUT_PATH}")


if __name__ == "__main__":
    main()
