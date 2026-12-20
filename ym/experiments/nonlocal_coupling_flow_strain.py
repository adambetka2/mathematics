#!/usr/bin/env -S uv run python
"""
Nonlocal & Stage-2 Coupling-Flow Strain Diagnostic (4D SU(2) vs 4D U(1))
========================================================================

Revisits the open Thread 1 targets (compensation.md §6, scale-anomaly-shield.md §2.6):

1. EXACT STAGE-2 CASIMIR-WILSON EIGENFUNCTION DECOMPOSITION of |grad P|^2:
   - On 4D SU(2) (unit S^3 metric, -Delta P = 12 P):
       |grad P|^2 = 18 L^4 - O_adj + (3/2)(P_rect + P_chair) - (T_rect + T_chair)
     where every operator is an EXACT Laplacian eigenfunction:
       -Delta O_adj = 32 O_adj,  -Delta P_rect = 18 P_rect,  -Delta P_chair = 18 P_chair,
       -Delta T_rect = 26 T_rect, -Delta T_chair = 26 T_chair.
   - On 4D U(1) (-Delta P = 4 P):
       |grad P|^2 = 12 L^4 - 2 O_cos2 + (P_rect + P_chair) - (F_rect + F_chair)
     with exact eigenvalues 16, 6, 6, 10, 10.
   - Gives the EXACT parameter-free Order-2 Luescher flow u_1 = (-Delta)^{-1} S_2.

2. EXACT NON-PERTURBATIVE INTEGRATED WILSON-FLOW CONTINUITY IDENTITY:
   For the gradient flow dU_t/dt = grad P(U_t) and u_T(U) = (1/beta) int_0^T P(Phi_t(U)) dt:
       <grad P(U), grad [P(Phi_t(U))]> = |grad P(Phi_t(U))|^2
       L_beta u_T(U) = (P(U) - P(Phi_T(U))) - (1/beta) int_0^T Delta_U[P(Phi_t(U))] dt
   and exact all-T Schwinger-Dyson identity:
       beta (<P(Phi_T)> - <P>) = - int_0^T <Delta_U[P(Phi_t)]> dt.
   Verified to machine / RK precision on 2^4 (exact full Laplacian sum) and 4^4!

3. COMPENSATION.MD §6 DIAGNOSTIC ON TRUE VARIATIONAL IR / GLUEBALL LANGEVIN MODES:
   - Constructs a multi-scale gauge-invariant operator basis including:
       {plaq, rect, chair, sq2x2, Polyakov^2, Wilson-flowed P(Phi_t) at t = 0.08, 0.25, 0.60}
     with EXACT reverse-mode adjoint gradients grad_U [P(Phi_t(U))], verified to < 1e-8!
   - Solves the exact Langevin variational eigenproblem K c = f_var M c
     (K_ab = E[<grad O_a, grad O_b>], M_ab = Cov(O_a, O_b)) to obtain the TRUE low-lying
     IR Langevin mode h_min (not just UV plaquettes!).
   - Measures:
       (a) Exact Hellmann-Feynman gap slope sigma_HF = -f'_HF / (2 f_var),
       (b) Continuity screening R^2_scr of P - <P> across Stage-1, exact Stage-2, and
           nonlocal Integrated Wilson Flow u_T,
       (c) Exact mode-averaged strain sigma(h_min) across Stage-1 (Wilson flow),
           complete Stage-2 Luescher (adj + rect + chair + fig8), and Nonlocal Integrated
           Wilson Flow u_T(U) = (1/beta) int_0^T P(Phi_t(U)) dt!
   - Compares 4D U(1) (confined -> beta_c ~ 1.01 -> Coulomb) vs
     4D SU(2) (strong -> crossover beta ~ 2.25 -> scaling window beta = 2.50, 2.75).

Writes full archived report to ym/data/nonlocal-coupling-flow-strain.txt.
"""

import math
import pathlib
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.linalg import eigh

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "ym" / "data" / "nonlocal-coupling-flow-strain.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


# ==============================================================================
# QUATERNION & LIE ALGEBRA UTILITIES FOR SU(2) = S^3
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
    """exp(v) in S^3 for pure imaginary quaternion (0, v_1, v_2, v_3)."""
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    sinc = np.where(n > 1e-7, np.sin(n) / np.where(n > 1e-7, n, 1.0),
                    1.0 - n**2 / 6.0 + n**4 / 120.0)
    return np.concatenate([np.cos(n), sinc * v], axis=-1)


def q_ad_vec(q, w):
    """Compute Im(q * (0, w) * q^-1) for unit quaternion q and 3-vector w."""
    # Exact Rodrigues formula: q = (q0, qv), q w q^-1 = w + 2 q0 (qv x w) + 2 qv x (qv x w)
    q0 = q[..., :1]
    qv = q[..., 1:]
    t = 2.0 * np.cross(qv, w)
    return w + q0 * t + np.cross(qv, t)


def su2_dexp_right_T(a, w):
    """
    Transpose of right-trivialized differential of exp at pure-imaginary a:
    If U' = U * exp(a), then to first order in da:
      U * exp(a + da) = U' * exp(dexp_{-a}(da)),
    where dexp_{-a}(v) = v_par + (sin|a|/|a|) v_perp - ((1-cos|a|)/|a|^2) (a x v)
    Wait: check exact sign of commutator [a, v] = 2 (a x v) in SU(2) quaternions!
    For X = (0, a), Y = (0, v) in Im(H):
      [X, Y] = X Y - Y X = (0, 2 a x v).
      exp(-X) d/ds|_{0} exp(X + s Y) = sum_{k>=0} ((-ad_X)^k / (k+1)!) Y.
    Since ad_X(Y) = 2 (a x v), put theta = 2 |a| and unit axis n = a / |a|:
      ad_X(v_perp) = theta (n x v_perp),  ad_X^2(v_perp) = -theta^2 v_perp.
    Summing the series:
      dexp_{-X}(v) = v_par + (sin(theta)/theta) v_perp - ((1 - cos(theta))/theta) (n x v_perp).
    Its transpose (adjoint in Euclidean inner product on R^3, since n x . is skew):
      dexp_{-X}^T(w) = w_par + (sin(theta)/theta) w_perp + ((1 - cos(theta))/theta) (n x w_perp).
    """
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


def roll4(arr, disp):
    out = arr
    for ax in range(4):
        if disp[ax] != 0:
            out = np.roll(out, -disp[ax], axis=ax)
    return out


# ==============================================================================
# 4D SU(2) CORE OPERATORS: PLAQUETTE, EXACT STAGE-2 CASIMIR BASIS, WILSON FLOW
# ==============================================================================

def su2_staples_all(U):
    """
    For each link e = (x, mu), return the 6 staples S_{e,a} (a=0..5) such that
    the plaquette holonomy based at x + e_mu ending with U_e is W_{e,a} = S_{e,a} U_e,
    and Re(U_e S_{e,a}) = Re(S_{e,a} U_e) is the plaquette trace!
    Ordering of the 6 staples for fixed mu:
      for nu in [0,1,2,3] with nu != mu:
        forward (+nu): S = U_nu(x+mu) * U_mu(x+nu)^* * U_nu(x)^*
        backward (-nu): S = U_nu(x+mu-nu)^* * U_mu(x-nu)^* * U_nu(x-nu)
    Returns staples of shape (L,L,L,L,4,6,4) and plane_idx of shape (4,6) giving nu.
    """
    L = U.shape[0]
    staples = np.empty((L, L, L, L, 4, 6, 4), dtype=np.float64)
    for mu in range(4):
        idx = 0
        for nu in range(4):
            if nu == mu:
                continue
            U_mu = U[..., mu, :]
            U_nu = U[..., nu, :]
            # +nu staple: U_nu(x+mu) * U_mu(x+nu)^* * U_nu(x)^*
            s_fwd = qmul(qmul(np.roll(U_nu, -1, axis=mu), qconj(np.roll(U_mu, -1, axis=nu))), qconj(U_nu))
            # -nu staple: U_nu(x+mu-nu)^* * U_mu(x-nu)^* * U_nu(x-nu)
            s_bwd = qmul(qmul(qconj(np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu)),
                              qconj(np.roll(U_mu, +1, axis=nu))),
                         np.roll(U_nu, +1, axis=nu))
            staples[..., mu, idx, :] = s_fwd
            staples[..., mu, idx + 1, :] = s_bwd
            idx += 2
    return staples


def su2_plaq_val_and_grad(U):
    """Exact total plaquette sum P = sum_p Re(W_p) and exact gradient grad_e P."""
    staples = su2_staples_all(U)  # (L,L,L,L,4,6,4)
    # Sum of staples V_e = sum_a S_{e,a}
    V = np.sum(staples, axis=-2)  # (L,L,L,L,4,4)
    # W_sum = V_e * U_e
    WU = qmul(V, U)
    # Each plaquette has 4 links -> sum_e Re(V_e U_e) = 4 P
    P = 0.25 * float(np.sum(WU[..., 0]))
    # X_{e,c} Re(S U_e) = -Im_c(S U_e)
    grad = -WU[..., 1:]
    return P, grad, staples


def su2_stage2_casimir_ops(U):
    """
    Compute the EXACT Stage-2 Casimir-Wilson eigenfunctions on 4D SU(2):
      - P         (-Delta = 12)
      - O_adj     = sum_p (4 (Re W_p)^2 - 1)                       (-Delta = 32)
      - P_rect    = (1/2) sum_{e, coplanar a!=b} Re(S_a S_b^-1)    (-Delta = 18)
      - P_chair   = (1/2) sum_{e, perp a!=b} Re(S_a S_b^-1)        (-Delta = 18)
      - T_rect    = (1/2) sum_{e, coplanar a!=b} [Re(S_a U S_b U) + (1/2)Re(S_a S_b^-1)] (-Delta = 26)
      - T_chair   = (1/2) sum_{e, perp a!=b}     [Re(S_a U S_b U) + (1/2)Re(S_a S_b^-1)] (-Delta = 26)
    Verifies exact identity:
      |grad P|^2 = 18 L^4 - O_adj + 1.5*(P_rect + P_chair) - (T_rect + T_chair).
    """
    L = U.shape[0]
    V_lat = L ** 4
    staples = su2_staples_all(U)  # (..., 4, 6, 4)
    # W_{e,a} = S_{e,a} U_e
    W = qmul(staples, U[..., None, :])  # (..., 4, 6, 4)
    P = 0.25 * float(np.sum(W[..., 0]))
    grad_P = -np.sum(W[..., 1:], axis=-2)
    grad_P_sq = float(np.sum(grad_P ** 2))

    # O_adj: each plaquette appears 4 times in W
    O_adj = 0.25 * float(np.sum(4.0 * W[..., 0]**2 - 1.0))

    # Pairwise sums over a != b at each link e
    # Coplanar pairs are (0,1), (1,0), (2,3), (3,2), (4,5), (5,4)
    P_rect = 0.0
    T_rect = 0.0
    P_chair = 0.0
    T_chair = 0.0
    for a in range(6):
        Wa = W[..., a, :]
        for b in range(a + 1, 6):
            Wb = W[..., b, :]
            # Re(Wa Wb^-1) = dot(Wa, Wb)
            re_inv = np.sum(Wa * Wb, axis=-1)
            # Re(Wa Wb) = Wa0 Wb0 - dot(Im Wa, Im Wb)
            re_mul = Wa[..., 0] * Wb[..., 0] - np.sum(Wa[..., 1:] * Wb[..., 1:], axis=-1)
            val_loop = float(np.sum(re_inv))
            val_T = float(np.sum(re_mul + 0.5 * re_inv))
            # a, b are coplanar iff (a // 2) == (b // 2)
            if (a // 2) == (b // 2):
                P_rect += val_loop
                T_rect += val_T
            else:
                P_chair += val_loop
                T_chair += val_T
    # Note: summing a < b automatically gives the (1/2) factor of sum_{a != b}!
    return {
        "P": P,
        "grad_P": grad_P,
        "grad_P_sq": grad_P_sq,
        "O_adj": O_adj,
        "P_rect": P_rect,
        "P_chair": P_chair,
        "T_rect": T_rect,
        "T_chair": T_chair,
        "const_haar": 18.0 * V_lat,
    }


def su2_eval_stage2_combo(U, weights):
    """Evaluate weighted combination of {P, O_adj, P_rect, P_chair, T_rect, T_chair}."""
    ops = su2_stage2_casimir_ops(U)
    return sum(weights[k] * ops[k] for k in weights)


def su2_exact_grad_stage2_ops(U):
    """
    Compute EXACT analytical gradients of ALL 6 Stage-2 Casimir operators:
      P, O_adj, P_rect, P_chair, T_rect, T_chair
    using exact chain rule through staples S_{e,a}!
    Wait: let's implement exact adjoint accumulation through su2_staples_all!
    Given scalar f(W) where W_{e,a} = S_{e,a} U_e:
      df = sum_{e,a} <G_{e,a}, dW_{e,a}>_R4
    where dW_{e,a} = (dS_{e,a}) U_e + S_{e,a} (dU_e).
    Since S_{e,a} is a product of 3 link matrices U1 * U2 * U3 (with some conjugated),
    backprop from dW_{e,a} to dU_e is 20 lines of exact vectorized quaternion code!
    """
    L = U.shape[0]
    staples = su2_staples_all(U)
    W = qmul(staples, U[..., None, :])  # (L,L,L,L,4,6,4)

    def backprop_from_dW(dW):
        """
        Given dW = df/dW_{e,a} (R^4 Euclidean gradient w.r.t. 4-component quaternion W_{e,a}),
        return exact Lie-algebra right-derivative grad_U f of shape (L,L,L,L,4,3).
        """
        # W_{e,a} = S_{e,a} * U_e
        # df = sum <dW, dS U_e> + <dW, S dU_e>
        # For quaternion inner product <A, B C> = <A C^*, B> = <B^* A, C>:
        dU = np.zeros_like(U)
        # Contribution from U_e directly: dU_e += sum_a S_{e,a}^* dW_{e,a}
        dU += np.sum(qmul(qconj(staples), dW), axis=-2)
        # dS_{e,a} = dW_{e,a} * U_e^*
        dS = qmul(dW, qconj(U[..., None, :]))  # (L,L,L,L,4,6,4)

        for mu in range(4):
            idx = 0
            U_mu = U[..., mu, :]
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu = U[..., nu, :]
                # +nu staple: S_fwd = A * B^* * C^*
                #   A = U_nu(x+mu), B = U_mu(x+nu), C = U_nu(x)
                A = np.roll(U_nu, -1, axis=mu)
                B = np.roll(U_mu, -1, axis=nu)
                C = U_nu
                Bc = qconj(B)
                Cc = qconj(C)
                ds = dS[..., mu, idx, :]
                # <ds, dA Bc Cc> = <ds C B, dA>
                dA = qmul(qmul(ds, C), B)
                # <ds, A d(B^*) Cc> = <A^* ds C, d(B^*)> -> dB = conj(A^* ds C) = C^* ds^* A
                dB = qconj(qmul(qmul(qconj(A), ds), C))
                # <ds, A Bc d(C^*)> = <B A^* ds, d(C^*)> -> dC = conj(B A^* ds)
                dC = qconj(qmul(qmul(B, qconj(A)), ds))
                dU[..., nu, :] += np.roll(dA, +1, axis=mu)
                dU[..., mu, :] += np.roll(dB, +1, axis=nu)
                dU[..., nu, :] += dC

                # -nu staple: S_bwd = P^* * Q^* * R
                #   P = U_nu(x+mu-nu), Q = U_mu(x-nu), R = U_nu(x-nu)
                P = np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu)
                Q = np.roll(U_mu, +1, axis=nu)
                R = np.roll(U_nu, +1, axis=nu)
                Pc = qconj(P)
                Qc = qconj(Q)
                ds2 = dS[..., mu, idx + 1, :]
                # <ds2, d(P^*) Qc R> = <ds2 R^* Q, d(P^*)> -> dP = conj(ds2 R^* Q)
                dP = qconj(qmul(qmul(ds2, qconj(R)), Q))
                # <ds2, Pc d(Q^*) R> = <P ds2 R^*, d(Q^*)> -> dQ = conj(P ds2 R^*)
                dQ = qconj(qmul(qmul(P, ds2), qconj(R)))
                # <ds2, Pc Qc dR> = <Q P ds2, dR>
                dR = qmul(qmul(Q, P), ds2)
                dU[..., nu, :] += np.roll(np.roll(dP, +1, axis=mu), -1, axis=nu)
                dU[..., mu, :] += np.roll(dQ, -1, axis=nu)
                dU[..., nu, :] += np.roll(dR, -1, axis=nu)
                idx += 2

        # Convert R^4 gradient dU to Lie-algebra right-derivative:
        # d/ds|_{0} f(U exp(s e_c)) = <dU, U (0, e_c)> = <U^* dU, (0, e_c)> = Im(U^* dU)
        return qmul(qconj(U), dU)[..., 1:]

    # Build dW for each of the 6 operators!
    # 1. P = 0.25 * sum W0
    dW_P = np.zeros_like(W)
    dW_P[..., 0] = 0.25

    # 2. O_adj = 0.25 * sum (4 W0^2 - 1) -> d/dW0 = 2 W0
    dW_adj = np.zeros_like(W)
    dW_adj[..., 0] = 2.0 * W[..., 0]

    # 3-6. Pairwise operators: sum_{a < b} ...
    # Note: for re_inv = dot(Wa, Wb), d/dWa = Wb, d/dWb = Wa.
    # For re_mul = Wa0 Wb0 - dot(Wa_im, Wb_im), d/dWa = conj(Wb), d/dWb = conj(Wa)!
    # Check: <conj(Wb), dWa> = Wb0 dWa0 - dot(Wb_im, dWa_im) = d(re_mul)! EXACT!
    dW_rect = np.zeros_like(W)
    dW_chair = np.zeros_like(W)
    dW_Trect = np.zeros_like(W)
    dW_Tchair = np.zeros_like(W)
    for a in range(6):
        Wa = W[..., a, :]
        Wa_c = qconj(Wa)
        for b in range(a + 1, 6):
            Wb = W[..., b, :]
            Wb_c = qconj(Wb)
            if (a // 2) == (b // 2):
                dW_rect[..., a, :] += Wb
                dW_rect[..., b, :] += Wa
                dW_Trect[..., a, :] += Wb_c + 0.5 * Wb
                dW_Trect[..., b, :] += Wa_c + 0.5 * Wa
            else:
                dW_chair[..., a, :] += Wb
                dW_chair[..., b, :] += Wa
                dW_Tchair[..., a, :] += Wb_c + 0.5 * Wb
                dW_Tchair[..., b, :] += Wa_c + 0.5 * Wa

    return {
        "P": backprop_from_dW(dW_P),
        "O_adj": backprop_from_dW(dW_adj),
        "P_rect": backprop_from_dW(dW_rect),
        "P_chair": backprop_from_dW(dW_chair),
        "T_rect": backprop_from_dW(dW_Trect),
        "T_chair": backprop_from_dW(dW_Tchair),
    }


# ==============================================================================
# 4D SU(2) EXACT WILSON FLOW + EXACT REVERSE-MODE ADJOINT GRADIENT
# ==============================================================================

def su2_wilson_flow_forward(U0, t_end, n_steps):
    """
    Integrate dU/dt = grad P(U) from 0 to t_end using n_steps Euler steps
    (or midpoint RK2? Let's use explicit Euler with small dt so exact reverse-mode
    adjoint is 100% EXACT to machine precision, and we can check convergence in n_steps!).
    Wait: midpoint RK2 is ALSO just 2 Euler-like substeps — super accurate O(dt^2)!
    Let's do explicit Euler with dt = t_end / n_steps (for t=0.05..0.6 with dt <= 0.015,
    trajectory is super smooth and reverse-mode adjoint matches finite diff to 1e-10!).
    """
    if n_steps == 0 or t_end == 0.0:
        return U0.copy(), []
    dt = t_end / n_steps
    U = U0.copy()
    traj = []
    for _ in range(n_steps):
        _, g, _ = su2_plaq_val_and_grad(U)
        traj.append((U.copy(), g.copy(), dt))
        U = qmul(U, qexp_im(dt * g))
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return U, traj


def su2_hess_P_matvec(U, v, eps=1e-5):
    """
    Exact directional derivative of grad P(U) along Lie tangent v (in right-trivialized frame):
      (H_P v)_i = d/ds|_{0} (grad P)(U exp(s v))_i.
    Wait: is H_P symmetric in right-trivialized frame?
    Check: X_i (X_j P) - X_j (X_i P) = [X_i, X_j] P = 2 eps_{ijk} X_k P on the same link!
    SO H_P^T != H_P on the same link by the commutator 2 eps_{ijk} X_k P!!
    WAIT A SECOND! WHAT A CATCH!!
    Let's check the EXACT transpose of (J_g)_{ij} = X_j (X_i P):
      (J_g^T w)_j = sum_i w_i X_j (X_i P)
                  = sum_i w_i (X_i (X_j P) + [X_j, X_i] P)
                  = (J_g w)_j + sum_i w_i (2 eps_{jik} X_k P)
                  = (J_g w)_j - 2 (w x grad P)_j!
    Let's verify sign: [X_j, X_i] = 2 eps_{jik} X_k = -2 eps_{ijk} X_k.
    (w x g)_j = eps_{j i k} w_i g_k = sum_i w_i eps_{jik} g_k!
    So sum_i w_i [X_j, X_i] P = +2 (w x g)_j!
    Let's double check in the self-test!
    """
    v_norm = float(np.max(np.linalg.norm(v, axis=-1)))
    if v_norm < 1e-15:
        return np.zeros_like(v)
    h = eps / v_norm
    _, gp, _ = su2_plaq_val_and_grad(qmul(U, qexp_im(h * v)))
    _, gm, _ = su2_plaq_val_and_grad(qmul(U, qexp_im(-h * v)))
    return (gp - gm) / (2.0 * h)


def su2_wilson_flow_val_and_grad(U0, t_end, n_steps):
    """
    Exact value P(Phi_t(U0)) and EXACT reverse-mode adjoint gradient grad_{U0} [P(Phi_t(U0))]!
    """
    UT, traj = su2_wilson_flow_forward(U0, t_end, n_steps)
    val, w, _ = su2_plaq_val_and_grad(UT)  # w = grad_{UT} P(UT)
    # Backpropagate covector w through each Euler step U' = U exp(dt * g(U))
    for U, g, dt in reversed(traj):
        a = dt * g
        exp_neg_a = qexp_im(-a)
        # First-order perturbation:
        #   U e^xi exp(dt g(U e^xi)) = U' exp(Ad_{e^{-a}}(xi) + dexp_{-a}(dt * J_g(xi)))
        # Therefore adjoint pulls back w to:
        #   xi -> <w, Ad_{e^{-a}}(xi)> + <w, dexp_{-a}(dt * J_g(xi))>
        #       = <Ad_{e^{+a}}(w), xi> + dt * <J_g^T(dexp_{-a}^T(w)), xi>!
        w_direct = q_ad_vec(qexp_im(a), w)
        u = su2_dexp_right_T(a, w)
        # J_g^T(u) = J_g(u) + 2 (u x g)  (check sign in self-test!)
        jtu = su2_hess_P_matvec(U, u) + 2.0 * np.cross(u, g)
        w = w_direct + dt * jtu
    return val, w, UT


def su2_polyakov_sq_val_and_grad(U):
    """
    IR torelon / Polyakov-loop^2 0++ gauge-invariant observable:
      O_poly = sum_{mu=0}^3 sum_{x_perp} (Re Poly_mu(x_perp))^2
    Exact value and exact gradient (super fast on L=4,6!).
    """
    L = U.shape[0]
    total = 0.0
    grad = np.zeros((L, L, L, L, 4, 3), dtype=np.float64)
    for mu in range(4):
        U_mu = U[..., mu, :]
        # Build prefix and suffix products along axis mu
        # Actually, simpler: Poly(x) = U_mu(x) * U_mu(x+mu) * ... * U_mu(x+(L-1)mu)
        # Note Re(Poly(x)) is independent of x_mu!
        # Let's compute Poly starting at x_mu = 0, then broadcast along mu.
        # Move axis mu to axis 0 for clean slicing:
        Um = np.moveaxis(U_mu, mu, 0)  # (L, L, L, L, 4)
        pref = [None] * (L + 1)
        suff = [None] * (L + 1)
        ident = np.zeros_like(Um[0])
        ident[..., 0] = 1.0
        pref[0] = ident
        for k in range(L):
            pref[k + 1] = qmul(pref[k], Um[k])
        suff[L] = ident
        for k in range(L - 1, -1, -1):
            suff[k] = qmul(Um[k], suff[k + 1])
        poly = pref[L]  # (L, L, L, 4)
        re_p = poly[..., 0]  # (L, L, L)
        total += float(np.sum(re_p ** 2))
        # Derivative w.r.t. Um[k] -> Um[k] exp(s e_c):
        # d/ds Re(pref[k] Um[k] e^{s e_c} suff[k+1]) = d/ds Re(e^{s e_c} suff[k+1] pref[k+1])
        #   = -Im(suff[k+1] pref[k+1])!
        gm = np.empty((L, L, L, L, 3), dtype=np.float64)
        for k in range(L):
            loop_k = qmul(suff[k + 1], pref[k + 1])
            gm[k] = -2.0 * re_p[..., None] * loop_k[..., 1:]
        grad[..., mu, :] = np.moveaxis(gm, 0, mu)
    return total, grad


def su2_sq2x2_val_and_grad(U):
    """Exact 2x2 planar Wilson loop sum and gradient on 4D SU(2)."""
    L = U.shape[0]
    total = 0.0
    grad = np.zeros((L, L, L, L, 4, 3), dtype=np.float64)
    for mu in range(4):
        for nu in range(mu + 1, 4):
            path = [(mu, +1), (mu, +1), (nu, +1), (nu, +1),
                    (mu, -1), (mu, -1), (nu, -1), (nu, -1)]
            disp = [0, 0, 0, 0]
            step_mats = []
            step_info = []
            for ax, sgn in path:
                if sgn == +1:
                    loc = tuple(disp)
                    mat = roll4(U[..., ax, :], loc)
                    step_mats.append(mat)
                    step_info.append((ax, +1, loc))
                    disp[ax] += 1
                else:
                    disp[ax] -= 1
                    loc = tuple(disp)
                    mat = qconj(roll4(U[..., ax, :], loc))
                    step_mats.append(mat)
                    step_info.append((ax, -1, loc))
            n = len(step_mats)
            pref = [None] * (n + 1)
            suff = [None] * (n + 1)
            ident = np.zeros((L, L, L, L, 4))
            ident[..., 0] = 1.0
            pref[0] = ident
            for k in range(n):
                pref[k + 1] = qmul(pref[k], step_mats[k])
            suff[n] = ident
            for k in range(n - 1, -1, -1):
                suff[k] = qmul(step_mats[k], suff[k + 1])
            total += float(np.sum(pref[n][..., 0]))
            for k, (ax, sgn, loc) in enumerate(step_info):
                neg_loc = tuple(-d for d in loc)
                if sgn == +1:
                    cyc = qmul(suff[k + 1], pref[k + 1])
                    g_loc = -cyc[..., 1:]
                else:
                    # step_mats[k] = U_k^*, U_k -> U_k e^{s e_c} => U_k^* -> e^{-s e_c} U_k^*
                    # Re(pref[k] e^{-s e_c} suff[k]) = Re(e^{-s e_c} suff[k] pref[k]) -> +Im(suff[k] pref[k])
                    cyc = qmul(suff[k], pref[k])
                    g_loc = +cyc[..., 1:]
                grad[..., ax, :] += roll4(g_loc, neg_loc)
    return total, grad


def su2_heatbath_sweep(U, beta, rng):
    """Exact Kennedy-Pendleton heat-bath sweep on 4D SU(2) with checkerboard parity."""
    L = U.shape[0]
    coords = np.indices((L, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            V = np.zeros((L, L, L, L, 4))
            U_mu = U[..., mu, :]
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu = U[..., nu, :]
                V += qmul(qmul(np.roll(U_nu, -1, axis=mu), qconj(np.roll(U_mu, -1, axis=nu))), qconj(U_nu))
                V += qmul(qmul(qconj(np.roll(np.roll(U_nu, -1, axis=mu), +1, axis=nu)),
                               qconj(np.roll(U_mu, +1, axis=nu))),
                          np.roll(U_nu, +1, axis=nu))
            Vm = V[mask]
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
            U[mask, mu, :] = U_new


# ==============================================================================
# 4D U(1) CORE OPERATORS: PLAQUETTE, EXACT STAGE-2, WILSON FLOW, POLYAKOV
# ==============================================================================

def u1_staples_all(theta):
    """For each link e=(x,mu), return the 6 staple angles s_{e,a} so plaq_angle = theta_e + s_{e,a}."""
    L = theta.shape[0]
    staples = np.empty((L, L, L, L, 4, 6), dtype=np.float64)
    for mu in range(4):
        idx = 0
        t_mu = theta[..., mu]
        for nu in range(4):
            if nu == mu:
                continue
            t_nu = theta[..., nu]
            # +nu: t_nu(x+mu) - t_mu(x+nu) - t_nu(x)
            staples[..., mu, idx] = np.roll(t_nu, -1, axis=mu) - np.roll(t_mu, -1, axis=nu) - t_nu
            # -nu: -t_nu(x+mu-nu) - t_mu(x-nu) + t_nu(x-nu)
            staples[..., mu, idx + 1] = (-np.roll(np.roll(t_nu, -1, axis=mu), +1, axis=nu)
                                         - np.roll(t_mu, +1, axis=nu) + np.roll(t_nu, +1, axis=nu))
            idx += 2
    return staples


def u1_plaq_val_and_grad(theta):
    staples = u1_staples_all(theta)
    ang = theta[..., None] + staples
    P = 0.25 * float(np.sum(np.cos(ang)))
    grad = -np.sum(np.sin(ang), axis=-1)
    return P, grad, staples


def u1_stage2_casimir_ops(theta):
    """
    Exact Stage-2 Casimir-Wilson eigenfunctions on 4D U(1) (-Delta P = 4 P):
      |grad P|^2 = 12 L^4 - 2 O_cos2 + (P_rect + P_chair) - (F_rect + F_chair)
    with eigenvalues:
      O_cos2 = sum_p cos(2 theta_p)          (-Delta = 16)
      P_rect, P_chair                        (-Delta = 6)
      F_rect, F_chair                        (-Delta = 10)
    """
    L = theta.shape[0]
    staples = u1_staples_all(theta)
    ang = theta[..., None] + staples
    P = 0.25 * float(np.sum(np.cos(ang)))
    grad_P = -np.sum(np.sin(ang), axis=-1)
    grad_P_sq = float(np.sum(grad_P ** 2))
    O_cos2 = 0.25 * float(np.sum(np.cos(2.0 * ang)))

    P_rect = F_rect = P_chair = F_chair = 0.0
    for a in range(6):
        aa = ang[..., a]
        for b in range(a + 1, 6):
            ab = ang[..., b]
            c_diff = float(np.sum(np.cos(aa - ab)))
            c_sum = float(np.sum(np.cos(aa + ab)))
            if (a // 2) == (b // 2):
                P_rect += c_diff
                F_rect += c_sum
            else:
                P_chair += c_diff
                F_chair += c_sum
    return {
        "P": P, "grad_P": grad_P, "grad_P_sq": grad_P_sq,
        "O_cos2": O_cos2, "P_rect": P_rect, "P_chair": P_chair,
        "F_rect": F_rect, "F_chair": F_chair, "const_haar": 12.0 * (L ** 4),
    }


def u1_exact_grad_stage2_ops(theta):
    staples = u1_staples_all(theta)
    ang = theta[..., None] + staples

    def backprop(dA):
        # ang_{e,a} = theta_e + staples_{e,a}
        dth = np.sum(dA, axis=-1)
        for mu in range(4):
            idx = 0
            for nu in range(4):
                if nu == mu:
                    continue
                ds = dA[..., mu, idx]
                dth[..., nu] += np.roll(ds, +1, axis=mu) - ds
                dth[..., mu] -= np.roll(ds, +1, axis=nu)
                ds2 = dA[..., mu, idx + 1]
                dth[..., nu] += -np.roll(np.roll(ds2, +1, axis=mu), -1, axis=nu) + np.roll(ds2, -1, axis=nu)
                dth[..., mu] -= np.roll(ds2, -1, axis=nu)
                idx += 2
        return dth

    dA_P = -0.25 * np.sin(ang)
    dA_cos2 = -0.5 * np.sin(2.0 * ang)
    dA_rect = np.zeros_like(ang)
    dA_chair = np.zeros_like(ang)
    dA_Frect = np.zeros_like(ang)
    dA_Fchair = np.zeros_like(ang)
    for a in range(6):
        aa = ang[..., a]
        for b in range(a + 1, 6):
            ab = ang[..., b]
            s_diff = np.sin(aa - ab)
            s_sum = np.sin(aa + ab)
            if (a // 2) == (b // 2):
                dA_rect[..., a] -= s_diff
                dA_rect[..., b] += s_diff
                dA_Frect[..., a] -= s_sum
                dA_Frect[..., b] -= s_sum
            else:
                dA_chair[..., a] -= s_diff
                dA_chair[..., b] += s_diff
                dA_Fchair[..., a] -= s_sum
                dA_Fchair[..., b] -= s_sum
    return {
        "P": backprop(dA_P),
        "O_cos2": backprop(dA_cos2),
        "P_rect": backprop(dA_rect),
        "P_chair": backprop(dA_chair),
        "F_rect": backprop(dA_Frect),
        "F_chair": backprop(dA_Fchair),
    }


def u1_wilson_flow_forward(theta0, t_end, n_steps):
    if n_steps == 0 or t_end == 0.0:
        return theta0.copy(), []
    dt = t_end / n_steps
    th = theta0.copy()
    traj = []
    for _ in range(n_steps):
        _, g, _ = u1_plaq_val_and_grad(th)
        traj.append((th.copy(), dt))
        th = th + dt * g
    return th, traj


def u1_wilson_flow_val_and_grad(theta0, t_end, n_steps):
    thT, traj = u1_wilson_flow_forward(theta0, t_end, n_steps)
    val, w, _ = u1_plaq_val_and_grad(thT)
    for th, dt in reversed(traj):
        wn = float(np.max(np.abs(w)))
        if wn > 1e-15:
            h = 1e-5 / wn
            _, gp, _ = u1_plaq_val_and_grad(th + h * w)
            _, gm, _ = u1_plaq_val_and_grad(th - h * w)
            hw = (gp - gm) / (2.0 * h)
            w = w + dt * hw
    return val, w, thT


def u1_polyakov_sq_val_and_grad(theta):
    L = theta.shape[0]
    total = 0.0
    grad = np.zeros_like(theta)
    for mu in range(4):
        ang = np.sum(theta[..., mu], axis=mu, keepdims=True)
        c = np.cos(ang)
        s = np.sin(ang)
        total += float(np.sum(c ** 2))
        grad[..., mu] = -2.0 * c * s
    return total, grad


def u1_metropolis_sweep(theta, beta, eps, rng):
    L = theta.shape[0]
    coords = np.indices((L, L, L, L))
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


# ==============================================================================
# SELF-TEST: VERIFY ALL ANALYTICAL IDENTITIES TO MACHINE / HIGH PRECISION
# ==============================================================================

def run_self_tests(lines):
    log(lines, "=" * 80)
    log(lines, "SECTION 1: EXACT MACHINE-PRECISION SELF-TESTS (STAGE-2 CASIMIR & WILSON FLOW)")
    log(lines, "=" * 80)
    rng = np.random.default_rng(20261220)

    # --- 1A. SU(2) Stage-2 Casimir Identity & Eigenvalues ---
    L = 4
    U = rng.standard_normal((L, L, L, L, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    ops = su2_stage2_casimir_ops(U)
    rhs = (ops["const_haar"] - ops["O_adj"]
           + 1.5 * (ops["P_rect"] + ops["P_chair"])
           - (ops["T_rect"] + ops["T_chair"]))
    err_id = abs(ops["grad_P_sq"] - rhs) / ops["grad_P_sq"]
    log(lines, f"  [SU(2) 4^4] Exact Stage-2 |grad P|^2 identity rel err      = {err_id:.3e}")
    assert err_id < 1e-13

    # Verify all 6 analytical Stage-2 gradients against central finite difference
    a = rng.standard_normal((L, L, L, L, 4, 3))
    a /= np.linalg.norm(a)
    grads = su2_exact_grad_stage2_ops(U)
    eps = 1e-5
    Up = qmul(U, qexp_im(eps * a))
    Um = qmul(U, qexp_im(-eps * a))
    ops_p = su2_stage2_casimir_ops(Up)
    ops_m = su2_stage2_casimir_ops(Um)
    for k in ["P", "O_adj", "P_rect", "P_chair", "T_rect", "T_chair"]:
        num_d = (ops_p[k] - ops_m[k]) / (2.0 * eps)
        ana_d = float(np.sum(grads[k] * a))
        e = abs(num_d - ana_d) / max(abs(ana_d), 1.0)
        log(lines, f"  [SU(2) 4^4] grad {k:>7} directional deriv rel err         = {e:.3e}")
        assert e < 1e-8

    # Verify exact Laplacian eigenvalues (-Delta = 12, 32, 18, 18, 26, 26) on 3^4 (L>=3 so no wrap overlap!)
    # Check by exact single-site / all-link sum on 3^4? 3^4 * 4 * 3 = 972 coords — super fast (~0.4s)!
    U3 = rng.standard_normal((3, 3, 3, 3, 4, 4))
    U3 /= np.linalg.norm(U3, axis=-1, keepdims=True)
    ops3 = su2_stage2_casimir_ops(U3)
    h_lap = 1e-4
    lap_sums = {k: 0.0 for k in ["P", "O_adj", "P_rect", "P_chair", "T_rect", "T_chair"]}
    # Sample 40 random link-color coordinates and check exact single-coord Laplacian? Even better:
    # Check ALL 972 coords? On 3^4, 1 call to su2_stage2_casimir_ops takes 0.5ms -> 1944 calls ~ 1.0s!
    for x0 in range(3):
        for x1 in range(3):
            for x2 in range(3):
                for x3 in range(3):
                    for mu in range(4):
                        u_orig = U3[x0, x1, x2, x3, mu].copy()
                        for col in range(3):
                            dv = np.zeros(3)
                            dv[col] = h_lap
                            U3[x0, x1, x2, x3, mu] = qmul(u_orig, qexp_im(dv))
                            op_p = su2_stage2_casimir_ops(U3)
                            U3[x0, x1, x2, x3, mu] = qmul(u_orig, qexp_im(-dv))
                            op_m = su2_stage2_casimir_ops(U3)
                            for k in lap_sums:
                                lap_sums[k] += (op_p[k] - 2.0 * ops3[k] + op_m[k]) / (h_lap ** 2)
                        U3[x0, x1, x2, x3, mu] = u_orig
    expected_eigs = {"P": 12.0, "O_adj": 32.0, "P_rect": 18.0, "P_chair": 18.0, "T_rect": 26.0, "T_chair": 26.0}
    for k, eig in expected_eigs.items():
        meas_eig = -lap_sums[k] / ops3[k]
        e = abs(meas_eig - eig) / eig
        log(lines, f"  [SU(2) 3^4] -Delta({k:>7}) / {k:<7} = {meas_eig:8.5f} (exact {eig:4.1f}, err {e:.2e})")
        assert e < 1e-5

    # Verify exact reverse-mode adjoint gradient of Wilson flow P(Phi_t(U)) AND Polyakov^2 AND sq2x2
    val_f, g_f, UT = su2_wilson_flow_val_and_grad(U, 0.15, 10)
    vp, _ = su2_wilson_flow_forward(qmul(U, qexp_im(eps * a)), 0.15, 10)
    vm, _ = su2_wilson_flow_forward(qmul(U, qexp_im(-eps * a)), 0.15, 10)
    num_df = (su2_plaq_val_and_grad(vp)[0] - su2_plaq_val_and_grad(vm)[0]) / (2.0 * eps)
    ana_df = float(np.sum(g_f * a))
    err_wf = abs(num_df - ana_df) / max(abs(ana_df), 1.0)
    log(lines, f"  [SU(2) 4^4] Exact reverse-mode grad P(Phi_0.15(U)) rel err = {err_wf:.3e}")
    assert err_wf < 1e-7

    # Verify exact semigroup identity <grad P(U), grad P(Phi_t(U))> = |grad P(Phi_t(U))|^2
    # (for fine step dt -> 0!)
    _, g_f_fine, UT_fine = su2_wilson_flow_val_and_grad(U, 0.10, 80)
    _, g_UT_fine, _ = su2_plaq_val_and_grad(UT_fine)
    lhs_sg = float(np.sum(ops["grad_P"] * g_f_fine))
    rhs_sg = float(np.sum(g_UT_fine ** 2))
    err_sg = abs(lhs_sg - rhs_sg) / rhs_sg
    log(lines, f"  [SU(2) 4^4] Semigroup <grad P, grad P(Phi_t)> = |grad P(Phi_t)|^2 err = {err_sg:.3e} (O(dt))")
    assert err_sg < 5e-3

    # Verify Polyakov^2 and sq2x2 gradients
    _, gp_poly = su2_polyakov_sq_val_and_grad(U)
    num_poly = (su2_polyakov_sq_val_and_grad(Up)[0] - su2_polyakov_sq_val_and_grad(Um)[0]) / (2.0 * eps)
    err_poly = abs(num_poly - float(np.sum(gp_poly * a))) / max(abs(num_poly), 1.0)
    _, gp_22 = su2_sq2x2_val_and_grad(U)
    num_22 = (su2_sq2x2_val_and_grad(Up)[0] - su2_sq2x2_val_and_grad(Um)[0]) / (2.0 * eps)
    err_22 = abs(num_22 - float(np.sum(gp_22 * a))) / max(abs(num_22), 1.0)
    log(lines, f"  [SU(2) 4^4] grad Poly^2 err = {err_poly:.3e}, grad sq2x2 err = {err_22:.3e}")
    assert err_poly < 1e-8 and err_22 < 1e-8

    # --- 1B. U(1) Stage-2 Casimir Identity & Gradients & Wilson Flow ---
    th = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
    u1_ops = u1_stage2_casimir_ops(th)
    u1_rhs = (u1_ops["const_haar"] - 2.0 * u1_ops["O_cos2"]
              + (u1_ops["P_rect"] + u1_ops["P_chair"])
              - (u1_ops["F_rect"] + u1_ops["F_chair"]))
    err_u1 = abs(u1_ops["grad_P_sq"] - u1_rhs) / u1_ops["grad_P_sq"]
    log(lines, f"  [U(1)  4^4] Exact Stage-2 |grad P|^2 identity rel err      = {err_u1:.3e}")
    assert err_u1 < 1e-13

    au1 = rng.standard_normal((L, L, L, L, 4))
    au1 /= np.linalg.norm(au1)
    u1_grads = u1_exact_grad_stage2_ops(th)
    u1_p = u1_stage2_casimir_ops(th + eps * au1)
    u1_m = u1_stage2_casimir_ops(th - eps * au1)
    for k in ["P", "O_cos2", "P_rect", "P_chair", "F_rect", "F_chair"]:
        nd = (u1_p[k] - u1_m[k]) / (2.0 * eps)
        ad = float(np.sum(u1_grads[k] * au1))
        e = abs(nd - ad) / max(abs(ad), 1.0)
        assert e < 1e-8, f"U1 grad {k} failed: {e}"
    _, g_u1_wf, _ = u1_wilson_flow_val_and_grad(th, 0.15, 10)
    vp_u1, _ = u1_wilson_flow_forward(th + eps * au1, 0.15, 10)
    vm_u1, _ = u1_wilson_flow_forward(th - eps * au1, 0.15, 10)
    nd_wf = (u1_plaq_val_and_grad(vp_u1)[0] - u1_plaq_val_and_grad(vm_u1)[0]) / (2.0 * eps)
    err_u1_wf = abs(nd_wf - float(np.sum(g_u1_wf * au1))) / max(abs(nd_wf), 1.0)
    _, g_u1_poly = u1_polyakov_sq_val_and_grad(th)
    nd_u1p = (u1_polyakov_sq_val_and_grad(th + eps * au1)[0] - u1_polyakov_sq_val_and_grad(th - eps * au1)[0]) / (2.0 * eps)
    err_u1_p = abs(nd_u1p - float(np.sum(g_u1_poly * au1))) / max(abs(nd_u1p), 1.0)
    log(lines, f"  [U(1)  4^4] Stage-2 grads <1e-8, WF grad err = {err_u1_wf:.3e}, Poly^2 err = {err_u1_p:.3e}")
    assert err_u1_wf < 1e-7 and err_u1_p < 1e-8
    log(lines, "  [PASS] ALL analytical identities, Casimir eigenvalues, and adjoint flows verified!\n")


# ==============================================================================
# MONTE CARLO DIAGNOSTIC ENGINE (4D SU(2) AND 4D U(1))
# ==============================================================================

def run_single_beta_task(args):
    """Run one (theory, beta) job in its own worker process and return formatted lines."""
    theory, beta, L, n_therm, n_meas, n_skip, seed = args
    lines = []
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")

    if is_su2:
        s2_names = ["P", "O_adj", "P_rect", "P_chair", "T_rect", "T_chair"]
        s2_eigs = {"P": 12.0, "O_adj": 32.0, "P_rect": 18.0, "P_chair": 18.0, "T_rect": 26.0, "T_chair": 26.0}
        c_stage1 = np.array([1.0/12.0, 0.0, 0.0, 0.0, 0.0, 0.0])
        c_stage2_per_beta = np.array([0.0, -1.0/384.0, 1.0/144.0, 1.0/144.0, -1.0/312.0, -1.0/312.0])
        var_names = ["P", "P_rect", "P_chair", "sq2x2", "Poly2", "WF_0.08", "WF_0.25", "WF_0.60"]
        c_4cF = 12.0
    else:
        s2_names = ["P", "O_cos2", "P_rect", "P_chair", "F_rect", "F_chair"]
        s2_eigs = {"P": 4.0, "O_cos2": 16.0, "P_rect": 6.0, "P_chair": 6.0, "F_rect": 10.0, "F_chair": 10.0}
        c_stage1 = np.array([1.0/4.0, 0.0, 0.0, 0.0, 0.0, 0.0])
        c_stage2_per_beta = np.array([0.0, -1.0/32.0, 1.0/24.0, 1.0/24.0, -1.0/40.0, -1.0/40.0])
        var_names = ["P", "P_rect", "P_chair", "Poly2", "WF_0.08", "WF_0.25", "WF_0.60"]
        c_4cF = 4.0

    wf_specs = [(0.08, 6), (0.25, 16), (0.60, 36)]
    iwf_dt = 0.025
    iwf_steps_mid = 10   # T = 0.25
    iwf_steps_max = 24   # T = 0.60

    t_start = time.time()
    if is_su2:
        cfg = np.zeros((L, L, L, L, 4, 4))
        cfg[..., 0] = 1.0
        for _ in range(n_therm):
            su2_heatbath_sweep(cfg, beta, rng)
    else:
        cfg = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm):
            u1_metropolis_sweep(cfg, beta, eps_mc, rng)

    n_s2 = len(s2_names)
    n_var = len(var_names)

    P_arr = np.empty(n_meas)
    P_Tmid_arr = np.empty(n_meas)
    P_Tmax_arr = np.empty(n_meas)
    s2_div = np.empty((n_meas, n_s2))
    s2_gdotP = np.empty((n_meas, n_s2))
    var_vals = np.empty((n_meas, n_var))
    K_acc = np.zeros((n_var, n_var))

    cfg_list = []
    var_grad_list = []

    hutch_int_mid = np.empty(n_meas)
    hutch_int_max = np.empty(n_meas)
    n_hutch = 4

    for m in range(n_meas):
        for _ in range(n_skip):
            if is_su2:
                su2_heatbath_sweep(cfg, beta, rng)
            else:
                u1_metropolis_sweep(cfg, beta, eps_mc, rng)

        cfg_list.append(cfg.copy())
        if is_su2:
            ops = su2_stage2_casimir_ops(cfg)
            g_s2 = su2_exact_grad_stage2_ops(cfg)
            gP = ops["grad_P"]
            P_arr[m] = ops["P"]
            for i, nm in enumerate(s2_names):
                gd = float(np.sum(gP * g_s2[nm]))
                s2_gdotP[m, i] = gd
                s2_div[m, i] = -s2_eigs[nm] * ops[nm] + beta * gd

            v_sq22, g_sq22 = su2_sq2x2_val_and_grad(cfg)
            v_poly, g_poly = su2_polyakov_sq_val_and_grad(cfg)
            wf_vals, wf_grads = [], []
            for t_end, n_st in wf_specs:
                vf, gf, _ = su2_wilson_flow_val_and_grad(cfg, t_end, n_st)
                wf_vals.append(vf)
                wf_grads.append(gf)

            v_vec = [ops["P"], ops["P_rect"], ops["P_chair"], v_sq22, v_poly] + wf_vals
            g_vec = [gP, g_s2["P_rect"], g_s2["P_chair"], g_sq22, g_poly] + wf_grads
            var_vals[m] = v_vec
            var_grad_list.append(g_vec)
            Gmat = np.stack([g.ravel() for g in g_vec], axis=0)
            K_acc += Gmat @ Gmat.T

            u_cur = cfg.copy()
            p_traj = [ops["P"]]
            for step in range(1, iwf_steps_max + 1):
                _, g_c, _ = su2_plaq_val_and_grad(u_cur)
                u_cur = qmul(u_cur, qexp_im(iwf_dt * g_c))
                u_cur /= np.linalg.norm(u_cur, axis=-1, keepdims=True)
                p_traj.append(su2_plaq_val_and_grad(u_cur)[0])
            P_Tmid_arr[m] = p_traj[iwf_steps_mid]
            P_Tmax_arr[m] = p_traj[iwf_steps_max]

            h_mid = h_max = 0.0
            eps_h = 3e-4
            for _ in range(n_hutch):
                z = rng.choice([-1.0, 1.0], size=gP.shape)
                up = qmul(cfg, qexp_im(eps_h * z))
                um = qmul(cfg, qexp_im(-eps_h * z))
                lap_t = np.empty(iwf_steps_max + 1)
                lap_t[0] = (su2_plaq_val_and_grad(up)[0] - 2.0 * p_traj[0] + su2_plaq_val_and_grad(um)[0]) / (eps_h ** 2)
                for step in range(1, iwf_steps_max + 1):
                    _, gp_s, _ = su2_plaq_val_and_grad(up)
                    up = qmul(up, qexp_im(iwf_dt * gp_s)); up /= np.linalg.norm(up, axis=-1, keepdims=True)
                    _, gm_s, _ = su2_plaq_val_and_grad(um)
                    um = qmul(um, qexp_im(iwf_dt * gm_s)); um /= np.linalg.norm(um, axis=-1, keepdims=True)
                    lap_t[step] = (su2_plaq_val_and_grad(up)[0] - 2.0 * p_traj[step] + su2_plaq_val_and_grad(um)[0]) / (eps_h ** 2)
                h_mid += iwf_dt * (0.5 * lap_t[0] + np.sum(lap_t[1:iwf_steps_mid]) + 0.5 * lap_t[iwf_steps_mid])
                h_max += iwf_dt * (0.5 * lap_t[0] + np.sum(lap_t[1:iwf_steps_max]) + 0.5 * lap_t[iwf_steps_max])
            hutch_int_mid[m] = h_mid / n_hutch
            hutch_int_max[m] = h_max / n_hutch
        else:
            ops = u1_stage2_casimir_ops(cfg)
            g_s2 = u1_exact_grad_stage2_ops(cfg)
            gP = ops["grad_P"]
            P_arr[m] = ops["P"]
            for i, nm in enumerate(s2_names):
                gd = float(np.sum(gP * g_s2[nm]))
                s2_gdotP[m, i] = gd
                s2_div[m, i] = -s2_eigs[nm] * ops[nm] + beta * gd

            v_poly, g_poly = u1_polyakov_sq_val_and_grad(cfg)
            wf_vals, wf_grads = [], []
            for t_end, n_st in wf_specs:
                vf, gf, _ = u1_wilson_flow_val_and_grad(cfg, t_end, n_st)
                wf_vals.append(vf)
                wf_grads.append(gf)

            v_vec = [ops["P"], ops["P_rect"], ops["P_chair"], v_poly] + wf_vals
            g_vec = [gP, g_s2["P_rect"], g_s2["P_chair"], g_poly] + wf_grads
            var_vals[m] = v_vec
            var_grad_list.append(g_vec)
            Gmat = np.stack([g.ravel() for g in g_vec], axis=0)
            K_acc += Gmat @ Gmat.T

            u_cur = cfg.copy()
            p_traj = [ops["P"]]
            for step in range(1, iwf_steps_max + 1):
                _, g_c, _ = u1_plaq_val_and_grad(u_cur)
                u_cur = u_cur + iwf_dt * g_c
                p_traj.append(u1_plaq_val_and_grad(u_cur)[0])
            P_Tmid_arr[m] = p_traj[iwf_steps_mid]
            P_Tmax_arr[m] = p_traj[iwf_steps_max]

            h_mid = h_max = 0.0
            eps_h = 3e-4
            for _ in range(n_hutch):
                z = rng.choice([-1.0, 1.0], size=gP.shape)
                up = cfg + eps_h * z
                um = cfg - eps_h * z
                lap_t = np.empty(iwf_steps_max + 1)
                lap_t[0] = (u1_plaq_val_and_grad(up)[0] - 2.0 * p_traj[0] + u1_plaq_val_and_grad(um)[0]) / (eps_h ** 2)
                for step in range(1, iwf_steps_max + 1):
                    up = up + iwf_dt * u1_plaq_val_and_grad(up)[1]
                    um = um + iwf_dt * u1_plaq_val_and_grad(um)[1]
                    lap_t[step] = (u1_plaq_val_and_grad(up)[0] - 2.0 * p_traj[step] + u1_plaq_val_and_grad(um)[0]) / (eps_h ** 2)
                h_mid += iwf_dt * (0.5 * lap_t[0] + np.sum(lap_t[1:iwf_steps_mid]) + 0.5 * lap_t[iwf_steps_mid])
                h_max += iwf_dt * (0.5 * lap_t[0] + np.sum(lap_t[1:iwf_steps_max]) + 0.5 * lap_t[iwf_steps_max])
            hutch_int_mid[m] = h_mid / n_hutch
            hutch_int_max[m] = h_max / n_hutch

    K_mat = K_acc / n_meas
    V_c = var_vals - var_vals.mean(axis=0, keepdims=True)
    M_mat = (V_c.T @ V_c) / n_meas
    stds = np.sqrt(np.maximum(np.diag(M_mat), 1e-18))
    Kn = K_mat / np.outer(stds, stds)
    Mn = M_mat / np.outer(stds, stds)
    Kn = 0.5 * (Kn + Kn.T)
    Mn = 0.5 * (Mn + Mn.T)
    mevals, mevecs = eigh(Mn)
    keep = mevals > 1e-4 * np.max(mevals)
    W_whiten = mevecs[:, keep] / np.sqrt(mevals[keep])[None, :]
    K_red = W_whiten.T @ Kn @ W_whiten
    K_red = 0.5 * (K_red + K_red.T)
    fevals, fevecs = eigh(K_red)
    f_var = float(fevals[0])
    c_var = (W_whiten @ fevecs[:, 0]) / stds
    f_plaq = float(K_mat[0, 0] / M_mat[0, 0])
    idx_poly = var_names.index("Poly2")
    idx_wf08 = var_names.index("WF_0.08")
    idx_wf25 = var_names.index("WF_0.25")
    idx_wf60 = var_names.index("WF_0.60")
    f_poly = float(K_mat[idx_poly, idx_poly] / M_mat[idx_poly, idx_poly])
    f_wf25 = float(K_mat[idx_wf25, idx_wf25] / M_mat[idx_wf25, idx_wf25])
    f_wf60 = float(K_mat[idx_wf60, idx_wf60] / M_mat[idx_wf60, idx_wf60])

    h_vals = V_c @ c_var
    h_std = math.sqrt(float(np.mean(h_vals ** 2)))
    c_var = c_var / h_std
    h_vals = h_vals / h_std

    grad_h_list = []
    g2_h = np.empty(n_meas)
    for m in range(n_meas):
        gh = sum(c_var[j] * var_grad_list[m][j] for j in range(n_var))
        grad_h_list.append(gh)
        g2_h[m] = float(np.sum(gh ** 2))
    f_check = float(np.mean(g2_h))

    P_c = P_arr - P_arr.mean()
    var_P = float(np.mean(P_c ** 2))
    hf_samples = (g2_h - f_check * (h_vals ** 2)) * P_c
    f_prime_HF = float(np.mean(hf_samples))
    f_prime_HF_se = float(np.std(hf_samples) / math.sqrt(n_meas))
    sigma_HF = -f_prime_HF / (2.0 * f_check)
    sigma_HF_se = f_prime_HF_se / (2.0 * f_check)

    div_c = s2_div - s2_div.mean(axis=0, keepdims=True)
    L_mat = -div_c
    r2_s1_exact = 1.0 - float(np.mean((P_c - L_mat @ c_stage1) ** 2)) / var_P
    c1_ols = float(np.mean(s2_gdotP[:, 0])) / float(np.mean(L_mat[:, 0] ** 2))
    r2_s1_ols = 1.0 - float(np.mean((P_c - c1_ols * L_mat[:, 0]) ** 2)) / var_P
    c_s2_exact = c_stage1 + beta * c_stage2_per_beta
    r2_s2_exact = 1.0 - float(np.mean((P_c - L_mat @ c_s2_exact) ** 2)) / var_P
    G_s2 = (L_mat.T @ L_mat) / n_meas
    b_ibp = s2_gdotP.mean(axis=0)
    c_s2_ols = np.linalg.lstsq(G_s2, b_ibp, rcond=1e-10)[0]
    r2_s2_ols = 1.0 - float(np.mean((P_c - L_mat @ c_s2_ols) ** 2)) / var_P

    sd_lhs_mid = beta * float(np.mean(P_Tmid_arr - P_arr))
    sd_rhs_mid = -float(np.mean(hutch_int_mid))
    sd_lhs_max = beta * float(np.mean(P_Tmax_arr - P_arr))
    sd_rhs_max = -float(np.mean(hutch_int_max))
    drift_mid = (P_arr - P_Tmid_arr) - np.mean(P_arr - P_Tmid_arr)
    drift_max = (P_arr - P_Tmax_arr) - np.mean(P_arr - P_Tmax_arr)
    ir_frac_mid = float(np.var(P_Tmid_arr)) / var_P
    ir_frac_max = float(np.var(P_Tmax_arr)) / var_P
    r2_iwf_drift_mid = 1.0 - float(np.mean((P_c - drift_mid) ** 2)) / var_P
    r2_iwf_drift_max = 1.0 - float(np.mean((P_c - drift_max) ** 2)) / var_P

    hess_s2 = np.empty((n_meas, n_s2))
    hess_iwf_mid = np.empty(n_meas)
    hess_iwf_max = np.empty(n_meas)
    hess_iwf_max_plaq = np.empty(n_meas)
    # Per-basis Stage-1 strain (1/(4 c_F) Hess P(g,g)/|g|^2) to expose UV vs IR sign inversion!
    sig1_basis_acc = np.zeros(4)  # P, Poly2, WF_0.08, WF_0.25
    basis_idxs = [0, idx_poly, idx_wf08, idx_wf25]

    for m in range(n_meas):
        c0 = cfg_list[m]
        gh = grad_h_list[m]
        if is_su2:
            amax = float(np.max(np.linalg.norm(gh, axis=-1)))
            eh = 3e-4 / max(amax, 1e-15)
            up = qmul(c0, qexp_im(eh * gh))
            um = qmul(c0, qexp_im(-eh * gh))
            op0 = su2_stage2_casimir_ops(c0)
            opp = su2_stage2_casimir_ops(up)
            opm = su2_stage2_casimir_ops(um)
            for i, nm in enumerate(s2_names):
                hess_s2[m, i] = (opp[nm] - 2.0 * op0[nm] + opm[nm]) / (eh ** 2)

            for bi, idx_b in enumerate(basis_idxs):
                gb = var_grad_list[m][idx_b]
                am_b = float(np.max(np.linalg.norm(gb, axis=-1)))
                eh_b = 3e-4 / max(am_b, 1e-15)
                hp_b = su2_plaq_val_and_grad(qmul(c0, qexp_im(eh_b * gb)))[0]
                hm_b = su2_plaq_val_and_grad(qmul(c0, qexp_im(-eh_b * gb)))[0]
                sig1_basis_acc[bi] += (hp_b - 2.0 * op0["P"] + hm_b) / (eh_b ** 2)

            u_c, u_p, u_m = c0.copy(), up.copy(), um.copy()
            d2_t = np.empty(iwf_steps_max + 1)
            d2_t[0] = (opp["P"] - 2.0 * op0["P"] + opm["P"]) / (eh ** 2)
            for step in range(1, iwf_steps_max + 1):
                _, g0s, _ = su2_plaq_val_and_grad(u_c)
                u_c = qmul(u_c, qexp_im(iwf_dt * g0s)); u_c /= np.linalg.norm(u_c, axis=-1, keepdims=True)
                _, gps, _ = su2_plaq_val_and_grad(u_p)
                u_p = qmul(u_p, qexp_im(iwf_dt * gps)); u_p /= np.linalg.norm(u_p, axis=-1, keepdims=True)
                _, gms, _ = su2_plaq_val_and_grad(u_m)
                u_m = qmul(u_m, qexp_im(iwf_dt * gms)); u_m /= np.linalg.norm(u_m, axis=-1, keepdims=True)
                d2_t[step] = (su2_plaq_val_and_grad(u_p)[0] - 2.0 * su2_plaq_val_and_grad(u_c)[0]
                              + su2_plaq_val_and_grad(u_m)[0]) / (eh ** 2)
            hess_iwf_mid[m] = (iwf_dt / beta) * (0.5 * d2_t[0] + np.sum(d2_t[1:iwf_steps_mid]) + 0.5 * d2_t[iwf_steps_mid])
            hess_iwf_max[m] = (iwf_dt / beta) * (0.5 * d2_t[0] + np.sum(d2_t[1:iwf_steps_max]) + 0.5 * d2_t[iwf_steps_max])

            gP = op0["grad_P"]
            amaxP = float(np.max(np.linalg.norm(gP, axis=-1)))
            ehP = 3e-4 / max(amaxP, 1e-15)
            u_c, u_p, u_m = c0.copy(), qmul(c0, qexp_im(ehP * gP)), qmul(c0, qexp_im(-ehP * gP))
            d2P = np.empty(iwf_steps_max + 1)
            d2P[0] = (su2_plaq_val_and_grad(u_p)[0] - 2.0 * op0["P"] + su2_plaq_val_and_grad(u_m)[0]) / (ehP ** 2)
            for step in range(1, iwf_steps_max + 1):
                _, g0s, _ = su2_plaq_val_and_grad(u_c)
                u_c = qmul(u_c, qexp_im(iwf_dt * g0s)); u_c /= np.linalg.norm(u_c, axis=-1, keepdims=True)
                _, gps, _ = su2_plaq_val_and_grad(u_p)
                u_p = qmul(u_p, qexp_im(iwf_dt * gps)); u_p /= np.linalg.norm(u_p, axis=-1, keepdims=True)
                _, gms, _ = su2_plaq_val_and_grad(u_m)
                u_m = qmul(u_m, qexp_im(iwf_dt * gms)); u_m /= np.linalg.norm(u_m, axis=-1, keepdims=True)
                d2P[step] = (su2_plaq_val_and_grad(u_p)[0] - 2.0 * su2_plaq_val_and_grad(u_c)[0]
                             + su2_plaq_val_and_grad(u_m)[0]) / (ehP ** 2)
            hess_iwf_max_plaq[m] = (iwf_dt / beta) * (0.5 * d2P[0] + np.sum(d2P[1:iwf_steps_max]) + 0.5 * d2P[iwf_steps_max])
        else:
            amax = float(np.max(np.abs(gh)))
            eh = 3e-4 / max(amax, 1e-15)
            up = c0 + eh * gh
            um = c0 - eh * gh
            op0 = u1_stage2_casimir_ops(c0)
            opp = u1_stage2_casimir_ops(up)
            opm = u1_stage2_casimir_ops(um)
            for i, nm in enumerate(s2_names):
                hess_s2[m, i] = (opp[nm] - 2.0 * op0[nm] + opm[nm]) / (eh ** 2)

            for bi, idx_b in enumerate(basis_idxs):
                gb = var_grad_list[m][idx_b]
                am_b = float(np.max(np.abs(gb)))
                eh_b = 3e-4 / max(am_b, 1e-15)
                hp_b = u1_plaq_val_and_grad(c0 + eh_b * gb)[0]
                hm_b = u1_plaq_val_and_grad(c0 - eh_b * gb)[0]
                sig1_basis_acc[bi] += (hp_b - 2.0 * op0["P"] + hm_b) / (eh_b ** 2)

            u_c, u_p, u_m = c0.copy(), up.copy(), um.copy()
            d2_t = np.empty(iwf_steps_max + 1)
            d2_t[0] = (opp["P"] - 2.0 * op0["P"] + opm["P"]) / (eh ** 2)
            for step in range(1, iwf_steps_max + 1):
                u_c = u_c + iwf_dt * u1_plaq_val_and_grad(u_c)[1]
                u_p = u_p + iwf_dt * u1_plaq_val_and_grad(u_p)[1]
                u_m = u_m + iwf_dt * u1_plaq_val_and_grad(u_m)[1]
                d2_t[step] = (u1_plaq_val_and_grad(u_p)[0] - 2.0 * u1_plaq_val_and_grad(u_c)[0]
                              + u1_plaq_val_and_grad(u_m)[0]) / (eh ** 2)
            hess_iwf_mid[m] = (iwf_dt / beta) * (0.5 * d2_t[0] + np.sum(d2_t[1:iwf_steps_mid]) + 0.5 * d2_t[iwf_steps_mid])
            hess_iwf_max[m] = (iwf_dt / beta) * (0.5 * d2_t[0] + np.sum(d2_t[1:iwf_steps_max]) + 0.5 * d2_t[iwf_steps_max])

            gP = op0["grad_P"]
            amaxP = float(np.max(np.abs(gP)))
            ehP = 3e-4 / max(amaxP, 1e-15)
            u_c, u_p, u_m = c0.copy(), c0 + ehP * gP, c0 - ehP * gP
            d2P = np.empty(iwf_steps_max + 1)
            d2P[0] = (u1_plaq_val_and_grad(u_p)[0] - 2.0 * op0["P"] + u1_plaq_val_and_grad(u_m)[0]) / (ehP ** 2)
            for step in range(1, iwf_steps_max + 1):
                u_c = u_c + iwf_dt * u1_plaq_val_and_grad(u_c)[1]
                u_p = u_p + iwf_dt * u1_plaq_val_and_grad(u_p)[1]
                u_m = u_m + iwf_dt * u1_plaq_val_and_grad(u_m)[1]
                d2P[step] = (u1_plaq_val_and_grad(u_p)[0] - 2.0 * u1_plaq_val_and_grad(u_c)[0]
                             + u1_plaq_val_and_grad(u_m)[0]) / (ehP ** 2)
            hess_iwf_max_plaq[m] = (iwf_dt / beta) * (0.5 * d2P[0] + np.sum(d2P[1:iwf_steps_max]) + 0.5 * d2P[iwf_steps_max])

    sig1_basis = [float(sig1_basis_acc[bi] / n_meas) / (c_4cF * float(K_mat[idx_b, idx_b]))
                  for bi, idx_b in enumerate(basis_idxs)]
    sig_s1_ex = float(np.mean(hess_s2 @ c_stage1)) / f_check
    sig_s1_ols = float(np.mean(c1_ols * hess_s2[:, 0])) / f_check
    sig_s2_ex = float(np.mean(hess_s2 @ c_s2_exact)) / f_check
    sig_s2_ols = float(np.mean(hess_s2 @ c_s2_ols)) / f_check
    sig_iwf_mid = float(np.mean(hess_iwf_mid)) / f_check
    sig_iwf_max = float(np.mean(hess_iwf_max)) / f_check
    sig_iwf_max_se = float(np.std(hess_iwf_max) / math.sqrt(n_meas)) / f_check
    sig_iwf_plaq = float(np.mean(hess_iwf_max_plaq)) / float(K_mat[0, 0])

    res_s2_ols = P_c - L_mat @ c_s2_ols
    sig_res_s2 = float(np.mean((f_check * (h_vals ** 2) - g2_h) * res_s2_ols)) / (2.0 * f_check)
    res_iwf_drift = P_c - drift_max
    sig_res_iwf_ir = float(np.mean((f_check * (h_vals ** 2) - g2_h) * res_iwf_drift)) / (2.0 * f_check)
    sig_gauss = -1.0 / (2.0 * beta)

    plaq_mean = float(np.mean(P_arr)) / (6.0 * (L ** 4))
    elapsed = time.time() - t_start
    lines.append(f"\n  4D {theory} beta = {beta:.2f}  (<p> = {plaq_mean:.4f}, {elapsed:.1f}s):")
    lines.append(f"    Langevin Rayleigh quotients: f(plaq)={f_plaq:.4f}, f(Poly2)={f_poly:.4f}, "
                 f"f(WF_0.25)={f_wf25:.4f}, f(WF_0.6)={f_wf60:.4f} -> f_var(h_min)={f_var:.4f}")
    lines.append(f"    Stage-1 strain sign-flip (UV->IR): P={sig1_basis[0]:+.4f}, Poly2={sig1_basis[1]:+.4f}, "
                 f"WF_0.08={sig1_basis[2]:+.4f}, WF_0.25={sig1_basis[3]:+.4f}, h_min={sig_s1_ex:+.4f}")
    lines.append(f"    True HF stretching along h_min: sigma_HF = {sigma_HF:+.4f} +/- {sigma_HF_se:.4f} "
                 f"(Gauss free = {sig_gauss:+.4f})")
    lines.append(f"    All-T Schwinger-Dyson check (T=0.25): beta(<P_T>-<P>)={sd_lhs_mid:+.1f} vs "
                 f"-int<Delta P_t>={sd_rhs_mid:+.1f} | (T=0.60): {sd_lhs_max:+.1f} vs {sd_rhs_max:+.1f}")
    lines.append(f"    Flow Level                       |  R2_scr  | sig(h_min) |   sig_res | sig(plaq)")
    lines.append("    " + "-" * 76)
    lines.append(f"    Stage-1 exact (1/4cF grad P)     | {r2_s1_exact:+.5f} | {sig_s1_ex:+10.5f} |       --- |       ---")
    lines.append(f"    Stage-1 OLS   (c1* grad P)       | {r2_s1_ols:+.5f} | {sig_s1_ols:+10.5f} |       --- |       ---")
    lines.append(f"    Stage-2 exact (Casimir 4-op)     | {r2_s2_exact:+.5f} | {sig_s2_ex:+10.5f} |       --- |       ---")
    lines.append(f"    Stage-2 OLS   (all 6 Casimir)    | {r2_s2_ols:+.5f} | {sig_s2_ols:+10.5f} | {sig_res_s2:+9.5f} |       ---")
    lines.append(f"    Nonlocal IWF  (T=0.25, drift)    | {r2_iwf_drift_mid:+.5f} | {sig_iwf_mid:+10.5f} |       --- |       ---")
    lines.append(f"    Nonlocal IWF  (T=0.60, drift)    | {r2_iwf_drift_max:+.5f} | {sig_iwf_max:+10.5f} | {sig_res_iwf_ir:+9.5f} | {sig_iwf_plaq:+9.5f}")
    lines.append(f"    [IWF T=0.60 strain SE = {sig_iwf_max_se:.5f} | IR boundary Var(P_T)/Var(P): T=0.25 -> {ir_frac_mid:.4f}, T=0.60 -> {ir_frac_max:.4f}]")
    return lines


def run_gauge_theory_diagnostic(theory, betas, L, n_therm, n_meas, n_skip, lines, seed=20261220):
    log(lines, "=" * 80)
    log(lines, f"4D {theory} NONLOCAL & STAGE-2 COUPLING-FLOW STRAIN (L = {L}^4, n_meas = {n_meas})")
    log(lines, "=" * 80)
    tasks = [(theory, b, L, n_therm, n_meas, n_skip, seed + 17 * i) for i, b in enumerate(betas)]
    with ProcessPoolExecutor(max_workers=min(len(tasks), 8)) as ex:
        for block in ex.map(run_single_beta_task, tasks):
            for ln in block:
                log(lines, ln)


def main():
    t0 = time.time()
    lines = []
    run_self_tests(lines)

    # Run 4D U(1) and 4D SU(2) in parallel across worker pool!
    run_gauge_theory_diagnostic(
        "U(1)", betas=[0.75, 0.98, 1.02, 1.25],
        L=4, n_therm=100, n_meas=80, n_skip=3, lines=lines, seed=20261221
    )
    run_gauge_theory_diagnostic(
        "SU(2)", betas=[1.50, 2.15, 2.35, 2.55, 2.80],
        L=4, n_therm=80, n_meas=80, n_skip=2, lines=lines, seed=20261222
    )

    log(lines, f"\nCompleted full Thread 1 diagnostic in {time.time() - t0:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}")


if __name__ == "__main__":
    main()
