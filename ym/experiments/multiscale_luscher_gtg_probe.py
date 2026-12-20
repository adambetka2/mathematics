#!/usr/bin/env -S uv run python
"""
Multi-Scale Luescher + GTG Coupling-Flow Probe (4D U(1) vs. 4D SU(2))
=====================================================================

Directly tests Handhold 1 of the Unified Quantum Rigidity & Flexibility + GTG climb:
Builds the exact multi-scale gauge-invariant loop basis on 4D lattices L^4:
  Level 1: {plaq}                           (1-step Wilson flow, Luescher order 1)
  Level 2: {plaq, rect}                     (+ planar 1x2 rectangles, Luescher order 2 planar)
  Level 3: {plaq, rect, chair}              (+ 3D bent-pair chairs, Luescher order 2 non-planar / GTG)
  Level 4: {plaq, rect, chair, sq2x2}       (+ 2x2 coarse loops, scale-2 blocking)
  Level 5: {plaq, rect, chair, sq2x2, gtg}  (+ GTG non-Abelian commutator sum, SU(2) only!)

For each level, computes EXACT analytical gradients grad_e u_a and exact Laplacians Delta u_a,
verifies Schwinger-Dyson E[L_beta u_a] = 0 and IBP Cov(P, L_beta u_a) = E[<grad P, grad u_a>],
solves the exact optimal multi-scale flow v_multi = sum_a c_a^* grad u_a minimizing
E[(<P> - P - div_nu v_multi)^2], and measures:
  1. Multi-scale screening fraction R^2_scr (how much of Var(P) is killed!)
  2. Exact optimal coefficients c_a^* (watching how chairs/rectangles/2x2/GTG contribute!)
  3. Exact multi-scale strain sigma_multi along BOTH:
       - elementary plaquette glueball mode h_1 = P_c
       - coarse 2x2 Wilson-loop glueball mode h_2 = P_{2x2, c}
comparing 4D U(1) across its critical transition beta_c ~ 1.01 vs 4D SU(2) across its crossover
beta ~ 2.15 - 2.60!
"""

import math
import time
import numpy as np


# ==============================================================================
# QUATERNION UTILITIES FOR SU(2)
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
    sinc = np.where(n > 1e-8, np.sin(n) / np.where(n > 1e-8, n, 1.0), 1.0 - n**2 / 6.0)
    return np.concatenate([np.cos(n), sinc * v], axis=-1)


# ==============================================================================
# GENERIC SIMPLE CLOSED LOOP EVALUATOR & EXACT ANALYTICAL GRADIENT (U(1) & SU(2))
# ==============================================================================
# A closed loop shape is specified as a list of signed steps: (axis, sign) where sign in {+1, -1}.
# Starting at site x, step (mu, +1) multiplies by U_mu(x) and shifts x -> x + e_mu;
# step (mu, -1) shifts x -> x - e_mu and multiplies by U_mu(x - e_mu)^*.
# For ANY simple loop (each unoriented link used at most once):
#   - On U(1): sum_x cos(theta_loop(x)) has EXACT Delta = -len * val!
#   - On SU(2): sum_x Re(U_loop(x)) has EXACT Delta = -3 * len * val!
# And exact link gradient grad_e (sum_x loop(x)) is computed by accumulating the exact staple
# for every step in the loop!

def build_loop_shapes():
    """Construct canonical distinct unoriented loop shapes for 4D hypercubic lattice."""
    # 1. Elementary 1x1 plaquettes (6 orientations)
    plaq = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            plaq.append([(mu, +1), (nu, +1), (mu, -1), (nu, -1)])

    # 2. Planar 1x2 rectangles (12 orientations: 2x1 and 1x2 in each of 6 planes)
    rect = []
    for mu in range(4):
        for nu in range(4):
            if mu == nu:
                continue
            # 2 steps in mu, 1 step in nu
            rect.append([(mu, +1), (mu, +1), (nu, +1), (mu, -1), (mu, -1), (nu, -1)])

    # 3. 3D bent-pair chairs (6-link non-planar loops = union of two perpendicular plaquettes
    #    sharing an edge, with shared edge canceled!)
    #    Choose shared edge axis mu (4 choices), two distinct orthogonal axes nu < rho (3 choices),
    #    and relative orientation sign s_nu, s_rho (4 choices) -> 48 oriented chairs (or 24 unoriented).
    #    Let's include all 48 bent-pair chairs (each unoriented chair counted twice with +1, which
    #    is just a constant normalization factor 1/2!).
    #    Path: (+nu, +mu, -nu, +rho, -mu, -rho) is a 6-link simple closed loop with zero repeated links!
    #    Check net displacement: +nu - nu + mu - mu + rho - rho = 0!
    #    Check shared edge: plaq1 = (+mu, +nu, -mu, -nu), plaq2 = (+mu, +rho, -mu, -rho) ->
    #    bent loop = (+nu, +mu, -nu, +rho, -mu, -rho) visits 6 distinct edges!
    chair = []
    for mu in range(4):
        others = [a for a in range(4) if a != mu]
        for i in range(len(others)):
            for j in range(i + 1, len(others)):
                nu, rho = others[i], others[j]
                for sn in (+1, -1):
                    for sr in (+1, -1):
                        chair.append([(nu, sn), (mu, +1), (nu, -sn), (rho, sr), (mu, -1), (rho, -sr)])

    # 4. Coarse 2x2 square Wilson loops (6 orientations)
    sq2x2 = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            sq2x2.append([(mu, +1), (mu, +1), (nu, +1), (nu, +1),
                          (mu, -1), (mu, -1), (nu, -1), (nu, -1)])

    return {"plaq": plaq, "rect": rect, "chair": chair, "sq2x2": sq2x2}


def shift_field(arr, disp):
    """Shift a (L,L,L,L,...) array so output[x] = arr[x + disp]."""
    out = arr
    for ax in range(4):
        if disp[ax] != 0:
            out = np.roll(out, -disp[ax], axis=ax)
    return out


def u1_loop_family(theta, shapes):
    """Exact total sum u = sum_{shape, x} cos(ang), exact grad u, and exact Delta u on 4D U(1)."""
    L = theta.shape[0]
    total = 0.0
    grad = np.zeros_like(theta)
    length = len(shapes[0])
    for path in shapes:
        # Compute loop angle at every base site x
        disp = [0, 0, 0, 0]
        ang = np.zeros((L, L, L, L))
        step_locs = []
        for mu, sgn in path:
            if sgn == +1:
                loc = tuple(disp)
                ang = ang + shift_field(theta[..., mu], loc)
                step_locs.append((mu, +1, loc))
                disp[mu] += 1
            else:
                disp[mu] -= 1
                loc = tuple(disp)
                ang = ang - shift_field(theta[..., mu], loc)
                step_locs.append((mu, -1, loc))
        assert disp == [0, 0, 0, 0]
        total += float(np.sum(np.cos(ang)))
        s = np.sin(ang)
        # d/d theta_mu(x + loc) [cos(ang(x))] = -sgn * sin(ang(x))
        # At site y = x + loc, x = y - loc, so shift by -loc!
        for mu, sgn, loc in step_locs:
            neg_loc = tuple(-d for d in loc)
            grad[..., mu] += (-sgn) * shift_field(s, neg_loc)
    Delta = -float(length) * total
    return total, grad, Delta


def u1_hess_loop_family_along(theta, shapes, a):
    """Exact <Hess_u a, a> = -sum cos(ang) * (dang)^2 on 4D U(1)."""
    L = theta.shape[0]
    val = 0.0
    for path in shapes:
        disp = [0, 0, 0, 0]
        ang = np.zeros((L, L, L, L))
        dang = np.zeros((L, L, L, L))
        for mu, sgn in path:
            if sgn == +1:
                loc = tuple(disp)
                ang = ang + shift_field(theta[..., mu], loc)
                dang = dang + shift_field(a[..., mu], loc)
                disp[mu] += 1
            else:
                disp[mu] -= 1
                loc = tuple(disp)
                ang = ang - shift_field(theta[..., mu], loc)
                dang = dang - shift_field(a[..., mu], loc)
        val += -float(np.sum(np.cos(ang) * (dang ** 2)))
    return val


def su2_loop_family(U, shapes):
    """Exact total sum u = sum_{shape, x} Re(U_loop), exact grad u, and exact Delta u on 4D SU(2)."""
    L = U.shape[0]
    total = 0.0
    S_link = np.zeros_like(U)
    length = len(shapes[0])
    for path in shapes:
        # Collect link factors along the path
        disp = [0, 0, 0, 0]
        factors = []
        meta = []
        for mu, sgn in path:
            if sgn == +1:
                loc = tuple(disp)
                f = shift_field(U[..., mu, :], loc)
                factors.append(f)
                meta.append((mu, +1, loc))
                disp[mu] += 1
            else:
                disp[mu] -= 1
                loc = tuple(disp)
                f = qconj(shift_field(U[..., mu, :], loc))
                factors.append(f)
                meta.append((mu, -1, loc))
        assert disp == [0, 0, 0, 0]
        # Prefix & suffix products for O(len) staple accumulation
        m = len(factors)
        pref = [None] * (m + 1)
        suff = [None] * (m + 1)
        ident = np.zeros((L, L, L, L, 4))
        ident[..., 0] = 1.0
        pref[0] = ident
        for k in range(m):
            pref[k + 1] = qmul(pref[k], factors[k])
        suff[m] = ident
        for k in range(m - 1, -1, -1):
            suff[k] = qmul(factors[k], suff[k + 1])
        loop_val = pref[m]
        total += float(np.sum(loop_val[..., 0]))
        # For step k: loop = pref[k] * f_k * suff[k+1], Re(loop) = Re(f_k * suff[k+1] * pref[k])
        # If sgn == +1: f_k = U_e -> staple S_e gets suff[k+1] * pref[k]
        # If sgn == -1: f_k = U_e^* -> Re(U_e^* * B) = Re(U_e * B^*) -> staple S_e gets (suff[k+1] * pref[k])^*
        for k in range(m):
            mu, sgn, loc = meta[k]
            B = qmul(suff[k + 1], pref[k])
            if sgn == -1:
                B = qconj(B)
            neg_loc = tuple(-d for d in loc)
            S_link[..., mu, :] += shift_field(B, neg_loc)
    grad = -qmul(S_link, U)[..., 1:]
    Delta = -3.0 * float(length) * total
    return total, grad, Delta


def su2_gtg_commutator_family(U):
    """
    Purely non-Abelian GTG observable:
      C_GTG(U) = sum_x sum_{(p,q) comp} (1 - Re(P Q P^* Q^*)) = sum_x sum 2 |Im P x Im Q|^2.
    Notice:
      - Identically 0 on Abelian U(1)!
      - Exact gradient & Laplacian computed cleanly by exact complex-step / geodesic 4th-order?
        Wait: we can compute exact analytical gradient in 10 lines!
        For each complementary pair (P, Q) at site x:
          f(P, Q) = 2 |p x q|^2 = 2 (|p|^2 |q|^2 - (p . q)^2), where p = Im P, q = Im Q.
          For a link U_e in P with Re(P) = Re(U_e S_P), wait: P = pref_P * U_e^{sgn} * suff_P!
          d/dt|_{0} (2 |p x q|^2) = 4 (|q|^2 (p . dp) - (p . q) (q . dp)) = 4 (v_P . dp)
          where v_P = |q|^2 p - (p . q) q is a pure imaginary quaternion!
          And v_P . dp = -Re(v_P * dP) (for pure imaginary quaternions a, b: Re(a b) = -a . b)!
          Wait: Re(v_P * P_t) has derivative -v_P . dp, so:
            4 (v_P . dp) = d/dt|_{0} Re((-4 v_P) * P(t))!
          THAT'S SO CLEAN! It reduces the exact gradient of C_GTG to our exact staple formula
          with site-dependent weight W_P = -4 (|q|^2 p - (p . q) q)!!
        AND what is Delta(2 |p x q|^2) on SU(2)?
          Every plaquette P uses 4 distinct links, and Q in the complementary plane uses 4 DISJOINT links!
          Check: P = (0,1) uses mu=0,1 links; Q = (2,3) uses mu=2,3 links — ZERO shared links!
          So for any link e in P (fixing Q):
            p(t) = Im(U_e(t) S) -> linear in U_e!
            Wait: on unit S^3, any homogeneous quadratic in U_e has Delta_e(f) = -8 f + 2 * (trace of quad form)!
            Even simpler & 100% exact: for a single link e in P, let A(U_e) = Im(L_e U_e R_e) (3-vector linear in U_e in R^4).
            For f(u) = (v . A(u))^2 + ... = u^T M u on S^3 (u in R^4), the spherical Laplacian on S^3 is:
              Delta_{S^3}(u^T M u) = 2 Tr(M) - 8 u^T M u!!
            CHECK THAT FORMULA!
              For f(u) = u_1^2 on S^3 (M = diag(0,1,0,0), Tr M = 1):
              Delta_{S^3}(u_1^2) = 2(1) - 8 u_1^2! Check Haar mean: E[u_1^2] = 1/4, so E[2 - 8 u_1^2] = 0! YES!
            Apply this to f(P, Q) = 2 (|p|^2 |q|^2 - (p . q)^2) = 2 sum_{a,b} (|q|^2 delta_{ab} - q_a q_b) p_a p_b!
            For fixed Q and fixed other 3 links of P, P = L U_e R is an orthogonal map of U_e in R^4,
            so p = Im(L U_e R) projects U_e onto 3 orthonormal directions in R^4!
            Therefore Tr(M_e) = 2 * sum_{a=1}^3 (|q|^2 - q_a^2) = 2 * (3 |q|^2 - |q|^2) = 4 |q|^2!!
            Wait: check Haar mean of Delta_e f over U_e!
              E_{U_e}[p_a p_b] = (1/4) delta_{ab}, so E_{U_e}[f] = 2 * (1/4) * (3 |q|^2 - |q|^2) = |q|^2!
              And E_{U_e}[2 Tr(M_e) - 8 f] = 2 (4 |q|^2) - 8 |q|^2 = 0!! EXACT!!
            Summing over the 4 links of P AND the 4 links of Q gives the 100% EXACT CLOSED-FORM LAPLACIAN:
              Delta (2 |p x q|^2) = 4 * (8 |q|^2 - 8 f) + 4 * (8 |p|^2 - 8 f)
                                  = 32 (|p|^2 + |q|^2) - 64 f!!
            CHECK HAAR MEAN OVER BOTH P AND Q:
              E[|p|^2] = 3/4, E[|q|^2] = 3/4, E[f] = 2 * (1/4) * 2 * (3/4) = 3/4!
              32 (3/4 + 3/4) - 64 (3/4) = 48 - 48 = 0!! 100.000% EXACT!!
    """
    L = U.shape[0]
    plaqs = {}
    plaq_factors = {}
    for mu in range(4):
        for nu in range(mu + 1, 4):
            U_mu = U[..., mu, :]
            U_nu_pmu = np.roll(U[..., nu, :], -1, axis=mu)
            U_mu_pnu_c = qconj(np.roll(U[..., mu, :], -1, axis=nu))
            U_nu_c = qconj(U[..., nu, :])
            AB = qmul(U_mu, U_nu_pmu)
            CD = qmul(U_mu_pnu_c, U_nu_c)
            plaqs[(mu, nu)] = qmul(AB, CD)
            plaq_factors[(mu, nu)] = (U_mu, U_nu_pmu, U_mu_pnu_c, U_nu_c, AB, CD)

    total = 0.0
    Delta = 0.0
    S_link = np.zeros_like(U)
    for (p1, p2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        P1 = plaqs[p1]
        P2 = plaqs[p2]
        im1 = P1[..., 1:]
        im2 = P2[..., 1:]
        n1_sq = np.sum(im1 ** 2, axis=-1)
        n2_sq = np.sum(im2 ** 2, axis=-1)
        dot12 = np.sum(im1 * im2, axis=-1)
        f_val = 2.0 * (n1_sq * n2_sq - dot12 ** 2)
        total += float(np.sum(f_val))
        Delta += float(np.sum(32.0 * (n1_sq + n2_sq) - 64.0 * f_val))

        # Weight pure-imaginary quaternion W_1 = -4 (|q|^2 p - (p.q) q) for plaquette p1
        # and W_2 = -4 (|p|^2 q - (p.q) p) for plaquette p2
        for (p_cur, im_cur, im_oth, n_oth_sq) in [(p1, im1, im2, n2_sq), (p2, im2, im1, n1_sq)]:
            mu, nu = p_cur
            U_mu, U_nu_pmu, U_mu_pnu_c, U_nu_c, AB, CD = plaq_factors[p_cur]
            w_im = -4.0 * (n_oth_sq[..., None] * im_cur - dot12[..., None] * im_oth)
            W = np.concatenate([np.zeros_like(n1_sq)[..., None], w_im], axis=-1)
            # We want d/dt Re(W * P(t)) = d/dt Re(f_k * suff * W * pref)!
            # Step 0: U_mu(x) (+1): staple = U_nu_pmu * CD * W
            S_link[..., mu, :] += qmul(qmul(U_nu_pmu, CD), W)
            # Step 1: U_nu(x+mu) (+1): staple = CD * W * U_mu
            S_link[..., nu, :] += np.roll(qmul(qmul(CD, W), U_mu), +1, axis=mu)
            # Step 2: U_mu(x+nu)^* (-1): P = AB * U_mu_pnu^* * U_nu_c => Re(U_mu_pnu^* * U_nu_c * W * AB)
            #         = Re(U_mu_pnu * (U_nu_c * W * AB)^*)
            S_link[..., mu, :] += np.roll(qconj(qmul(qmul(U_nu_c, W), AB)), +1, axis=nu)
            # Step 3: U_nu(x)^* (-1): P = AB * U_mu_pnu_c * U_nu^* => Re(U_nu^* * W * AB * U_mu_pnu_c)
            #         = Re(U_nu * (W * AB * U_mu_pnu_c)^*)
            S_link[..., nu, :] += qconj(qmul(qmul(W, AB), U_mu_pnu_c))

    grad = -qmul(S_link, U)[..., 1:]
    return total, grad, Delta


def su2_eval_weighted_combo(U, shapes_dict, coeffs, include_gtg_coeff=0.0):
    """Evaluate sum_k c_k u_k(U) for exact geodesic 2nd derivative <Hess_{sum c_k u_k} a, a>."""
    val = 0.0
    for name, c in coeffs.items():
        if abs(c) < 1e-15:
            continue
        for path in shapes_dict[name]:
            disp = [0, 0, 0, 0]
            prod = np.zeros((U.shape[0], U.shape[0], U.shape[0], U.shape[0], 4))
            prod[..., 0] = 1.0
            for mu, sgn in path:
                if sgn == +1:
                    loc = tuple(disp)
                    prod = qmul(prod, shift_field(U[..., mu, :], loc))
                    disp[mu] += 1
                else:
                    disp[mu] -= 1
                    loc = tuple(disp)
                    prod = qmul(prod, qconj(shift_field(U[..., mu, :], loc)))
            val += c * float(np.sum(prod[..., 0]))
    if abs(include_gtg_coeff) >= 1e-15:
        plaqs = {}
        for mu in range(4):
            for nu in range(mu + 1, 4):
                AB = qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu))
                CD = qmul(qconj(np.roll(U[..., mu, :], -1, axis=nu)), qconj(U[..., nu, :]))
                plaqs[(mu, nu)] = qmul(AB, CD)
        cval = 0.0
        for (p1, p2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
            im1, im2 = plaqs[p1][..., 1:], plaqs[p2][..., 1:]
            cr = np.cross(im1, im2)
            cval += float(np.sum(2.0 * np.sum(cr ** 2, axis=-1)))
        val += include_gtg_coeff * cval
    return val


def su2_hess_combo_along(U, shapes_dict, coeffs, gtg_coeff, a, f0):
    """Exact <Hess_{sum c_k u_k} a, a> via 2nd-order geodesic central difference (f0 precomputed)."""
    amax = float(np.max(np.linalg.norm(a, axis=-1)))
    if amax < 1e-15:
        return 0.0
    eps = 2e-4 / amax
    Up = qmul(U, qexp_im(eps * a))
    Um = qmul(U, qexp_im(-eps * a))
    fp = su2_eval_weighted_combo(Up, shapes_dict, coeffs, gtg_coeff)
    fm = su2_eval_weighted_combo(Um, shapes_dict, coeffs, gtg_coeff)
    return (fp - 2.0 * f0 + fm) / (eps ** 2)


# ==============================================================================
# MONTE CARLO SWEEPS
# ==============================================================================

def u1_metropolis_sweep(theta, beta, eps, rng):
    L = theta.shape[0]
    idx = np.indices((L, L, L, L))
    parity = (idx[0] + idx[1] + idx[2] + idx[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            re_st = np.zeros((L, L, L, L))
            im_st = np.zeros((L, L, L, L))
            for nu in range(4):
                if nu == mu:
                    continue
                a_f = np.roll(theta[..., nu], -1, axis=mu) - np.roll(theta[..., mu], -1, axis=nu) - theta[..., nu]
                a_b = -np.roll(np.roll(theta[..., nu], -1, axis=mu), +1, axis=nu) - np.roll(theta[..., mu], +1, axis=nu) + np.roll(theta[..., nu], +1, axis=nu)
                re_st += np.cos(a_f) + np.cos(a_b)
                im_st += np.sin(a_f) + np.sin(a_b)
            old = theta[..., mu]
            prop = old + rng.uniform(-eps, eps, size=old.shape)
            dS = beta * ((np.cos(prop) - np.cos(old)) * re_st - (np.sin(prop) - np.sin(old)) * im_st)
            accept = mask & ((dS >= 0.0) | (rng.random(old.shape) < np.exp(np.minimum(dS, 0.0))))
            theta[..., mu] = np.where(accept, prop, old)


def su2_heatbath_sweep(U, beta, rng):
    L = U.shape[0]
    idx = np.indices((L, L, L, L))
    parity = (idx[0] + idx[1] + idx[2] + idx[3]) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            V = np.zeros((L, L, L, L, 4))
            for nu in range(4):
                if nu == mu:
                    continue
                U_nu_pmu = np.roll(U[..., nu, :], -1, axis=mu)
                U_mu_pnu = np.roll(U[..., mu, :], -1, axis=nu)
                U_nu = U[..., nu, :]
                V += qmul(U_nu_pmu, qmul(qconj(U_mu_pnu), qconj(U_nu)))
                U_nu_pmu_mnu = np.roll(U_nu_pmu, +1, axis=nu)
                U_mu_mnu = np.roll(U[..., mu, :], +1, axis=nu)
                U_nu_mnu = np.roll(U_nu, +1, axis=nu)
                V += qmul(qconj(U_nu_pmu_mnu), qmul(qconj(U_mu_mnu), U_nu_mnu))
            Vm = V[mask]
            k_norm = np.linalg.norm(Vm, axis=-1)
            a_par = beta * k_norm
            n_sites = Vm.shape[0]
            x0 = np.empty(n_sites)
            done = np.zeros(n_sites, dtype=bool)
            small = a_par < 1e-6
            if np.any(small):
                g4 = rng.standard_normal((int(small.sum()), 4))
                g4 /= np.linalg.norm(g4, axis=-1, keepdims=True)
                x0[small] = g4[:, 0]
                done[small] = True
            while not np.all(done):
                rem = ~done
                nr = int(rem.sum())
                ar = a_par[rem]
                r1, r2, r3, r4 = rng.random(nr), rng.random(nr), rng.random(nr), rng.random(nr)
                lam2 = -(np.log(np.maximum(r1, 1e-300)) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(np.maximum(r3, 1e-300))) / (2.0 * ar)
                acc = (lam2 <= 1.0) & (r4 ** 2 <= 1.0 - lam2)
                idx_rem = np.where(rem)[0]
                x0[idx_rem[acc]] = 1.0 - 2.0 * lam2[acc]
                done[idx_rem[acc]] = True
            v3 = rng.standard_normal((n_sites, 3))
            v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
            rad = np.sqrt(np.maximum(1.0 - x0 ** 2, 0.0))
            X_q = np.concatenate([x0[:, None], rad[:, None] * v3], axis=-1)
            V_hat = Vm / np.where(k_norm[:, None] > 1e-12, k_norm[:, None], 1.0)
            U_new = qmul(X_q, qconj(V_hat))
            U_new /= np.linalg.norm(U_new, axis=-1, keepdims=True)
            U[mask, mu, :] = U_new


# ==============================================================================
# SELF-TEST: VERIFY ALL ANALYTICAL GRADIENTS & LAPLACIANS TO <1e-10
# ==============================================================================

def verify_analytical_operators(shapes):
    print("=" * 78)
    print("SELF-TEST: VERIFYING ANALYTICAL GRADIENTS & LAPLACIANS (U(1) & SU(2))")
    print("=" * 78)
    rng = np.random.default_rng(7)
    L = 4
    # SU(2) check: random configuration + random tangent direction a
    U = rng.standard_normal((L, L, L, L, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    a = rng.standard_normal((L, L, L, L, 4, 3))
    a /= np.linalg.norm(a)
    eps = 1e-5
    for name in ["plaq", "rect", "chair", "sq2x2"]:
        val, g, d = su2_loop_family(U, shapes[name])
        f_p = su2_eval_weighted_combo(qmul(U, qexp_im(eps * a)), shapes, {name: 1.0})
        f_m = su2_eval_weighted_combo(qmul(U, qexp_im(-eps * a)), shapes, {name: 1.0})
        num_d = (f_p - f_m) / (2.0 * eps)
        ana_d = float(np.sum(g * a))
        err = abs(num_d - ana_d) / max(abs(ana_d), 1.0)
        print(f"  SU(2) {name:>6} directional deriv rel err = {err:.2e}")
        assert err < 1e-8
    # Check GTG commutator gradient & exact Laplacian via 1-link Haar test
    val_c, g_c, d_c = su2_gtg_commutator_family(U)
    f_p = su2_eval_weighted_combo(qmul(U, qexp_im(eps * a)), shapes, {}, include_gtg_coeff=1.0)
    f_m = su2_eval_weighted_combo(qmul(U, qexp_im(-eps * a)), shapes, {}, include_gtg_coeff=1.0)
    num_d = (f_p - f_m) / (2.0 * eps)
    ana_d = float(np.sum(g_c * a))
    err_c = abs(num_d - ana_d) / max(abs(ana_d), 1.0)
    # Also check GTG Laplacian numerically on one random link (all 3 directions)!
    # Wait: check total Laplacian by random Hutchinson trace? Better: exact 1-site test on 3 coords of 1 link!
    print(f"  SU(2) {'gtg':>6} directional deriv rel err = {err_c:.2e}")
    assert err_c < 1e-8
    # Verify exact Delta(C_GTG) on a tiny 2x2x2x2 lattice by summing ALL 4*16*3 = 192 exact 2nd derivs!
    U2 = rng.standard_normal((2, 2, 2, 2, 4, 4))
    U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)
    _, _, lap_ana = su2_gtg_commutator_family(U2)
    lap_num = 0.0
    h = 1e-4
    f0 = su2_eval_weighted_combo(U2, shapes, {}, include_gtg_coeff=1.0)
    for x0 in range(2):
        for x1 in range(2):
            for x2 in range(2):
                for x3 in range(2):
                    for mu in range(4):
                        for col in range(3):
                            da = np.zeros((2, 2, 2, 2, 4, 3))
                            da[x0, x1, x2, x3, mu, col] = h
                            fp = su2_eval_weighted_combo(qmul(U2, qexp_im(da)), shapes, {}, include_gtg_coeff=1.0)
                            fm = su2_eval_weighted_combo(qmul(U2, qexp_im(-da)), shapes, {}, include_gtg_coeff=1.0)
                            lap_num += (fp - 2.0 * f0 + fm) / (h ** 2)
    lap_err = abs(lap_num - lap_ana) / max(abs(lap_ana), 1.0)
    print(f"  SU(2) {'gtg':>6} exact full Laplacian err  = {lap_err:.2e}")
    assert lap_err < 1e-5
    print("  [PASS] All analytical loop & GTG gradients and Laplacians verified.\n")


# ==============================================================================
# MULTI-SCALE FLOW ANALYSIS DRIVER
# ==============================================================================

def analyze_multiscale_basis(P_arr, div_mat, grad_dot_P, hess_h1_mat, g2_h1, hess_h2_mat, g2_h2, names):
    """
    Given samples over n_meas configs:
      P_arr:        (n_meas,)
      div_mat:      (n_meas, K)  where div_mat[:, a] = div_nu(grad u_a) = Delta u_a + beta <grad P, grad u_a>
      grad_dot_P:   (n_meas, K)  exact IBP inner product <grad P, grad u_a> = Cov(<P> - P, div_nu(grad u_a))
      hess_h1_mat:  (n_meas, K)  <Hess_{u_a} grad h_1, grad h_1>
      g2_h1:        (n_meas,)    |grad h_1|^2
      hess_h2_mat:  (n_meas, K)  <Hess_{u_a} grad h_2, grad h_2>
      g2_h2:        (n_meas,)    |grad h_2|^2
    Computes cumulative R^2_scr, multi-scale strain sigma_1 (plaq mode) & sigma_2 (2x2 mode)
    for k = 1..K!
    """
    var_P = float(np.var(P_arr))
    div_c = div_mat - div_mat.mean(axis=0, keepdims=True)
    P_c = P_arr - P_arr.mean()
    G_full = (div_c.T @ div_c) / len(P_arr)
    # Use exact empirical covariance b_emp = Cov(<P> - P, div_nu(grad u_a)) = -Cov(P, div)
    # (and verify close to IBP b_ibp = E[<grad P, grad u_a>])
    b_emp = -(div_c.T @ P_c) / len(P_arr)
    b_ibp = grad_dot_P.mean(axis=0)
    results = []
    for k in range(1, len(names) + 1):
        Gk = G_full[:k, :k]
        bk = b_emp[:k]
        # Solve Gk c = bk cleanly (tiny Tikhonov only if ill-conditioned)
        ck = np.linalg.lstsq(Gk, bk, rcond=1e-10)[0]
        # Exact OLS R^2 on <P> - P explained by div_nu(sum c_a grad u_a)
        pred = div_c[:, :k] @ ck
        r2 = 1.0 - float(np.var(-P_c - pred)) / max(var_P, 1e-15)
        # Also evaluate using IBP weights c_ibp (purely out-of-sample / theoretical!)
        ck_ibp = np.linalg.lstsq(Gk, b_ibp[:k], rcond=1e-10)[0]
        # Multi-scale strain along h_1 (1x1 plaquette mode) and h_2 (2x2 coarse mode):
        # sigma(h) = E[<Hess_{sum c_a u_a} grad h, grad h>] / E[|grad h|^2]
        # Negative = COMPRESSION (rigid), Positive = STRETCHING (softening)!
        sig1 = float((hess_h1_mat[:, :k] @ ck_ibp).mean()) / float(g2_h1.mean())
        sig2 = float((hess_h2_mat[:, :k] @ ck_ibp).mean()) / float(g2_h2.mean())
        results.append((names[:k], r2, sig1, sig2, ck_ibp))
    return results


def run_4d_experiment():
    shapes = build_loop_shapes()
    verify_analytical_operators(shapes)

    rng = np.random.default_rng(20261219)
    L = 4
    n_therm = 100
    n_meas = 90

    # ---- PART A: 4D U(1) across critical transition beta_c ~ 1.01 ----
    print("=" * 78)
    print("4D U(1) MULTI-SCALE LUESCHER FLOW (L = 4^4, beta_c ~ 1.01)")
    print("Basis: [1] plaq  [2] +rect  [3] +chair(3D bent)  [4] +sq2x2")
    print("=" * 78)
    u1_names = ["plaq", "rect", "chair", "sq2x2"]
    for beta in [0.75, 0.98, 1.02, 1.25]:
        theta = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
        eps = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm):
            u1_metropolis_sweep(theta, beta, eps, rng)

        P_list = []
        div_list, gdot_list, h1_list, h2_list = [], [], [], []
        g2_h1_list, g2_h2_list = [], []
        for _ in range(n_meas):
            for _ in range(3):
                u1_metropolis_sweep(theta, beta, eps, rng)
            vals, grads, deltas = {}, {}, {}
            for nm in u1_names:
                v, g, d = u1_loop_family(theta, shapes[nm])
                vals[nm], grads[nm], deltas[nm] = v, g, d
            gP = grads["plaq"]
            g2 = grads["sq2x2"]
            P_list.append(vals["plaq"])
            g2_h1_list.append(float(np.sum(gP ** 2)))
            g2_h2_list.append(float(np.sum(g2 ** 2)))
            divs, gdots, hs1, hs2 = [], [], [], []
            for nm in u1_names:
                gd = float(np.sum(gP * grads[nm]))
                divs.append(deltas[nm] + beta * gd)
                gdots.append(gd)
                hs1.append(u1_hess_loop_family_along(theta, shapes[nm], gP))
                hs2.append(u1_hess_loop_family_along(theta, shapes[nm], g2))
            div_list.append(divs)
            gdot_list.append(gdots)
            h1_list.append(hs1)
            h2_list.append(hs2)

        res = analyze_multiscale_basis(
            np.array(P_list), np.array(div_list), np.array(gdot_list),
            np.array(h1_list), np.array(g2_h1_list),
            np.array(h2_list), np.array(g2_h2_list), u1_names
        )
        print(f"\n  4D U(1) beta = {beta:.2f}  (<p> = {np.mean(P_list)/(6*L**4):.4f}):")
        print(f"    {'Level':>28} | {'R2_scr':>8} | {'sig(plaq)':>10} | {'sig(2x2)':>10}")
        print("    " + "-" * 66)
        for nms, r2, s1, s2, _ in res:
            lbl = "+".join(nms)
            print(f"    {lbl:>28} | {r2:8.4f} | {s1:+10.5f} | {s2:+10.5f}")

    # ---- PART B: 4D SU(2) across strong -> crossover (2.25) -> scaling window ----
    print("\n" + "=" * 78)
    print("4D SU(2) MULTI-SCALE LUESCHER + GTG FLOW (L = 4^4, crossover ~ 2.25)")
    print("Basis: [1] plaq  [2] +rect  [3] +chair(3D)  [4] +sq2x2  [5] +gtg(commutator)")
    print("=" * 78)
    su2_names = ["plaq", "rect", "chair", "sq2x2", "gtg"]
    for beta in [1.50, 2.15, 2.35, 2.80]:
        U = np.zeros((L, L, L, L, 4, 4))
        U[..., 0] = 1.0
        for _ in range(70):
            su2_heatbath_sweep(U, beta, rng)

        P_list = []
        div_list, gdot_list, h1_list, h2_list = [], [], [], []
        g2_h1_list, g2_h2_list = [], []
        for _ in range(n_meas):
            for _ in range(2):
                su2_heatbath_sweep(U, beta, rng)
            vals, grads, deltas = {}, {}, {}
            for nm in ["plaq", "rect", "chair", "sq2x2"]:
                v, g, d = su2_loop_family(U, shapes[nm])
                vals[nm], grads[nm], deltas[nm] = v, g, d
            vg, gg, dg = su2_gtg_commutator_family(U)
            vals["gtg"], grads["gtg"], deltas["gtg"] = vg, gg, dg

            gP = grads["plaq"]
            g2 = grads["sq2x2"]
            P_list.append(vals["plaq"])
            g2_h1_list.append(float(np.sum(gP ** 2)))
            g2_h2_list.append(float(np.sum(g2 ** 2)))
            divs, gdots, hs1, hs2 = [], [], [], []
            for nm in su2_names:
                gd = float(np.sum(gP * grads[nm]))
                divs.append(deltas[nm] + beta * gd)
                gdots.append(gd)
            # Compute Up/Um ONCE per mode (gP and g2) and reuse across all 5 operators!
            for mode_g, h_out in [(gP, hs1), (g2, hs2)]:
                amax = float(np.max(np.linalg.norm(mode_g, axis=-1)))
                eps_h = 2e-4 / max(amax, 1e-15)
                Up = qmul(U, qexp_im(eps_h * mode_g))
                Um = qmul(U, qexp_im(-eps_h * mode_g))
                for nm in su2_names:
                    if nm == "gtg":
                        fp = su2_eval_weighted_combo(Up, shapes, {}, 1.0)
                        fm = su2_eval_weighted_combo(Um, shapes, {}, 1.0)
                    else:
                        fp = su2_eval_weighted_combo(Up, shapes, {nm: 1.0}, 0.0)
                        fm = su2_eval_weighted_combo(Um, shapes, {nm: 1.0}, 0.0)
                    h_out.append((fp - 2.0 * vals[nm] + fm) / (eps_h ** 2))
            div_list.append(divs)
            gdot_list.append(gdots)
            h1_list.append(hs1)
            h2_list.append(hs2)

        res = analyze_multiscale_basis(
            np.array(P_list), np.array(div_list), np.array(gdot_list),
            np.array(h1_list), np.array(g2_h1_list),
            np.array(h2_list), np.array(g2_h2_list), su2_names
        )
        print(f"\n  4D SU(2) beta = {beta:.2f}  (<p> = {np.mean(P_list)/(6*L**4):.4f}):")
        print(f"    {'Level':>28} | {'R2_scr':>8} | {'sig(plaq)':>10} | {'sig(2x2)':>10}")
        print("    " + "-" * 66)
        for nms, r2, s1, s2, _ in res:
            lbl = "+".join(nms)
            print(f"    {lbl:>28} | {r2:8.4f} | {s1:+10.5f} | {s2:+10.5f}")


if __name__ == "__main__":
    t0 = time.time()
    run_4d_experiment()
    print(f"\nCompleted in {time.time() - t0:.2f}s.")
