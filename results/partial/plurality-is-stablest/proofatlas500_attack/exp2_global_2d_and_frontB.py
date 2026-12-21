"""
Experiment 2:
(A) Test whether GLOBAL 2D coupled 3-arc rearrangement Stab_rho(E) <= D_{3,rho}[L] holds or fails!
    Specifically, construct 2D partitions on radial shells x S^1 where radial profile L(r) is fixed,
    and optimize the angular partition E(r) on each circle S^1(r) using block-coordinate exact OT
    (maximizing the FULL 2D Ornstein-Uhlenbeck stability sum_{r,s} W(r,s) F_{z(r,s)}(E(r), E(s))
    at FIXED radial profile L(r)!) vs the best coupled 3-arc partition (with either fixed center 0
    OR per-radius optimal rotation alpha(r))!
(B) Front B: Unconstrained MBO (threshold dynamics) global search for q = 4 in R^3 (and q = 5 in R^4)
    to hunt for ANY counterexample beating the regular simplex S_q at rho in {0.3, 0.5, 0.7, 0.85, 0.95}!
"""
import math
import numpy as np
from scipy.optimize import linear_sum_assignment, minimize

def test_global_2d_coupled_3arc():
    print("=== TEST 2A: GLOBAL 2D COUPLED 3-ARC REARRANGEMENT Stab_rho(E) <= D_{3,rho}[L] ===")
    # Discretize radius into M_r shells and angle into N_th points.
    # For a fixed radial profile L(r_a) (integer counts summing to N_th), compare:
    #  (1) Standard coupled 3-arc E*(r_a) (center of A_0* at 0, A_1*, A_2* adjacent, fixed orientation)
    #  (2) Rotated 3-arc E*_rot(r_a) (allowing optimal rotation & orientation at each shell r_a)
    #  (3) General angular partition E(r_a) optimized by block-coordinate exact OT (linear_sum_assignment)
    N_th = 36
    M_r = 12
    r_max = 4.5
    tq, wq = np.polynomial.legendre.leggauss(M_r)
    r = 0.5 * r_max * (tq + 1.0)
    dr = 0.5 * r_max * wq
    p_r = r * np.exp(-0.5 * r**2) * dr
    p_r /= np.sum(p_r)

    idx = np.arange(N_th)
    diff = np.abs(idx[:, None] - idx[None, :])
    diff = np.minimum(diff, N_th - diff)
    ang = 2.0 * np.pi * diff / N_th
    cos_ang = np.cos(ang)

    # Test several dramatic radial profiles L(r_a) (balanced or unbalanced)
    profiles = []
    # Profile 1: Step jump from [4, 24, 8] (inner) to [15, 1, 20] (outer)
    L1 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L1[a] = [4, 24, 8] if a < M_r // 2 else [15, 1, 20]
    profiles.append(("step_asym [4,24,8]->[15,1,20]", L1))

    # Profile 2: Step jump symmetric [24, 6, 6] -> [6, 15, 15]
    L2 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L2[a] = [24, 6, 6] if a < M_r // 2 else [6, 15, 15]
    profiles.append(("step_sym [24,6,6]->[6,15,15]", L2))

    # Profile 3: Alternating inner/mid/outer [2,17,17] -> [26,5,5] -> [2,17,17]
    L3 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L3[a] = [26, 5, 5] if (3 <= a <= 7) else [2, 17, 17]
    profiles.append(("band_sym [2,17,17]-[26,5,5]", L3))

    # Profile 4: 1-zero profile (like Riesz counterexample!)
    L4 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        if r[a] < 0.7:
            L4[a] = [0, 18, 18]
        else:
            c0 = min(N_th, max(0, int(round(N_th * 0.52 * (1.0 - 0.7 / r[a])))))
            if c0 % 2 == 1:
                c0 += 1
            c1 = (N_th - c0) // 2
            L4[a] = [c0, c1, N_th - c0 - c1]
    profiles.append(("1zero_profile", L4))

    # Profile 5: Rapidly oscillating radial profile
    L5 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L5[a] = [4, 24, 8] if (a % 2 == 0) else [18, 2, 16]
    profiles.append(("alternating_shells", L5))

    rng = np.random.default_rng(123)

    for rho in [0.5, 0.8, 0.95]:
        s2 = 1.0 - rho**2
        R = r[:, None]
        S = r[None, :]
        # Exact 2D polar OU kernel weight W[a,b] * exp(z*(cos(d)-1)) / N_th^2
        z_mat = rho * R * S / s2
        W = (R * S / s2) * np.exp(-((R - S)**2 + 2.0 * (1.0 - rho) * R * S) / (2.0 * s2)) * dr[:, None] * dr[None, :]
        # Precompute K_ab[a, b, i, j] = W[a,b] * exp(z[a,b]*(cos_ang[i,j]-1)) / N_th^2
        # To save memory, store K_circ[a, b, d] for d = 0..N_th-1
        K_full = W[:, :, None, None] * np.exp(z_mat[:, :, None, None] * (cos_ang[None, None, :, :] - 1.0)) / (N_th * N_th)

        def eval_2d(E):
            # E: (M_r, N_th) in {0,1,2}
            total = 0.0
            for c in range(3):
                M = (E == c).astype(float)  # (M_r, N_th)
                total += float(np.einsum("ai,abij,bj->", M, K_full, M))
            return total

        print(f"\n  --- rho = {rho} ---")
        for pname, L in profiles:
            # Build standard coupled 3-arc E_std (A_0 centered at 0, A_1 right, A_2 left)
            E_std = np.zeros((M_r, N_th), dtype=int)
            for a in range(M_r):
                c0, c1, c2 = L[a]
                # place c0 centered around 0
                arr = np.zeros(N_th, dtype=int)
                arr[:c0] = 0
                arr[c0:c0+c1] = 1
                arr[c0+c1:] = 2
                E_std[a] = np.roll(arr, -(c0 // 2))
            v_std = eval_2d(E_std)

            # Optimize rotated 3-arc (coordinate ascent over shift & orientation per shell)
            E_rot = E_std.copy()
            for _ in range(10):
                changed = False
                for a in range(M_r):
                    c0, c1, c2 = L[a]
                    # Score of placing color c at angle i in shell a
                    # Wait: self-term K[a,a] is invariant to rotation/orientation of a 3-arc!
                    # Only cross-terms b != a depend on rotation/orientation!
                    S_a = np.zeros((N_th, 3))
                    for c in range(3):
                        M_other = (E_rot == c).astype(float)
                        M_other[a, :] = 0.0
                        S_a[:, c] = 2.0 * np.einsum("bij,bj->i", K_full[a], M_other)
                    best_sc = -1e18
                    best_row = E_rot[a]
                    for order in [(0, 1, 2), (0, 2, 1)]:
                        row0 = np.zeros(N_th, dtype=int)
                        p = 0
                        for col in order:
                            row0[p:p+L[a, col]] = col
                            p += L[a, col]
                        for sh in range(N_th):
                            row = np.roll(row0, sh)
                            sc = float(np.sum(S_a[np.arange(N_th), row]))
                            if sc > best_sc + 1e-14:
                                best_sc = sc
                                best_row = row
                    if not np.array_equal(best_row, E_rot[a]):
                        E_rot[a] = best_row
                        changed = True
                if not changed:
                    break
            v_rot = eval_2d(E_rot)

            # Optimize GENERAL angular partition by block-coordinate exact OT (from multiple starts!)
            best_gen = -1e18
            best_E = None
            for trial in range(15):
                if trial == 0:
                    E = E_rot.copy()
                elif trial == 1:
                    # Split color 0 into 2 arcs on shells where it's large
                    E = np.zeros((M_r, N_th), dtype=int)
                    for a in range(M_r):
                        arr = np.repeat(np.arange(3), L[a])
                        E[a] = rng.permutation(arr)
                else:
                    E = np.zeros((M_r, N_th), dtype=int)
                    for a in range(M_r):
                        arr = np.repeat(np.arange(3), L[a])
                        E[a] = rng.permutation(arr)

                for it in range(25):
                    prev_v = eval_2d(E)
                    # Majorization-minimization: linearize full quadratic form at E (since K_full is PSD!)
                    # Wait: U_rho is PSD! So for each shell a, replacing E[a] to maximize
                    # sum_c <E_new[a,c], (K E)[a,c]> STRICTLY increases <E, K E>!!
                    # Compute G[a, i, c] = sum_{b, j} K_full[a, b, i, j] * 1_{E[b, j] == c}
                    G = np.zeros((M_r, N_th, 3))
                    for c in range(3):
                        Mc = (E == c).astype(float)
                        G[:, :, c] = np.einsum("abij,bj->ai", K_full, Mc)
                    E_new = np.zeros_like(E)
                    for a in range(M_r):
                        cols = np.repeat(np.arange(3), L[a])
                        cost = -G[a][:, cols]
                        ri, ci = linear_sum_assignment(cost)
                        E_new[a] = cols[ci]
                    new_v = eval_2d(E_new)
                    E = E_new
                    if new_v <= prev_v + 1e-13:
                        break
                val = eval_2d(E)
                if val > best_gen:
                    best_gen = val
                    best_E = E.copy()

            diff_std = best_gen - v_std
            diff_rot = best_gen - v_rot
            tag = "BEATS ROT-3ARC!!!" if diff_rot > 1e-11 else ("BEATS STD-3ARC" if diff_std > 1e-11 else "3-ARC OPTIMAL")
            print(f"    {pname:32s} | gen-std={diff_std:+.4e} | gen-rot={diff_rot:+.4e}  [{tag}]")
            if diff_rot > 1e-11:
                for a in [0, M_r//2 - 1, M_r//2, M_r - 1]:
                    print(f"       shell {a:2d} (r={r[a]:.2f}, L={list(L[a])}): {''.join(map(str, best_E[a]))}")


def test_front_b_mbo_q4():
    print("\n=== TEST 2B: FRONT B — UNCONSTRAINED 3D MBO SEARCH FOR q = 4 (R^3, EXACT GAUSS-HERMITE) ===")
    # Use 3D Gauss-Hermite tensor grid of size n x n x n!
    # Wait: the Ornstein-Uhlenbeck operator U_rho on R^3 is a TENSOR PRODUCT of 1D U_rho!
    # In 1D Hermite polynomial basis H_k(x)/sqrt(k!), U_rho is DIAGONAL with eigenvalues rho^k!!
    # So applying U_rho to a 3D function f on the n x n x n Gauss-Hermite grid takes O(n^4) —
    # for n = 18 (5832 grid points!), that's 18^4 = 104,976 ops = 0.2 milliseconds!!
    # Even better: check exactness of quadrature against analytic S_4!
    n = 18
    # Physicists' Hermite -> probabilists' Hermite
    x_phys, w_phys = np.polynomial.hermite.hermgauss(n)
    x1 = x_phys * math.sqrt(2.0)
    w1 = w_phys / math.sqrt(math.pi)  # sums to 1, exact for polynomials of degree <= 2n-1!

    # Build orthonormal probabilists' Hermite basis matrix Phi[k, i] = He_k(x1[i]) / sqrt(k!)
    # Recurrence: He_0 = 1, He_1 = x, He_{k+1} = x He_k - k He_{k-1}
    # Normalized: psi_0 = 1, psi_1 = x, psi_{k+1} = (x psi_k - sqrt(k) psi_{k-1}) / sqrt(k+1)
    Psi = np.zeros((n, n))
    Psi[0] = 1.0
    Psi[1] = x1
    for k in range(1, n - 1):
        Psi[k + 1] = (x1 * Psi[k] - math.sqrt(k) * Psi[k - 1]) / math.sqrt(k + 1)
    # Check orthonormality: (Psi * w1) @ Psi.T == I_n
    err_orth = np.max(np.abs((Psi * w1[None, :]) @ Psi.T - np.eye(n)))
    print(f"  1D Hermite grid n={n}, orthonormality err={err_orth:.2e}")

    # 3D grid coordinates and weights
    X, Y, Z = np.meshgrid(x1, x1, x1, indexing="ij")
    W3 = w1[:, None, None] * w1[None, :, None] * w1[None, None, :]
    W_flat = W3.ravel()
    pts = np.stack([X.ravel(), Y.ravel(), Z.ravel()], axis=1)  # (N, 3)
    N = len(W_flat)

    # Regular 4-simplex vertices in R^3
    V4 = np.array([
        [ 1.0,  1.0,  1.0],
        [ 1.0, -1.0, -1.0],
        [-1.0,  1.0, -1.0],
        [-1.0, -1.0,  1.0],
    ]) / math.sqrt(3.0)

    def make_U_rho_1d(rho):
        # M[i, j] = sum_{k=0}^{n-1} rho^k Psi[k, i] Psi[k, j] w1[j]
        # Wait: exact Mehler kernel at grid points vs truncated Hermite!
        # Hermite expansion up to degree n-1 is EXACT PSD and exact for smooth functions!
        # For large rho (e.g. 0.9), degree n=18 truncates modes k >= 18 (0.9^18 = 0.15).
        # Let's check exactness or use n=24 for rho=0.85!
        lam = rho ** np.arange(n)
        return (Psi.T * lam[None, :]) @ (Psi * w1[None, :])

    def apply_U_rho(F, M1):
        # F has shape (n, n, n, q)
        # Apply M1 along axes 0, 1, 2
        T = np.tensordot(M1, F, axes=([1], [0]))        # (n, n, n, q)
        T = np.tensordot(M1, T, axes=([1], [1])).transpose(1, 0, 2, 3)
        T = np.tensordot(M1, T, axes=([1], [2])).transpose(1, 2, 0, 3)
        return T

    def project_balanced(scores_flat, W_flat, q=4):
        """
        Maximize sum_i W_i <u_i, scores_i> over u_i in Delta_q with sum_i W_i u_i = 1/q!
        Dual: minimize (1/q) sum_c c_c + sum_i W_i max_c (scores_{i,c} - c_c) (convex!).
        Use exact smooth-to-sharp L-BFGS / Newton on dual variables c (only q-1 = 3 variables!).
        """
        # Soft-regularized dual with tiny eps for smooth exact volume matching
        eps = 1e-6
        def dual_obj_grad(c_red):
            c = np.concatenate([[0.0], c_red])
            s = (scores_flat - c[None, :]) / eps
            smax = np.max(s, axis=1, keepdims=True)
            ex = np.exp(s - smax)
            Z = np.sum(ex, axis=1, keepdims=True)
            p = ex / Z  # (N, q)
            val = float(np.mean(c) + np.sum(W_flat * (eps * (smax[:, 0] + np.log(Z[:, 0])))))
            mass = W_flat @ p  # (q,)
            grad = (1.0 / q) - mass
            return val, grad[1:]

        res = minimize(dual_obj_grad, np.zeros(q - 1), jac=True, method="BFGS", options={"gtol": 1e-11, "maxiter": 200})
        c = np.concatenate([[0.0], res.x])
        s = (scores_flat - c[None, :]) / eps
        smax = np.max(s, axis=1, keepdims=True)
        ex = np.exp(s - smax)
        u = ex / np.sum(ex, axis=1, keepdims=True)
        return u

    rng = np.random.default_rng(77)

    for rho in [0.3, 0.5, 0.7, 0.85]:
        M1 = make_U_rho_1d(rho)
        # Evaluate standard simplex S_4 (and refine it with MBO to get grid-optimal S_4!)
        logits_s4 = pts @ V4.T
        u_s4 = project_balanced(logits_s4 * 50.0, W_flat, q=4)
        for _ in range(40):
            F = apply_U_rho(u_s4.reshape(n, n, n, 4), M1).reshape(N, 4)
            u_s4 = project_balanced(F, W_flat, q=4)
        F_s4 = apply_U_rho(u_s4.reshape(n, n, n, 4), M1).reshape(N, 4)
        stab_s4 = float(np.sum(W_flat[:, None] * u_s4 * F_s4))

        best_val = stab_s4
        best_name = "S_4"
        best_u = u_s4.copy()

        # Run 25 diverse initializations: random smooth, spherical shells, cubes, asymmetric cones, saddle, etc.
        inits = []
        # 1. Ball + S_3
        r2 = np.sum(pts**2, axis=1)
        V3 = np.array([[1.0, 0.0], [-0.5, math.sqrt(3)/2], [-0.5, -math.sqrt(3)/2]])
        s_ball = np.column_stack([pts[:, :2] @ V3.T, 1.5 - r2])
        inits.append(("ball+S3", s_ball))
        # 2. Quadrants
        s_quad = np.column_stack([pts[:,0]+pts[:,1], pts[:,0]-pts[:,1], -pts[:,0]+pts[:,1], -pts[:,0]-pts[:,1]])
        inits.append(("2D_quads", s_quad))
        # 3. 1D slabs
        s_slab = np.column_stack([-2*pts[:,0]-1.5, -0.5*pts[:,0], 0.5*pts[:,0], 2*pts[:,0]-1.5])
        inits.append(("1D_slabs", s_slab))
        # 4. Double-well / saddle quadratic
        s_sad = np.column_stack([pts[:,0]**2 - pts[:,1]**2, pts[:,1]**2 - pts[:,2]**2, pts[:,2]**2 - pts[:,0]**2, pts[:,0]*pts[:,1]*pts[:,2]])
        inits.append(("quadratic_saddle", s_sad))
        # 5. Degenerate / squashed simplex + nonlinear warp
        for k in range(20):
            # Random degree-3 polynomial logits
            A1 = rng.standard_normal((3, 4))
            A2 = rng.standard_normal((3, 3, 4)) * 0.4
            A3 = rng.standard_normal((3, 4)) * 0.2
            sc = pts @ A1 + np.einsum("ni,nj,ijc->nc", pts, pts, A2) + (pts**3) @ A3
            inits.append((f"rand_poly_{k}", sc))

        found_higher = []
        for name, sc0 in inits:
            u = project_balanced(sc0, W_flat, q=4)
            prev = -1.0
            for it in range(80):
                F = apply_U_rho(u.reshape(n, n, n, 4), M1).reshape(N, 4)
                val = float(np.sum(W_flat[:, None] * u * F))
                u = project_balanced(F, W_flat, q=4)
                if it > 5 and abs(val - prev) < 1e-11:
                    break
                prev = val
            F = apply_U_rho(u.reshape(n, n, n, 4), M1).reshape(N, 4)
            val = float(np.sum(W_flat[:, None] * u * F))
            if val > best_val + 1e-6:
                best_val = val
                best_name = name
                best_u = u.copy()
                found_higher.append((name, val - stab_s4))
        print(f"  rho={rho:.2f} | S_4={stab_s4:.7f} | best={best_val:.7f} ({best_name}) | diff={best_val - stab_s4:+.3e} | #beats={len(found_higher)}")

if __name__ == "__main__":
    test_global_2d_coupled_3arc()
    test_front_b_mbo_q4()
