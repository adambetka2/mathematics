import math
import numpy as np
from scipy.optimize import linear_sum_assignment, minimize

def test_global_2d_coupled_3arc():
    print("=== TEST 2A: GLOBAL 2D COUPLED 3-ARC REARRANGEMENT Stab_rho(E) <= D_{3,rho}[L] ===")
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

    profiles = []
    L1 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L1[a] = [4, 24, 8] if a < M_r // 2 else [15, 1, 20]
    profiles.append(("step_asym [4,24,8]->[15,1,20]", L1))

    L2 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L2[a] = [24, 6, 6] if a < M_r // 2 else [6, 15, 15]
    profiles.append(("step_sym [24,6,6]->[6,15,15]", L2))

    L3 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L3[a] = [26, 5, 5] if (3 <= a <= 7) else [2, 17, 17]
    profiles.append(("band_sym [2,17,17]-[26,5,5]", L3))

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

    L5 = np.zeros((M_r, 3), dtype=int)
    for a in range(M_r):
        L5[a] = [4, 24, 8] if (a % 2 == 0) else [18, 2, 16]
    profiles.append(("alternating_shells", L5))

    rng = np.random.default_rng(123)

    for rho in [0.5, 0.8, 0.95]:
        s2 = 1.0 - rho**2
        R = r[:, None]
        S = r[None, :]
        z_mat = rho * R * S / s2
        W = (R * S / s2) * np.exp(-((R - S)**2 + 2.0 * (1.0 - rho) * R * S) / (2.0 * s2)) * dr[:, None] * dr[None, :]
        K_full = W[:, :, None, None] * np.exp(z_mat[:, :, None, None] * (cos_ang[None, None, :, :] - 1.0)) / (N_th * N_th)

        def eval_2d(E):
            total = 0.0
            for c in range(3):
                M = (E == c).astype(float)
                total += float(np.einsum("ai,abij,bj->", M, K_full, M))
            return total

        print(f"\n  --- rho = {rho} ---")
        for pname, L in profiles:
            E_std = np.zeros((M_r, N_th), dtype=int)
            for a in range(M_r):
                c0, c1, c2 = L[a]
                arr = np.zeros(N_th, dtype=int)
                arr[:c0] = 0
                arr[c0:c0+c1] = 1
                arr[c0+c1:] = 2
                E_std[a] = np.roll(arr, -(c0 // 2))
            v_std = eval_2d(E_std)

            E_rot = E_std.copy()
            for _ in range(10):
                changed = False
                for a in range(M_r):
                    c0, c1, c2 = L[a]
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

            best_gen = -1e18
            best_E = None
            for trial in range(15):
                if trial == 0:
                    E = E_rot.copy()
                elif trial == 1:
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
    n = 18
    x_phys, w_phys = np.polynomial.hermite.hermgauss(n)
    x1 = x_phys * math.sqrt(2.0)
    w1 = w_phys / math.sqrt(math.pi)

    Psi = np.zeros((n, n))
    Psi[0] = 1.0
    Psi[1] = x1
    for k in range(1, n - 1):
        Psi[k + 1] = (x1 * Psi[k] - math.sqrt(k) * Psi[k - 1]) / math.sqrt(k + 1)
    err_orth = np.max(np.abs((Psi * w1[None, :]) @ Psi.T - np.eye(n)))
    print(f"  1D Hermite grid n={n}, orthonormality err={err_orth:.2e}")

    X, Y, Z = np.meshgrid(x1, x1, x1, indexing="ij")
    W3 = w1[:, None, None] * w1[None, :, None] * w1[None, None, :]
    W_flat = W3.ravel()
    pts = np.stack([X.ravel(), Y.ravel(), Z.ravel()], axis=1)
    N = len(W_flat)

    V4 = np.array([
        [ 1.0,  1.0,  1.0],
        [ 1.0, -1.0, -1.0],
        [-1.0,  1.0, -1.0],
        [-1.0, -1.0,  1.0],
    ]) / math.sqrt(3.0)

    def make_U_rho_1d(rho):
        lam = rho ** np.arange(n)
        return (Psi.T * lam[None, :]) @ (Psi * w1[None, :])

    def apply_U_rho(F, M1):
        T = np.tensordot(M1, F, axes=([1], [0]))
        T = np.tensordot(M1, T, axes=([1], [1])).transpose(1, 0, 2, 3)
        T = np.tensordot(M1, T, axes=([1], [2])).transpose(1, 2, 0, 3)
        return T

    def project_balanced(scores_flat, W_flat, q=4):
        eps = 1e-6
        def dual_obj_grad(c_red):
            c = np.concatenate([[0.0], c_red])
            s = (scores_flat - c[None, :]) / eps
            smax = np.max(s, axis=1, keepdims=True)
            ex = np.exp(s - smax)
            Z = np.sum(ex, axis=1, keepdims=True)
            p = ex / Z
            val = float(np.mean(c) + np.sum(W_flat * (eps * (smax[:, 0] + np.log(Z[:, 0])))))
            mass = W_flat @ p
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

        inits = []
        r2 = np.sum(pts**2, axis=1)
        V3 = np.array([[1.0, 0.0], [-0.5, math.sqrt(3)/2], [-0.5, -math.sqrt(3)/2]])
        s_ball = np.column_stack([pts[:, :2] @ V3.T, 1.5 - r2])
        inits.append(("ball+S3", s_ball))
        s_quad = np.column_stack([pts[:,0]+pts[:,1], pts[:,0]-pts[:,1], -pts[:,0]+pts[:,1], -pts[:,0]-pts[:,1]])
        inits.append(("2D_quads", s_quad))
        s_slab = np.column_stack([-2*pts[:,0]-1.5, -0.5*pts[:,0], 0.5*pts[:,0], 2*pts[:,0]-1.5])
        inits.append(("1D_slabs", s_slab))
        s_sad = np.column_stack([pts[:,0]**2 - pts[:,1]**2, pts[:,1]**2 - pts[:,2]**2, pts[:,2]**2 - pts[:,0]**2, pts[:,0]*pts[:,1]*pts[:,2]])
        inits.append(("quadratic_saddle", s_sad))
        for k in range(20):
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
