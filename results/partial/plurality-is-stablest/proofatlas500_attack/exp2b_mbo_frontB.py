"""
Experiment 2B (Fixed Temperature-Continuation Newton Dual):
Unconstrained global MBO (threshold dynamics) search for counterexamples to ProofAtlas #396
for q = 3 in R^2, q = 4 in R^3, and q = 5 in R^4!
"""
import math
import time
import numpy as np

def hermite_1d(n: int):
    x_phys, w_phys = np.polynomial.hermite.hermgauss(n)
    x1 = x_phys * math.sqrt(2.0)
    w1 = w_phys / math.sqrt(math.pi)
    Psi = np.zeros((n, n))
    Psi[0] = 1.0
    if n > 1:
        Psi[1] = x1
    for k in range(1, n - 1):
        Psi[k + 1] = (x1 * Psi[k] - math.sqrt(k) * Psi[k - 1]) / math.sqrt(k + 1)
    return x1, w1, Psi

def make_U_rho_1d(rho: float, w1, Psi):
    n = len(w1)
    lam = rho ** np.arange(n)
    return (Psi.T * lam[None, :]) @ (Psi * w1[None, :])

def apply_U_rho_nd(F, M1, d: int):
    T = F
    for ax in range(d):
        T = np.tensordot(M1, T, axes=([1], [ax]))
        T = np.moveaxis(T, 0, ax)
    return T

def solve_dual_eps(scores, W, q: int, c_init, eps: float):
    """Exact damped Newton for fixed eps > 0; guaranteed globally convergent."""
    c = c_init.copy()
    c -= c[0]
    target = 1.0 / q

    def dual_val(c_vec):
        ss = (scores - c_vec[None, :]) / eps
        sm = np.max(ss, axis=1, keepdims=True)
        return float(np.mean(c_vec) + eps * np.sum(W * (sm[:, 0] + np.log(np.sum(np.exp(ss - sm), axis=1)))))

    for _ in range(40):
        s = (scores - c[None, :]) / eps
        smax = np.max(s, axis=1, keepdims=True)
        ex = np.exp(s - smax)
        p = ex / np.sum(ex, axis=1, keepdims=True)
        mass = W @ p
        grad = target - mass
        if np.max(np.abs(grad)) < 1e-11:
            return p, c
        Wp = W[:, None] * p
        H = (np.diag(mass) - p.T @ Wp) / eps
        H_red = H[1:, 1:] + 1e-12 * np.eye(q - 1)
        try:
            step = np.linalg.solve(H_red, grad[1:])
        except np.linalg.LinAlgError:
            step = grad[1:] * eps
        # Clip crazy steps
        sn = np.linalg.norm(step)
        if sn > 5.0:
            step *= 5.0 / sn
        v0 = dual_val(c)
        alpha = 1.0
        for _ in range(25):
            c_try = c.copy()
            c_try[1:] -= alpha * step
            if dual_val(c_try) <= v0 + 1e-15:
                c = c_try
                break
            alpha *= 0.5
    s = (scores - c[None, :]) / eps
    smax = np.max(s, axis=1, keepdims=True)
    ex = np.exp(s - smax)
    p = ex / np.sum(ex, axis=1, keepdims=True)
    return p, c

def project_balanced(scores, W, q: int, c_init=None, eps_target: float = 2e-4):
    # Scale scores to O(1) first for initialization if c_init is None
    if c_init is None:
        sc_scale = max(float(np.std(scores)), 1e-3)
        c = np.zeros(q)
        for eps in [sc_scale * 0.5, sc_scale * 0.05, max(eps_target * 5.0, 1e-3), eps_target]:
            p, c = solve_dual_eps(scores, W, q, c, eps)
        return p, c
    else:
        p, c = solve_dual_eps(scores, W, q, c_init, eps_target)
        mass = W @ p
        if np.max(np.abs(mass - 1.0 / q)) > 1e-7:
            # Restart with continuation
            return project_balanced(scores, W, q, c_init=None, eps_target=eps_target)
        return p, c

def simplex_vertices(q: int):
    I = np.eye(q) - 1.0 / q
    U, S, _ = np.linalg.svd(I)
    V = U[:, :q - 1] * S[:q - 1]
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    return V

def run_mbo_dimension(q: int, d: int, n: int, rhos, n_rand: int = 24, seed: int = 0):
    t0 = time.time()
    x1, w1, Psi = hermite_1d(n)
    grids = np.meshgrid(*([x1] * d), indexing="ij")
    pts = np.stack([g.ravel() for g in grids], axis=1)
    W = w1
    for _ in range(d - 1):
        W = np.multiply.outer(W, w1)
    W_flat = W.ravel()
    N = len(W_flat)
    shape_q = tuple([n] * d + [q])
    Vq = simplex_vertices(q)
    rng = np.random.default_rng(seed)

    print(f"\n=== MBO GLOBAL SEARCH: q={q}, d={d}, grid={n}^{d}={N} pts ===")
    for rho in rhos:
        M1 = make_U_rho_1d(rho, w1, Psi)

        def run_from(sc0, n_iter=60):
            u, c = project_balanced(sc0, W_flat, q, eps_target=1e-3)
            prev = -1.0
            for it in range(n_iter):
                F = apply_U_rho_nd(u.reshape(shape_q), M1, d).reshape(N, q)
                val = float(np.sum(W_flat[:, None] * u * F))
                u, c = project_balanced(F, W_flat, q, c_init=c, eps_target=5e-4)
                if it > 10 and abs(val - prev) < 1e-10:
                    break
                prev = val
            # Final sharp polish at eps=5e-5
            for _ in range(15):
                F = apply_U_rho_nd(u.reshape(shape_q), M1, d).reshape(N, q)
                u, c = project_balanced(F, W_flat, q, c_init=c, eps_target=5e-5)
            F = apply_U_rho_nd(u.reshape(shape_q), M1, d).reshape(N, q)
            val = float(np.sum(W_flat[:, None] * u * F))
            imb = float(np.max(np.abs(W_flat @ u - 1.0 / q)))
            assert imb < 1e-7, f"Balance failed! imb={imb}"
            return val, imb, u

        # Standard simplex S_q (try 3 random rotations too, since Gauss-Hermite grid breaks SO(d) slightly!)
        s_vals = []
        for rot_i in range(4):
            R_orth = np.eye(d) if rot_i == 0 else np.linalg.qr(rng.standard_normal((d, d)))[0]
            vs, imbs, _ = run_from((pts @ R_orth @ Vq.T) * 2.0, n_iter=60)
            s_vals.append(vs)
        val_s = max(s_vals)
        grid_spread = max(s_vals) - min(s_vals)

        inits = []
        r2 = np.sum(pts**2, axis=1)
        if q >= 3 and d >= 2:
            Vqm1 = simplex_vertices(q - 1)
            inits.append(("ball+S_{q-1}", np.column_stack([pts[:, :q - 2] @ Vqm1.T, 1.5 - r2])))
        if q == 4:
            inits.append(("2D_quads", np.column_stack([pts[:,0]+pts[:,1], pts[:,0]-pts[:,1], -pts[:,0]+pts[:,1], -pts[:,0]-pts[:,1]])))
            inits.append(("quad_saddle", np.column_stack([pts[:,0]**2-pts[:,1]**2, pts[:,1]**2-pts[:,2]**2, pts[:,2]**2-pts[:,0]**2, pts[:,0]*pts[:,1]*pts[:,2]])))
        if q == 5:
            ang = np.arctan2(pts[:, 1], pts[:, 0])
            inits.append(("2D_5gon", np.column_stack([np.cos(ang - 2*math.pi*k/5) for k in range(5)])))
            inits.append(("outer_shell+S4", np.column_stack([pts[:, :3] @ simplex_vertices(4).T, r2 - 3.5])))

        for k in range(n_rand):
            if k < n_rand // 3:
                A1 = rng.standard_normal((d, q))
                A2 = rng.standard_normal((d, d, q)) * 0.5
                sc = pts @ A1 + np.einsum("ni,nj,ijc->nc", pts, pts, A2)
                inits.append((f"poly2_{k}", sc))
            elif k < 2 * n_rand // 3:
                R_orth, _ = np.linalg.qr(rng.standard_normal((d, d)))
                sc = (pts @ R_orth @ Vq.T) + 0.8 * rng.standard_normal((1, q)) * r2[:, None]
                inits.append((f"warped_{k}", sc))
            else:
                sc = rng.standard_normal((N, q))
                inits.append((f"noise_{k}", sc))

        best_val = val_s
        best_name = "S_q"
        beats = []
        for name, sc0 in inits:
            val, imb, u = run_from(sc0, n_iter=60)
            if val > best_val + 1e-6:
                best_val = val
                best_name = name
                beats.append((name, val - val_s))
        print(
            f"  rho={rho:.2f} | S_{q}={val_s:.7f} (rot_spread={grid_spread:.1e}) | best={best_val:.7f} ({best_name}) "
            f"| diff={best_val - val_s:+.3e} | #beats={len(beats)}"
        )
    print(f"  Elapsed: {time.time() - t0:.1f}s")

if __name__ == "__main__":
    run_mbo_dimension(q=3, d=2, n=28, rhos=[0.5, 0.8, 0.90], n_rand=18, seed=1)
    run_mbo_dimension(q=4, d=3, n=16, rhos=[0.3, 0.5, 0.7, 0.85, 0.90], n_rand=21, seed=2)
    run_mbo_dimension(q=5, d=4, n=9, rhos=[0.3, 0.5, 0.7, 0.85], n_rand=18, seed=3)
