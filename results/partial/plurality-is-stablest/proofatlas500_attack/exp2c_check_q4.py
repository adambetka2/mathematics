"""
Inspect poly2_6 from exp2b_mbo_frontB.py AND run clean exact-balance MBO for q=4, 5!
Compare against EXACT Monte Carlo continuum Stab_rho(S_4) at rho = 0.30, 0.50, 0.70, 0.85, 0.92!
"""
import math
import numpy as np
from exp2b_mbo_frontB import hermite_1d, make_U_rho_1d, apply_U_rho_nd, simplex_vertices

from scipy.optimize import minimize

def project_balanced_sinkhorn(scores, W, q: int, eps: float = 2e-4, max_iter: int = 400):
    target = 1.0 / q
    scale = max(float(np.std(scores)), 1e-3)
    sc = scores / scale
    def obj_grad(c_red, e):
        c = np.concatenate([[0.0], c_red])
        s = (sc - c[None, :]) / e
        smax = np.max(s, axis=1, keepdims=True)
        ex = np.exp(s - smax)
        Z = np.sum(ex, axis=1, keepdims=True)
        p = ex / Z
        val = float(np.mean(c) + e * np.sum(W * (smax[:, 0] + np.log(Z[:, 0]))))
        grad = (target - (W @ p))[1:]
        return val, grad
    c_red = np.zeros(q - 1)
    for e in [0.2, 0.02, 2e-3, eps]:
        res = minimize(lambda cr: obj_grad(cr, e), c_red, jac=True, method="BFGS", options={"gtol": 1e-13, "maxiter": 200})
        c_red = res.x
    # 5 exact Newton polish steps at e = eps
    c = np.concatenate([[0.0], c_red])
    for _ in range(8):
        s = (sc - c[None, :]) / eps
        smax = np.max(s, axis=1, keepdims=True)
        ex = np.exp(s - smax)
        p = ex / np.sum(ex, axis=1, keepdims=True)
        mass = W @ p
        grad = target - mass
        if np.max(np.abs(grad)) < 1e-12:
            break
        Wp = W[:, None] * p
        H = (np.diag(mass) - p.T @ Wp) / eps
        step = np.linalg.solve(H[1:, 1:] + 1e-13 * np.eye(q - 1), grad[1:])
        c[1:] -= step
    s = (sc - c[None, :]) / eps
    smax = np.max(s, axis=1, keepdims=True)
    ex = np.exp(s - smax)
    p = ex / np.sum(ex, axis=1, keepdims=True)
    return p, c * scale

def inspect_q4():
    q, d, n = 4, 3, 16
    x1, w1, Psi = hermite_1d(n)
    grids = np.meshgrid(*([x1] * d), indexing="ij")
    pts = np.stack([g.ravel() for g in grids], axis=1)
    W = np.multiply.outer(np.multiply.outer(w1, w1), w1).ravel()
    N = len(W)
    shape_q = (n, n, n, q)
    Vq = simplex_vertices(q)

    # First check EXACT continuum S_4 at rho = 0.30, 0.50, 0.70, 0.85 via 1M antithetic MC!
    rng_mc = np.random.default_rng(999)
    X_mc = rng_mc.standard_normal((500000, 3))
    X_mc = np.vstack([X_mc, -X_mc])
    Z_mc = rng_mc.standard_normal((500000, 3))
    Z_mc = np.vstack([Z_mc, -Z_mc])
    cX = np.argmax(X_mc @ Vq.T, axis=1)

    for rho in [0.30, 0.50, 0.70, 0.85]:
        Y_mc = rho * X_mc + math.sqrt(1.0 - rho**2) * Z_mc
        stab_mc = float(np.mean(cX == np.argmax(Y_mc @ Vq.T, axis=1)))
        M1 = make_U_rho_1d(rho, w1, Psi)

        def run_from(sc0, n_iter=60):
            u, _ = project_balanced_sinkhorn(sc0, W, q, eps=1e-3)
            prev = -1.0
            for it in range(n_iter):
                F = apply_U_rho_nd(u.reshape(shape_q), M1, d).reshape(N, q)
                val = float(np.sum(W[:, None] * u * F))
                u, _ = project_balanced_sinkhorn(F, W, q, eps=5e-4)
                if it > 10 and abs(val - prev) < 1e-10:
                    break
                prev = val
            for _ in range(10):
                F = apply_U_rho_nd(u.reshape(shape_q), M1, d).reshape(N, q)
                u, _ = project_balanced_sinkhorn(F, W, q, eps=1e-4)
            F = apply_U_rho_nd(u.reshape(shape_q), M1, d).reshape(N, q)
            val = float(np.sum(W[:, None] * u * F))
            imb = float(np.max(np.abs(W @ u - 1.0 / q)))
            return val, imb, u

        # Standard cube-aligned simplex (vertices (+-1, +-1, +-1))!
        V4_cube = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], dtype=float) / math.sqrt(3.0)
        val_cube, _, u_cube = run_from((pts @ V4_cube.T) * 2.0)
        val_svd, _, u_svd = run_from((pts @ Vq.T) * 2.0)

        rng = np.random.default_rng(2)
        best_val = max(val_cube, val_svd)
        best_name = "S4_cube" if val_cube >= val_svd else "S4_svd"
        best_u = u_cube if val_cube >= val_svd else u_svd

        for k in range(20):
            A1 = rng.standard_normal((d, q))
            A2 = rng.standard_normal((d, d, q)) * 0.5
            sc = pts @ A1 + np.einsum("ni,nj,ijc->nc", pts, pts, A2) if k < 12 else rng.standard_normal((N, q))
            val, imb, u = run_from(sc, n_iter=60)
            assert imb < 1e-6, f"imb={imb}"
            if val > best_val + 1e-6:
                best_val = val
                best_name = f"rand_{k}"
                best_u = u.copy()

        # Check geometry of best_u: compute centroids of each cell!
        centroids = (W[:, None] * best_u).T @ pts * q  # (4, 3)
        norms = np.linalg.norm(centroids, axis=1)
        gram = centroids @ centroids.T / np.outer(norms, norms)
        off_diag = gram[np.triu_indices(4, 1)]
        print(
            f"  rho={rho:.2f} | MC_S4={stab_mc:.6f} | grid_cube={val_cube:.6f} | grid_svd={val_svd:.6f} "
            f"| best={best_val:.6f} ({best_name}) | centroid_norms={np.round(norms,3)} "
            f"| cos_angles={np.round(off_diag, 3)}"
        )

if __name__ == "__main__":
    inspect_q4()
