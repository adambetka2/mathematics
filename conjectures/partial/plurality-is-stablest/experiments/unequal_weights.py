import math
import numpy as np
from scipy.optimize import minimize

def simplex_vertices(q: int):
    I = np.eye(q) - 1.0 / q
    U, S, _ = np.linalg.svd(I)
    V = U[:, :q - 1] * S[:q - 1]
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    return V

def find_balanced_shifts(logits, target_masses, eps=0.0):
    q = logits.shape[1]
    scale = max(float(np.std(logits)), 1e-4)
    sc = logits / scale

    def obj_grad(c_red, e):
        c = np.concatenate([[0.0], c_red])
        s = (sc - c[None, :]) / e
        smax = np.max(s, axis=1, keepdims=True)
        ex = np.exp(s - smax)
        Z = np.sum(ex, axis=1, keepdims=True)
        p = ex / Z
        val = float(np.dot(target_masses, c) + e * np.mean(smax[:, 0] + np.log(Z[:, 0])))
        grad = (target_masses - np.mean(p, axis=0))[1:]
        return val, grad

    c_red = np.zeros(q - 1)
    for e in [0.2, 0.02, 2e-3]:
        res = minimize(lambda cr: obj_grad(cr, e), c_red, jac=True, method="BFGS", options={"gtol": 1e-7, "maxiter": 60})
        c_red = res.x
    c = np.concatenate([[0.0], c_red]) * scale
    if eps > 0.0:
        return c
    for _ in range(8):
        for j in range(1, q):
            other = np.max(np.delete(logits - c[None, :], j, axis=1), axis=1)
            diff = logits[:, j] - other
            c[j] = float(np.quantile(diff, 1.0 - target_masses[j]))
    return c

def eval_hard_partition_mc(logits_fn, X, Z, rhos, q, target_masses):
    L_X = logits_fn(X)
    c = find_balanced_shifts(L_X, target_masses)
    lab_X = np.argmax(L_X - c[None, :], axis=1)
    counts = np.bincount(lab_X, minlength=q) / len(X)
    imb = float(np.max(np.abs(counts - target_masses)))
    stabs = {}
    for rho in rhos:
        Y = rho * X + math.sqrt(1.0 - rho**2) * Z
        L_Y = logits_fn(Y)
        lab_Y = np.argmax(L_Y - c[None, :], axis=1)
        stabs[rho] = float(np.mean(lab_X == lab_Y))
    return stabs, imb, c

def run_front_b_continuum():
    print("=== TEST 6A: ZERO-GRID-BIAS CONTINUUM FRONT B SEARCH (q = 4, 5, 6) ===")
    rhos = [0.30, 0.50, 0.70, 0.85, 0.95]
    n_mc = 200000

    for q in [4, 5, 6]:
        d = q - 1
        Vq = simplex_vertices(q)
        target = np.full(q, 1.0 / q)
        rng = np.random.default_rng(100 + q)
        X = rng.standard_normal((n_mc // 2, d))
        X = np.vstack([X, -X])
        Z = rng.standard_normal((n_mc // 2, d))
        Z = np.vstack([Z, -Z])

        lab_S_X = np.argmax(X @ Vq.T, axis=1)
        stab_S = {}
        for rho in rhos:
            Y = rho * X + math.sqrt(1.0 - rho**2) * Z
            stab_S[rho] = float(np.mean(lab_S_X == np.argmax(Y @ Vq.T, axis=1)))
        print(f"\n  q={q} (d={d}) Reference S_{q}: " + "  ".join(f"r={r}:{stab_S[r]:.5f}" for r in rhos))

        for lam in [0.5, 0.8, 1.25, 1.8]:
            W_def = Vq.copy()
            W_def[:, 0] *= lam
            W_def /= np.linalg.norm(W_def, axis=1, keepdims=True)
            st, imb, _ = eval_hard_partition_mc(lambda P, W=W_def: P @ W.T, X, Z, rhos, q, target)
            diffs = [st[r] - stab_S[r] for r in rhos]
            print(f"    Squashed S_{q} (lam={lam:4.2f}, imb={imb:.1e}): " + "  ".join(f"{st[r]-stab_S[r]:+.5f}" for r in rhos))

        for desc, alpha, beta in [
            ("cubic_warp +0.3", 0.3, 0.0),
            ("cubic_warp -0.15", -0.15, 0.0),
            ("radial_asym +0.4", 0.0, 0.4),
            ("radial_asym -0.4", 0.0, -0.4),
        ]:
            w_asym = np.linspace(-1.0, 1.0, q)
            def fn_warp(P, a=alpha, b=beta, wa=w_asym):
                lin = P @ Vq.T
                r2 = np.sum(P**2, axis=1, keepdims=True)
                return lin + a * (lin**3) + b * r2 * wa[None, :]
            st, imb, _ = eval_hard_partition_mc(fn_warp, X, Z, rhos, q, target)
            print(f"    {desc:22s} (imb={imb:.1e}): " + "  ".join(f"{st[r]-stab_S[r]:+.5f}" for r in rhos))

        def features(P):
            r2 = np.sum(P**2, axis=1, keepdims=True)
            quads = [P[:, i:i+1] * P[:, j:j+1] for i in range(d) for j in range(i, d)]
            return np.hstack([P, P * r2, r2] + quads)

        n_tr = 30000
        X_tr = rng.standard_normal((n_tr // 2, d))
        X_tr = np.vstack([X_tr, -X_tr])
        Z_tr = rng.standard_normal((n_tr // 2, d))
        Z_tr = np.vstack([Z_tr, -Z_tr])
        F_X_tr = features(X_tr)
        n_feat = F_X_tr.shape[1]

        for rho_opt in [0.50, 0.85]:
            Y_tr = rho_opt * X_tr + math.sqrt(1.0 - rho_opt**2) * Z_tr
            F_Y_tr = features(Y_tr)
            best_diff_test = -1e9
            best_tag = ""
            for trial in range(6):
                W_mat = np.zeros((n_feat, q))
                if trial < 3:
                    W_mat[:d, :] = Vq.T * 3.0 + rng.standard_normal((d, q)) * 0.8
                    W_mat[d:, :] = rng.standard_normal((n_feat - d, q)) * 0.6
                else:
                    W_mat = rng.standard_normal((n_feat, q)) * 1.5
                lr = 0.4
                m_v = np.zeros_like(W_mat)
                c_bias = np.zeros(q)
                for step in range(90):
                    tau = 0.4 if step < 30 else (0.15 if step < 60 else 0.06)
                    LX = (F_X_tr @ W_mat + c_bias[None, :]) / tau
                    LY = (F_Y_tr @ W_mat + c_bias[None, :]) / tau
                    LX -= np.max(LX, axis=1, keepdims=True)
                    LY -= np.max(LY, axis=1, keepdims=True)
                    PX = np.exp(LX); PX /= np.sum(PX, axis=1, keepdims=True)
                    PY = np.exp(LY); PY /= np.sum(PY, axis=1, keepdims=True)
                    mean_p = 0.5 * (np.mean(PX, axis=0) + np.mean(PY, axis=0))
                    dot = np.sum(PX * PY, axis=1, keepdims=True)
                    bal_pen = 30.0 * (mean_p - 1.0 / q)
                    GX = PX * ((PY - dot) - (bal_pen[None, :] - np.sum(PX * bal_pen[None, :], axis=1, keepdims=True))) / (n_tr * tau)
                    GY = PY * ((PX - dot) - (bal_pen[None, :] - np.sum(PY * bal_pen[None, :], axis=1, keepdims=True))) / (n_tr * tau)
                    gW = F_X_tr.T @ GX + F_Y_tr.T @ GY
                    gc = np.sum(GX + GY, axis=0)
                    m_v = 0.8 * m_v + lr * gW
                    W_mat += m_v
                    c_bias += lr * 2.0 * gc
                    c_bias -= c_bias[0]
                    wn = float(np.linalg.norm(W_mat))
                    if wn > 12.0:
                        W_mat *= 12.0 / wn

                st, imb, _ = eval_hard_partition_mc(lambda P, W=W_mat: features(P) @ W, X, Z, [rho_opt], q, target)
                diff = st[rho_opt] - stab_S[rho_opt]
                if diff > best_diff_test:
                    best_diff_test = diff
                    best_tag = f"trial_{trial} (imb={imb:.1e})"
            print(f"    Nonlinear grad-ascent (rho={rho_opt:.2f}, 6 starts): max(opt - S_{q}) = {best_diff_test:+.5f} [{best_tag}]")

if __name__ == "__main__":
    run_front_b_continuum()
