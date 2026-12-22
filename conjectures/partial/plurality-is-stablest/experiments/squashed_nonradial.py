import math
import numpy as np
from scipy.sparse import diags, kron, eye
from scipy.sparse.linalg import eigsh

def verify_squashed_high_precision():
    print("=== TEST 7A: HIGH-PRECISION (2M INDEPENDENT SAMPLES) AUDIT OF SQUASHED S_4 AND S_5 ===")
    from unequal_weights import simplex_vertices, find_balanced_shifts
    rhos = [0.30, 0.50, 0.70, 0.85, 0.95]
    n_cal = 300000
    n_eval = 2000000

    for q, lams in [(4, [0.5, 0.8, 1.25, 1.8]), (5, [0.5, 0.8, 1.25, 1.8])]:
        d = q - 1
        Vq = simplex_vertices(q)
        target = np.full(q, 1.0 / q)
        rng_cal = np.random.default_rng(700 + q)
        X_cal = rng_cal.standard_normal((n_cal // 2, d))
        X_cal = np.vstack([X_cal, -X_cal])

        rng_ev = np.random.default_rng(900 + q)
        X_ev = rng_ev.standard_normal((n_eval // 2, d))
        X_ev = np.vstack([X_ev, -X_ev])
        Z_ev = rng_ev.standard_normal((n_eval // 2, d))
        Z_ev = np.vstack([Z_ev, -Z_ev])

        lab_S_X = np.argmax(X_ev @ Vq.T, axis=1)
        stab_S = {}
        lab_S_Y = {}
        for rho in rhos:
            Y_ev = rho * X_ev + math.sqrt(1.0 - rho**2) * Z_ev
            lab_S_Y[rho] = np.argmax(Y_ev @ Vq.T, axis=1)
            stab_S[rho] = float(np.mean(lab_S_X == lab_S_Y[rho]))
        print(f"\n  q={q} (2M fresh samples) S_{q}: " + "  ".join(f"r={r}:{stab_S[r]:.6f}" for r in rhos))

        for lam in lams:
            W = Vq.copy()
            W[:, 0] *= lam
            W /= np.linalg.norm(W, axis=1, keepdims=True)
            c = find_balanced_shifts(X_cal @ W.T, target)
            lab_X = np.argmax(X_ev @ W.T - c[None, :], axis=1)
            counts = np.bincount(lab_X, minlength=q) / len(X_ev)
            imb = float(np.max(np.abs(counts - target)))
            diffs = []
            ses = []
            for rho in rhos:
                Y_ev = rho * X_ev + math.sqrt(1.0 - rho**2) * Z_ev
                lab_Y = np.argmax(Y_ev @ W.T - c[None, :], axis=1)
                d_arr = (lab_X == lab_Y).astype(float) - (lab_S_X == lab_S_Y[rho]).astype(float)
                diffs.append(float(np.mean(d_arr)))
                ses.append(float(np.std(d_arr) / math.sqrt(len(d_arr))))
            print(
                f"    lam={lam:4.2f} (imb={imb:.1e}): "
                + "  ".join(f"{df:+.6f}({se:.1e})" for df, se in zip(diffs, ses))
            )

def test_3d_nonradial_lt():
    print("\n=== TEST 7B: 3D NON-RADIAL LIEB-THIRRING COUNTEREXAMPLE HUNT (ProofAtlas #263) ===")
    L13_CL = 1.0 / (15.0 * math.pi**2)
    N = 28
    L = 5.0
    h = 2.0 * L / (N + 1)
    x1 = np.linspace(-L + h, L - h, N)
    X, Y, Z = np.meshgrid(x1, x1, x1, indexing="ij")
    dV = h ** 3

    D1 = diags([-1.0, 2.0, -1.0], [-1, 0, 1], shape=(N, N), format="csr") / (h * h)
    I1 = eye(N, format="csr")
    Lap3 = kron(kron(D1, I1), I1) + kron(kron(I1, D1), I1) + kron(kron(I1, I1), D1)

    def eval_3d_pot(name, V_arr, k_eig=25):
        V = np.maximum(V_arr, 0.0)
        denom = L13_CL * float(np.sum(V ** 2.5) * dV)
        if denom < 1e-12:
            return
        H = Lap3 - diags(V.ravel(), 0, format="csr")
        ev = eigsh(H, k=k_eig, which="SA", return_eigenvectors=False, tol=1e-6)
        ev = np.sort(ev)
        neg = ev[ev < 0.0]
        tr = float(np.sum(-neg))
        ratio = tr / denom
        flag = "ALL" if ev[-1] > 0.0 else f"TRUNC(max={ev[-1]:.2f})"
        print(f"  {name:34s} | N_neg={len(neg):2d} [{flag:14s}] | Tr={tr:8.4f} | R = {ratio:.6f}")

    R2 = X**2 + Y**2 + Z**2
    eval_3d_pot("Calib: radial 20 e^{-r^2}", 20.0 * np.exp(-R2), k_eig=12)
    eval_3d_pot("Calib: radial 25/(1+r^2)^2", 25.0 / (1.0 + R2)**2, k_eig=12)
    for a, b, c, amp in [
        (1.0, 1.0, 1.6, 20.0),
        (1.0, 1.0, 0.6, 20.0),
        (0.7, 1.0, 1.4, 22.0),
        (1.0, 1.0, 1.6, 35.0),
        (1.0, 1.0, 0.6, 35.0),
    ]:
        V = amp * np.exp(-(X**2 / a**2 + Y**2 / b**2 + Z**2 / c**2))
        eval_3d_pot(f"Ellipsoid ({a},{b},{c}) A={amp:.0f}", V, k_eig=28)
    for sep, amp in [(1.2, 14.0), (1.8, 16.0), (2.4, 18.0)]:
        V = amp * (np.exp(-((X - sep/2)**2 + Y**2 + Z**2)) + np.exp(-((X + sep/2)**2 + Y**2 + Z**2)))
        eval_3d_pot(f"Dumbbell sep={sep} A={amp:.0f}", V, k_eig=24)
    rho_cyl = np.sqrt(X**2 + Y**2)
    for R_ring, w, amp in [(1.5, 0.7, 18.0), (2.0, 0.6, 22.0)]:
        V = amp * np.exp(-((rho_cyl - R_ring)**2 + Z**2) / (w * w))
        eval_3d_pot(f"Torus R={R_ring} w={w} A={amp:.0f}", V, k_eig=30)
    verts4 = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], dtype=float) / math.sqrt(3.0)
    for rad, amp in [(1.1, 14.0), (1.5, 16.0)]:
        V = np.zeros_like(X)
        for v in verts4 * rad:
            V += amp * np.exp(-((X - v[0])**2 + (Y - v[1])**2 + (Z - v[2])**2) / 0.7)
        eval_3d_pot(f"Tetra 4-well r={rad} A={amp:.0f}", V, k_eig=30)
    verts6 = np.vstack([np.eye(3), -np.eye(3)])
    V6 = np.zeros_like(X)
    for v in verts6 * 1.4:
        V6 += 14.0 * np.exp(-((X - v[0])**2 + (Y - v[1])**2 + (Z - v[2])**2) / 0.65)
    eval_3d_pot("Octa 6-well r=1.4 A=14", V6, k_eig=32)
    Vt = 10.0 * (np.exp(-(X**2 + Y**2)) + np.exp(-(Y**2 + Z**2)) + np.exp(-(Z**2 + X**2))) * np.exp(-0.25 * R2)
    eval_3d_pot("Crossed 3-tubes A=10", Vt, k_eig=30)

if __name__ == "__main__":
    verify_squashed_high_precision()
    test_3d_nonradial_lt()
