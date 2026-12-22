import itertools
import math
import numpy as np
from scipy.optimize import minimize

def sample_K(R, P, n_rays=6000, seed=0):
    rng = np.random.default_rng(seed)
    U = rng.normal(size=(n_rays, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    extra = []
    for p in P:
        extra.append(p / np.linalg.norm(p))
        extra.append(-p / np.linalg.norm(p))
    for i in range(len(P)):
        for j in range(i+1, len(P)):
            v = P[i] + P[j]
            if np.linalg.norm(v) > 1e-9:
                extra.append(v / np.linalg.norm(v))
                extra.append(-v / np.linalg.norm(v))
    if len(P) == 3:
        _, _, Vt = np.linalg.svd(P)
        b1, b2 = Vt[2], Vt[3]
        for th in np.linspace(0, 2*math.pi, 180, endpoint=False):
            extra.append(math.cos(th)*b1 + math.sin(th)*b2)
    elif len(P) == 4:
        _, _, Vt = np.linalg.svd(P)
        b1 = Vt[3]
        extra.append(b1); extra.append(-b1)
    U = np.vstack([U, np.array(extra)])

    dots = U @ P.T
    t_balls = dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - R*R))
    t_max = np.minimum(R, np.min(t_balls, axis=1))
    pts = U * t_max[:, None]
    return pts

def optimize_5_partition_voronoi(pts, P, n_trials=20, seed=0):
    rng = np.random.default_rng(seed)
    sub = pts[-2500:] if len(pts) > 2500 else pts
    idx_eval = np.linspace(0, len(pts)-1, min(1500, len(pts)), dtype=int)
    S = pts[idx_eval]
    S = np.vstack([S, pts[-200:]])
    D = np.linalg.norm(S[:, None, :] - S[None, :, :], axis=-1)

    def eval_centers(C, W=None):
        scores = 2.0 * (S @ C.T) - np.sum(C*C, axis=1)[None, :]
        if W is not None:
            scores = scores + W[None, :]
        assign = np.argmax(scores, axis=1)
        max_d = 0.0
        for c in range(5):
            idx = np.where(assign == c)[0]
            if len(idx) < 2: continue
            d = float(np.max(D[np.ix_(idx, idx)]))
            if d > max_d:
                max_d = d
        return max_d

    def verify_full(C, W=None):
        scores = 2.0 * (pts @ C.T) - np.sum(C*C, axis=1)[None, :]
        if W is not None:
            scores = scores + W[None, :]
        assign = np.argmax(scores, axis=1)
        max_d = 0.0
        for c in range(5):
            pc = pts[assign == c]
            if len(pc) < 2: continue
            if len(pc) <= 1800:
                d = float(np.max(np.linalg.norm(pc[:, None, :] - pc[None, :, :], axis=-1)))
            else:
                mu = pc.mean(axis=0)
                idx = np.argsort(-np.linalg.norm(pc - mu, axis=1))[:1500]
                sp = pc[idx]
                d = float(np.max(np.linalg.norm(sp[:, None, :] - sp[None, :, :], axis=-1)))
            if d > max_d:
                max_d = d
        return max_d

    best_d = 10.0
    best_CW = None

    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    simp5 = e @ u[:, :4]
    simp5 /= np.linalg.norm(simp5, axis=1, keepdims=True)

    inits = []
    if len(P) == 5:
        inits.append((P.copy(), np.zeros(5)))
    elif len(P) == 4:
        _, _, Vt = np.linalg.svd(P)
        b = Vt[3] * np.linalg.norm(P[0])
        inits.append((np.vstack([P, b[None, :]]), np.zeros(5)))
        inits.append((np.vstack([P[:3], b[None, :], -b[None, :]]), np.zeros(5)))
    elif len(P) == 3:
        _, _, Vt = np.linalg.svd(P)
        b1, b2 = Vt[2]*0.5, Vt[3]*0.5
        inits.append((np.vstack([P, b1[None, :], -b1[None, :]]), np.zeros(5)))
        tri_orth = np.array([math.cos(2*math.pi*k/3)*b1 + math.sin(2*math.pi*k/3)*b2 for k in range(3)])
        inits.append((np.vstack([P[:2], tri_orth]), np.zeros(5)))
        inits.append((np.vstack([P, b1[None, :], b2[None, :]]), np.zeros(5)))
    for _ in range(n_trials):
        Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        inits.append((simp5 @ Q * 0.5, np.zeros(5)))
        inits.append((rng.normal(scale=0.4, size=(5, 4)), np.zeros(5)))

    scored = [(eval_centers(C, W), C, W) for C, W in inits]
    scored.sort(key=lambda x: x[0])

    for d_init, C0, W0 in scored[:6]:
        C, W = C0.copy(), W0.copy()
        cur_d = d_init
        step = 0.15
        for it in range(800):
            if it == 250: step = 0.05
            if it == 550: step = 0.015
            nC = C.copy(); nW = W.copy()
            if rng.random() < 0.8:
                j = rng.integers(0, 5)
                nC[j] += rng.normal(scale=step, size=4)
            else:
                j = rng.integers(0, 5)
                nW[j] += rng.normal(scale=step * 0.5)
            nd = eval_centers(nC, nW)
            if nd < cur_d:
                C, W, cur_d = nC, nW, nd
        full_d = verify_full(C, W)
        if full_d < best_d:
            best_d = full_d
            best_CW = (C, W)

    col = np.argmax(2.0 * (S @ best_CW[0].T) - np.sum(best_CW[0]**2, axis=1)[None, :] + best_CW[1][None, :], axis=1)
    for _ in range(2000):
        wd = -1.0; wp = None; wc = -1
        for c in range(5):
            idx = np.where(col == c)[0]
            if len(idx) < 2: continue
            subD = D[np.ix_(idx, idx)]
            pos = np.argmax(subD)
            i, j = divmod(pos, len(idx))
            if subD[i, j] > wd:
                wd = subD[i, j]; wp = (idx[i], idx[j]); wc = c
        u, v = wp
        bm = None; bnd_v = 10.0
        for pt in (u, v):
            for nc in range(5):
                if nc == wc: continue
                idx = np.where(col == nc)[0]
                nd = float(np.max(D[pt, idx])) if len(idx) > 0 else 0.0
                if nd < bnd_v:
                    bnd_v = nd; bm = (pt, nc)
        if bnd_v < wd - 1e-9:
            col[bm[0]] = bm[1]
        else:
            break
    diam_K = float(np.max(D))
    return diam_K, best_d, wd

def make_contact_configs():
    configs = []
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    s5 = e @ u[:, :4]
    s5 /= np.linalg.norm(s5, axis=1, keepdims=True)
    for R in [0.55, 0.57, 0.59, 0.61, math.sqrt(2/5)]:
        configs.append((f"k=5 Reg-4Simp (R={R:.4f})", R, s5 * R))

    tet = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float)
    tet /= np.linalg.norm(tet, axis=1, keepdims=True)
    for R in [0.55, 0.57, 0.59, math.sqrt(3/8)]:
        configs.append((f"k=4 Reg-Tet   (R={R:.4f})", R, tet * R))

    tri = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])
    for R in [0.55, 0.56, 0.57, 1/math.sqrt(3)]:
        configs.append((f"k=3 Equil-Tri (R={R:.4f})", R, tri * R))

    for R in [0.55, 0.565]:
        sa = 1.0 / (2.0 * R)
        ca = math.sqrt(1.0 - sa*sa)
        P_iso = np.array([[ca, sa, 0, 0], [ca, -sa, 0, 0], [-1.0, 0.0, 0, 0]]) * R
        d13 = np.linalg.norm(P_iso[0] - P_iso[2])
        assert d13 <= 1.0 + 1e-9, f"d13={d13}"
        configs.append((f"k=3 MaxIsosc  (R={R:.4f})", R, P_iso))

    R = 0.55
    a = math.sqrt(R*R - 0.25)
    disp = np.array([[0.5,0,a,0],[-0.5,0,a,0],[0,0.5,-a,0],[0,-0.5,-a,0]])
    configs.append((f"k=4 Disphenoid(R={R:.4f})", R, disp))

    return configs

def main():
    print("=== TESTING 5-PIECE UNIVERSAL COVER OF K(p_1..p_k) IN R^4 ===")
    print(f"{'Configuration':28s} | {'diam(K)':>8s} | {'5-PowerDiag':>11s} | {'5-Minimax':>9s} | {'< 1.0?':>7s}")
    print("-" * 76)
    for name, R, P in make_contact_configs():
        pts = sample_K(R, P, n_rays=5000, seed=42)
        dK, dPow, dMM = optimize_5_partition_voronoi(pts, P, n_trials=20, seed=42)
        ok = "YES!!" if dPow < 0.998 else ("MAYBE" if dMM < 0.998 else "NO (>1)")
        print(f"{name:28s} | {dK:8.5f} | {dPow:11.5f} | {dMM:9.5f} | {ok:>7s}")

if __name__ == "__main__":
    main()
