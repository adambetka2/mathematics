import itertools
import math
import numpy as np

def regular_4_simplex_unit():
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    pts = e @ u[:, :4]
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    return pts

def verify_shaved_5_partition_s3():
    print("=== EXACT TEST OF Z5-SHAVED 5-PARTITION OF S^3(1) ===")
    V = regular_4_simplex_unit()
    midpoints = []
    winners = []
    triples = []
    for i in range(5):
        T = frozenset([(i-1)%5, i, (i+1)%5])
        comp = [j for j in range(5) if j not in T]
        m = -V[comp[0]] - V[comp[1]]
        m /= np.linalg.norm(m)
        midpoints.append(m)
        winners.append(i)
        triples.append(T)
    for i in range(5):
        T = frozenset([i, (i+1)%5, (i+3)%5])
        comp = [j for j in range(5) if j not in T]
        m = -V[comp[0]] - V[comp[1]]
        m /= np.linalg.norm(m)
        midpoints.append(m)
        winners.append(i)
        triples.append(T)
    M = np.array(midpoints)
    winners = np.array(winners)
    GM = M @ M.T
    print("Pairwise dot products among 10 edge-midpoints:", np.unique(np.round(GM, 6)))
    c0_wins = [k for k in range(10) if winners[k] == 0]
    print(f"Cone 0 wins midpoints {c0_wins}, dot between them = {M[c0_wins[0]] @ M[c0_wins[1]]:.6f}")

    rng = np.random.default_rng(2026)
    X1 = rng.normal(size=(80000, 4))
    X1 /= np.linalg.norm(X1, axis=1, keepdims=True)
    X2_list = []
    for k in range(10):
        for scale in [0.05, 0.15, 0.30, 0.50]:
            noise = rng.normal(scale=scale, size=(1500, 4))
            P = M[k] + noise
            P /= np.linalg.norm(P, axis=1, keepdims=True)
            X2_list.append(P)
    X3_list = []
    W = -V
    for a, b in itertools.combinations(range(5), 2):
        t = rng.uniform(0, 1, size=1000)[:, None]
        P = t * W[a] + (1 - t) * W[b] + rng.normal(scale=0.05, size=(1000, 4))
        P /= np.linalg.norm(P, axis=1, keepdims=True)
        X3_list.append(P)
    X = np.vstack([X1] + X2_list + X3_list)
    print(f"Total S^3 test points: {len(X)}")

    DV = X @ V.T
    DM = X @ M.T
    vor = np.argmax(DV, axis=1)
    best_m_idx = np.argmax(DM, axis=1)
    best_m_val = DM[np.arange(len(X)), best_m_idx]

    def piece0_diam(assign):
        pts = X[assign == 0]
        dirs = rng.normal(size=(400, 4))
        dirs = np.vstack([dirs, V, -V, M, -M])
        proj = pts @ dirs.T
        ext_idx = np.unique(np.concatenate([
            np.argmax(proj, axis=0),
            np.argmin(proj, axis=0),
            np.argsort(pts @ V[0])[:1500]
        ]))
        sub = pts[ext_idx]
        min_dot = float(np.min(sub @ sub.T))
        i, j = np.unravel_index(np.argmin(sub @ sub.T), (len(sub), len(sub)))
        return math.sqrt(max(0.0, 2.0 - 2.0 * min_dot)), min_dot, sub[i], sub[j]

    d0, md0, _, _ = piece0_diam(vor)
    print(f"Baseline Voronoi (tau=1.00): diam = {d0:.6f} (dot={md0:.6f}, safe R={1/d0:.6f})")

    best_d = d0
    best_tau = 1.0
    for tau in [0.995, 0.99, 0.98, 0.96, 0.94, 0.92, 0.90, 0.88, 0.85, 0.82, 0.78, 0.75]:
        assign = np.where(best_m_val >= tau, winners[best_m_idx], vor)
        d, md, p1, p2 = piece0_diam(assign)
        if d < best_d:
            best_d = d
            best_tau = tau
        print(f"  tau={tau:.3f}: diam = {d:.6f} (dot={md:.6f}, safe R={1/d:.6f})")

    print("\n--- Combining Z5 edge-midpoint shaving + Z5 dual-vertex shaving ---")
    DW = X @ W.T
    best_w_idx = np.argmax(DW, axis=1)
    best_w_val = DW[np.arange(len(X)), best_w_idx]
    w_winners = np.array([(i + 1) % 5 for i in range(5)])
    for tau_m in [0.92, 0.90, 0.88, 0.85]:
        for tau_w in [0.98, 0.95, 0.92, 0.88, 0.85]:
            assign = vor.copy()
            mask_m = best_m_val >= tau_m
            assign[mask_m] = winners[best_m_idx[mask_m]]
            mask_w = best_w_val >= tau_w
            assign[mask_w] = w_winners[best_w_idx[mask_w]]
            d, md, p1, p2 = piece0_diam(assign)
            if d < best_d:
                best_d = d
                print(f"  NEW BEST! tau_m={tau_m:.2f}, tau_w={tau_w:.2f}: diam = {d:.6f} (dot={md:.6f}, safe R={1/d:.6f})")

    print(f"\nBEST CONTINUOUS 5-PARTITION OF S^3(1) FOUND: diam = {best_d:.6f} (safe R = {1/best_d:.6f})")
    print(f"  Compare standard Voronoi: sqrt(10/3) = {math.sqrt(10/3):.6f} (safe R = {math.sqrt(3/10):.6f})")

if __name__ == "__main__":
    verify_shaved_5_partition_s3()
