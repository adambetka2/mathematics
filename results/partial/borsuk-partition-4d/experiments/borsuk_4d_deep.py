"""
4D Borsuk Partition Conjecture (#461) — Deep Geometric & Adversarial Analysis
1. Test exact 5-partition diameter of S^3(1) using:
   (a) Shaved 5-Voronoi-cones (Z5 asymmetric edge-tie-breaking on the 4-simplex!).
   (b) Continuous optimization of 5-part partition of S^3(1) (via weighted Voronoi / power diagrams /
       spherical harmonic level sets / direct point-cloud coloring).
2. Test 4D Reuleaux 4-simplex, Meissner-type 4D constant-width approximations,
   120-cell subsets, rectified 600-cell subsets, Hopf-torus subsets, and Lenz+simplex hybrids.
3. Run adversarial minimax optimization: optimize N points in R^4 of diameter <= 1
   to MAXIMIZE the minimum 5-partition diameter!
"""
import itertools
import math
import numpy as np
from scipy.optimize import minimize

def regular_4_simplex_unit():
    """5 vertices of regular 4-simplex on S^3(1) (pairwise dot = -1/4)."""
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    pts = e @ u[:, :4]
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    return pts

def test_shaved_5_cones():
    """
    Can we beat sqrt(10/3) = 1.82574 on S^3(1) by asymmetrically shaving the 10 edges
    (and 10 triangles) of the 5 Voronoi cells of a regular 4-simplex?!
    Let V[0..4] be the 5 simplex vertices on S^3(1).
    Standard Voronoi: assign x to argmax_i (x . V[i]).
    Shaved Voronoi: assign x to argmax_i (x . V[i] + eps * f_i(x))!
    Wait: what function f_i(x) gives our Z5-symmetric tie-breaker?
    Recall: in Cone i, opposite edge pairs correspond to triples {i, a, b} vs {i, c, d}.
    Under our Z5 assignment:
      Orbit 1: {k, k+1, k+2} -> k+1  (so Cone i gets {i-1, i, i+1})
      Orbit 2: {k, k+1, k+3} -> k    (so Cone i gets {i, i+1, i+3})
    Notice BOTH triples assigned to Cone i contain (i+1)!!
    Wait: on S^3, a point x near triple {i, j, k} has LARGE x.V[i], x.V[j], x.V[k].
    What if we simply define score_i(x) = x.V[i] + alpha * x.V[(i+1)%5] + beta * x.V[(i-1)%5]?!
    Wait: that's LINEAR in x, which is just rotating the Voronoi centers V[i] -> W[i]!
    Wait: what if we use a NONLINEAR score, like:
      score_i(x) = x.V[i] + c1 * min(x.V[i-1], x.V[i+1]) + c2 * min(x.V[i+1], x.V[i+3])
    OR even simpler: assign x to Cone i maximizing:
      x.V[i] + w1 * (x.V[(i+1)%5])_+^2 ... or explicit quadratic/max-margin bonus!
    Let's test BOTH nonlinear score functions AND direct exact diameter on a dense S^3 grid!
    """
    print("=== 1. TESTING SHAVED / NONLINEAR 5-PARTITIONS OF S^3(1) ===")
    V = regular_4_simplex_unit()
    rng = np.random.default_rng(123)
    # Generate 40,000 points on S^3(1), heavily concentrated near the Voronoi boundaries!
    X_unif = rng.normal(size=(25000, 4))
    X_unif /= np.linalg.norm(X_unif, axis=1, keepdims=True)
    # Add boundary samples: combinations of 2 or 3 of (-V[j])
    W = -V
    X_bnd = []
    for i in range(5):
        others = [j for j in range(5) if j != i]
        for comb in itertools.combinations(others, 2):
            for t in np.linspace(0.05, 0.95, 19):
                p = t * W[comb[0]] + (1 - t) * W[comb[1]]
                X_bnd.append(p / np.linalg.norm(p))
        for comb in itertools.combinations(others, 3):
            for _ in range(150):
                a = rng.exponential(size=3)
                p = a[0]*W[comb[0]] + a[1]*W[comb[1]] + a[2]*W[comb[2]]
                X_bnd.append(p / np.linalg.norm(p))
    X = np.vstack([X_unif, np.array(X_bnd)])
    D = X @ V.T  # shape (N, 5)

    def eval_partition(assign):
        max_d = 0.0
        for c in range(5):
            pts = X[assign == c]
            if len(pts) < 2: continue
            # Fast approximate + exact extremal diameter:
            # Find 300 most extreme points along random + simplex directions
            # Plus direct exact on boundary-heavy subsample
            # Even better: compute exact diameter on 2000 farthest-from-mean / boundary points
            mu = np.mean(pts, axis=0)
            mu /= (np.linalg.norm(mu) + 1e-12)
            # Points with smallest dot to mu are farthest from center -> include bottom 1500
            dots_mu = pts @ mu
            idx = np.argsort(dots_mu)[:1500]
            sub = pts[idx]
            md = float(np.min(sub @ sub.T))
            d = math.sqrt(max(0.0, 2.0 - 2.0 * md))
            if d > max_d:
                max_d = d
        return max_d

    # Baseline: standard Voronoi
    base_d = eval_partition(np.argmax(D, axis=1))
    print(f"Standard Voronoi 5-cones: diam = {base_d:.6f} (safe R = {1/base_d:.6f})")

    # Test Z5-symmetric nonlinear shaving:
    # For each i, bonus for triples {i-1, i, i+1} and {i, i+1, i+3}
    # And penalty for triples not assigned to i!
    best_d = base_d
    best_params = None
    for a1 in [0.0, 0.05, 0.1, 0.15, 0.2, 0.3, 0.5]:
        for a2 in [0.0, 0.05, 0.1, 0.15, 0.2, 0.3, 0.5]:
            for p in [1, 2]:
                scores = np.zeros_like(D)
                for i in range(5):
                    im1 = (i - 1) % 5
                    ip1 = (i + 1) % 5
                    ip3 = (i + 3) % 5
                    # Bonus when x is near triple {im1, i, ip1} or {i, ip1, ip3}
                    t1 = np.minimum(D[:, im1], D[:, ip1])
                    t2 = np.minimum(D[:, ip1], D[:, ip3])
                    if p == 1:
                        scores[:, i] = D[:, i] + a1 * np.maximum(0.0, t1) + a2 * np.maximum(0.0, t2)
                    else:
                        scores[:, i] = D[:, i] + a1 * np.maximum(0.0, t1)**2 + a2 * np.maximum(0.0, t2)**2
                d = eval_partition(np.argmax(scores, axis=1))
                if d < best_d:
                    best_d = d
                    best_params = (a1, a2, p)
    print(f"Best Z5-shaved 5-partition: diam = {best_d:.6f} (safe R = {1/best_d:.6f}), params={best_params}")

    # Wait: ALSO try greedy/iterative local reassignment (Lloyd/minimax) on a 2000-point Fibonacci/uniform
    # covering of S^3(1) to find the TRUE LOWER BOUND on 5-partition diameter of S^3(1)!
    # Wait: any 5-partition of S^3(1) restricts to a 5-partition of ANY finite subset of S^3(1)!
    # Conversely, optimizing a 5-partition of a dense 2000-point net on S^3(1) tells us roughly
    # what the best possible 5-partition of S^3(1) achieves!
    # Let's run greedy minimax diameter reduction on 1000 nearly-uniform points on S^3(1)!
    N = 1000
    # Include 600-cell (120) + 880 uniform random points
    Y = rng.normal(size=(N, 4))
    Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    # Make symmetric (antipodal pairs included so it's honest S^3!)
    Y[:N//2] = Y[:N//2]
    Y[N//2:] = -Y[:N//2]
    GY = Y @ Y.T  # dot products

    # Start from standard Voronoi
    col = np.argmax(Y @ V.T, axis=1)
    # Iterative improvement: repeatedly find the worst-diameter pair (u, v) in same color c,
    # and move u or v to whichever color minimizes its max distance to that color!
    for it in range(5000):
        # Find worst pair across all colors
        worst_dot = 1.0
        worst_pair = None
        worst_c = -1
        for c in range(5):
            idx = np.where(col == c)[0]
            if len(idx) < 2: continue
            subG = GY[np.ix_(idx, idx)]
            pos = np.argmin(subG)
            i, j = divmod(pos, len(idx))
            val = subG[i, j]
            if val < worst_dot:
                worst_dot = val
                worst_pair = (idx[i], idx[j])
                worst_c = c
        if it == 0:
            print(f"\nMinimax S^3(1) 5-partition on {N} antipodal pts: start diam = {math.sqrt(2-2*worst_dot):.6f}")
        u, v = worst_pair
        # Try moving u or v to another color
        best_move = None
        best_new_min_dot = -2.0
        for pt in (u, v):
            for nc in range(5):
                if nc == worst_c: continue
                idx = np.where(col == nc)[0]
                md = float(np.min(GY[pt, idx])) if len(idx) > 0 else 1.0
                if md > best_new_min_dot:
                    best_new_min_dot = md
                    best_move = (pt, nc)
        if best_new_min_dot > worst_dot + 1e-9:
            col[best_move[0]] = best_move[1]
        else:
            break
    final_diam = math.sqrt(max(0.0, 2.0 - 2.0 * worst_dot))
    print(f"After {it} minimax moves on {N} pts on S^3(1): diam = {final_diam:.6f} (dot={worst_dot:.6f}, safe R={1/final_diam:.6f})")
    print("NOTE: If diam < sqrt(5/2) = 1.58114 on dense S^3(1), then 5 sets cover B^4(R_Jung) directly!!")
    print("      Compare: sqrt(5/2) = 1.581139, sqrt(10/3) = 1.825742, sqrt(8/3) = 1.632993\n")

def test_reuleaux_and_adversarial_4d():
    """
    Attack 1A: Search for a finite set X subset R^4 of diameter 1 whose BEST 5-partition
    has diameter as large as possible (hunting for >= 1.0000 -> DISPROOF of Borsuk 4D!).
    Also test:
      - Regular 4-simplex + points on its Reuleaux intersection boundary (kept to diam <= 1)
      - 4-simplex + Lenz arcs
      - Continuous adversarial minimax optimization on N = 12, 20, 35, 60 points in R^4!
    """
    print("=== 2. ADVERSARIAL SEARCH FOR HARDEST DIAMETER-1 SETS IN R^4 ===")
    V5 = regular_4_simplex_unit() * math.sqrt(2/5)  # edge length 1!
    # Verify edge length 1
    d01 = np.linalg.norm(V5[0] - V5[1])
    assert abs(d01 - 1.0) < 1e-12

    # First: construct a maximal diameter-1 subset of the Reuleaux 4-simplex R_4 = cap B(v_i, 1)!
    # Greedy maximal clique in distance <= 1 inside cap B(v_i, 1) starting from V5!
    rng = np.random.default_rng(7)
    # Sample boundary of cap B(v_i, 1): shoot rays from origin in random directions,
    # compute max t >= 0 such that ||t*u - v_i|| <= 1 for all i=0..4!
    dirs = rng.normal(size=(20000, 4))
    dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
    # For each u, ||t*u - v_i||^2 = t^2 - 2 t (u.v_i) + R^2 <= 1, where R^2 = 2/5
    # t <= (u.v_i) + sqrt((u.v_i)^2 + 1 - R^2) = (u.v_i) + sqrt((u.v_i)^2 + 3/5)
    dots = dirs @ V5.T  # shape (M, 5)
    t_max = np.min(dots + np.sqrt(dots**2 + 0.6), axis=1)
    bnd = dirs * t_max[:, None]
    # Check max pairwise dist of Reuleaux 4-simplex!
    # Sample 3000 boundary points
    sub = bnd[:3000]
    Dmat = np.linalg.norm(sub[:, None, :] - sub[None, :, :], axis=-1)
    print(f"Reuleaux 4-simplex boundary: max radius={np.max(t_max):.6f}, min radius={np.min(t_max):.6f}, approx diam={np.max(Dmat):.6f}")

    # Build a diameter-1 constant-width-like body containing V5 by greedy acceptance from bnd (and symmetric Meissner-like rounding!)
    # Wait: sort bnd by radius descending (sharpest protruding parts first!) or by how many v_i are at dist 1!
    # Points at dist 1 from >= 2 vertices of V5:
    near_cnt = np.sum(np.abs(np.linalg.norm(bnd[:, None, :] - V5[None, :, :], axis=-1) - 1.0) < 0.02, axis=1)
    order = np.argsort(-t_max)  # largest norm first
    X = list(V5)
    for idx in order:
        p = bnd[idx]
        # Check dist <= 1 to all existing X
        arr = np.array(X)
        if np.max(np.linalg.norm(arr - p, axis=1)) <= 1.0 + 1e-12:
            X.append(p)
            if len(X) >= 250:
                break
    X = np.array(X)
    DX = np.linalg.norm(X[:, None, :] - X[None, :, :], axis=-1)
    print(f"Greedy diam-1 body containing 4-simplex: n={len(X)}, diam={np.max(DX):.6f}")

    # Find best 5-partition of X by minimax local search (20 random restarts)
    best_overall = 10.0
    for restart in range(10):
        # Init: Voronoi around V5 (or random)
        if restart == 0:
            col = np.argmax(X @ V5.T, axis=1)
        else:
            col = rng.integers(0, 5, size=len(X))
        for it in range(3000):
            worst_d = -1.0
            worst_pair = None
            worst_c = -1
            for c in range(5):
                idx = np.where(col == c)[0]
                if len(idx) < 2: continue
                subD = DX[np.ix_(idx, idx)]
                pos = np.argmax(subD)
                i, j = divmod(pos, len(idx))
                val = subD[i, j]
                if val > worst_d:
                    worst_d = val
                    worst_pair = (idx[i], idx[j])
                    worst_c = c
            u, v = worst_pair
            best_move = None
            best_nd = 10.0
            for pt in (u, v):
                for nc in range(5):
                    if nc == worst_c: continue
                    idx = np.where(col == nc)[0]
                    nd = float(np.max(DX[pt, idx])) if len(idx) > 0 else 0.0
                    if nd < best_nd:
                        best_nd = nd
                        best_move = (pt, nc)
            if best_nd < worst_d - 1e-9:
                col[best_move[0]] = best_move[1]
            else:
                break
        if worst_d < best_overall:
            best_overall = worst_d
    print(f"  Best 5-partition diameter of greedy Reuleaux-4 body (250 pts): {best_overall:.6f}")

    # Test 5-partition of a 4D Ball of radius 1/2 (diameter 1):
    # Wait: we already know B^4(1/2) has 5-partition diam <= 0.5 * sqrt(10/3) = 0.91287!
    # What about 5-partition of K(p1, p2, p3, p4, p5) intersected with diameter-1 bodies
    # at intermediate circumradius R in [0.55, 0.632]?!
    # Let's build a RANDOMIZED MAXIMAL DIAMETER-1 BODY around a regular 3-simplex (tetrahedron)
    # of edge length 1 (circumradius R = sqrt(3/8) = 0.61237!) embedded in R^3 x {0},
    # plus points in the 4th coordinate!
    print("\n=== 3. TESTING DIAM-1 BODIES WITH CIRCUMRADIUS R = 0.577 (EQUILATERAL TRIANGLE) & R = 0.612 (TETRAHEDRON) ===")
    # Equilateral triangle of side 1 in R^2 x {0,0}: R = 1/sqrt(3) = 0.57735
    tri = np.array([
        [math.cos(2*math.pi*k/3)/math.sqrt(3), math.sin(2*math.pi*k/3)/math.sqrt(3), 0.0, 0.0]
        for k in range(3)
    ])
    # Regular tetrahedron of side 1 in R^3 x {0}: R = sqrt(3/8) = 0.61237
    tet_raw = np.array([[1,1,1,0], [1,-1,-1,0], [-1,1,-1,0], [-1,-1,1,0]], dtype=float)
    tet = tet_raw / np.linalg.norm(tet_raw[0] - tet_raw[1])

    for name, seed_pts in [("Equil-Tri (R=0.577)", tri), ("Reg-Tet (R=0.612)", tet), ("Reg-4Simp (R=0.632)", V5)]:
        R0 = np.max(np.linalg.norm(seed_pts, axis=1))
        # Generate random points in B^4(0, R0) that have dist <= 1 to seed_pts,
        # then greedily add points keeping diameter <= 1 (trying several random orders + antipodal-avoidance!)
        worst_body_5diam = 0.0
        for trial in range(8):
            cands = rng.normal(size=(15000, 4))
            cands /= np.linalg.norm(cands, axis=1, keepdims=True)
            # Bias heavily toward boundary of B^4(0, R0) and Reuleaux boundary!
            radii = R0 * (rng.random(15000) ** 0.15)
            cands *= radii[:, None]
            # Filter dist <= 1 to seed_pts
            dseed = np.max(np.linalg.norm(cands[:, None, :] - seed_pts[None, :, :], axis=-1), axis=1)
            cands = cands[dseed <= 1.0 + 1e-12]
            # Sort by radius descending with noise
            norms = np.linalg.norm(cands, axis=1) + rng.normal(0, 0.03, size=len(cands))
            cands = cands[np.argsort(-norms)]
            pts = list(seed_pts)
            for p in cands:
                arr = np.array(pts)
                if np.max(np.linalg.norm(arr - p, axis=1)) <= 1.0 + 1e-12:
                    pts.append(p)
                    if len(pts) >= 200:
                        break
            pts = np.array(pts)
            D = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
            # Find best 5-partition (10 restarts)
            best_5 = 10.0
            for rs in range(10):
                col = rng.integers(0, 5, size=len(pts))
                for _ in range(2500):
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
                if wd < best_5:
                    best_5 = wd
            if best_5 > worst_body_5diam:
                worst_body_5diam = best_5
        print(f"  [{name}] hardest greedy diam-1 body (200 pts): min 5-part diam = {worst_body_5diam:.6f}")

if __name__ == "__main__":
    test_shaved_5_cones()
    test_reuleaux_and_adversarial_4d()
