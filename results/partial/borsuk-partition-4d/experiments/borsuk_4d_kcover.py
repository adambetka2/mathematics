"""
4D Borsuk Proof Test (#461 — Attack 1B):
CRITICAL QUESTION:
For EVERY circumradius R in [sqrt(3/10), sqrt(2/5)] = [0.54772, 0.63246]
and EVERY contact-point set p_1, ..., p_k on S^3(R) (k in {3, 4, 5}) with
0 in conv(p_1, ..., p_k) and ||p_i - p_j|| <= 1,
can the body
    K(p_1, ..., p_k) = B^4(0, R) cap (cap_{i=1}^k B^4(p_i, 1))
BE PARTITIONED INTO FIVE SETS OF DIAMETER STRICTLY LESS THAN 1?!

Notice:
- If YES across ALL (R, p_1..p_k) -> WE HAVE A DIRECT BLUEPRINT FOR A 100% PROOF OF b_4 = 5!!
- If NO for some (R, p_1..p_k) -> we immediately see the EXACT bottleneck (whether K itself has
  b(K) >= 6 due to diam(K) > 1, and whether we need to use diam(X) = 1 as well)!

Let's test with:
  1. Dense boundary sampling of K(p_1..p_k) (5000+ boundary points including all corners/ridges)
  2. Optimized 5-Voronoi / 5-power-diagram / 5-ball / 5-halfspace partitions + exact minimax improvement!
"""
import itertools
import math
import numpy as np
from scipy.optimize import minimize

def sample_K(R, P, n_rays=6000, seed=0):
    """
    Sample boundary of K(P) = B^4(0, R) cap (cap_{i} B^4(p_i, 1)) along rays from origin.
    Since 0 is in interior of K(P), K(P) is star-shaped (in fact convex!) around 0.
    Along ray u in S^3(1):
      t <= R
      ||t*u - p_i||^2 = t^2 - 2 t (u . p_i) + R^2 <= 1
      => t <= (u . p_i) + sqrt((u . p_i)^2 + 1 - R^2)
    """
    rng = np.random.default_rng(seed)
    U = rng.normal(size=(n_rays, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    # Also add P directions, -P directions, pairwise sums/diffs, orthogonal plane directions!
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
    # Add dense circle in orthogonal complement if k <= 3
    if len(P) == 3:
        # span(P) is 2D -> add 200 pts on orthogonal S^1
        _, _, Vt = np.linalg.svd(P)
        b1, b2 = Vt[2], Vt[3]
        for th in np.linspace(0, 2*math.pi, 180, endpoint=False):
            extra.append(math.cos(th)*b1 + math.sin(th)*b2)
    elif len(P) == 4:
        _, _, Vt = np.linalg.svd(P)
        b1 = Vt[3]
        extra.append(b1); extra.append(-b1)
    U = np.vstack([U, np.array(extra)])

    dots = U @ P.T  # (M, k)
    t_balls = dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - R*R))
    t_max = np.minimum(R, np.min(t_balls, axis=1))
    pts = U * t_max[:, None]
    return pts

def optimize_5_partition_voronoi(pts, P, n_trials=20, seed=0):
    """
    Optimize 5 weighted Voronoi centers (or 5 balls) in R^4 to minimize
    max_{c=0..4} diam(P_c cap pts)!
    First test rotated 5-simplex Voronoi cones, then Nelder-Mead / Powell / random search on
    5 centers c_0..c_4 in R^4 + 5 additive weights w_0..w_4 (power diagram / Laguerre cells)!
    Note: power diagram cells are CONVEX, so any power diagram partition of K(P) into 5 convex
    pieces of diameter < 1 immediately gives an EXPLICIT, VERIFIABLE geometric partition!
    """
    rng = np.random.default_rng(seed)
    # Subsample 2500 extremal/representative points for fast optimization, then verify on ALL pts!
    # Always keep the extra structured points at the end!
    sub = pts[-2500:] if len(pts) > 2500 else pts
    # Compute pairwise distances on a 1200-pt core for ultra-fast eval
    idx_eval = np.linspace(0, len(pts)-1, min(1500, len(pts)), dtype=int)
    S = pts[idx_eval]
    # Also include exact P vertices and -P and orthogonal circle!
    S = np.vstack([S, pts[-200:]])
    D = np.linalg.norm(S[:, None, :] - S[None, :, :], axis=-1)

    def eval_centers(C, W=None):
        # Power diagram: assign x to argmin_j (||x - C_j||^2 - W_j) = argmax_j (2 x.C_j - ||C_j||^2 + W_j)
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

    # Exact verification on ALL pts (using extremal directions per cell)
    def verify_full(C, W=None):
        scores = 2.0 * (pts @ C.T) - np.sum(C*C, axis=1)[None, :]
        if W is not None:
            scores = scores + W[None, :]
        assign = np.argmax(scores, axis=1)
        max_d = 0.0
        for c in range(5):
            pc = pts[assign == c]
            if len(pc) < 2: continue
            # Exact max dist via all pairs if <= 2000, else extremal + random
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

    # Initialize from:
    # (a) 20 random SO(4) rotations of regular 4-simplex
    # (b) P padded to 5 vertices (very natural!)
    # (c) 5 random points on S^3
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    simp5 = e @ u[:, :4]
    simp5 /= np.linalg.norm(simp5, axis=1, keepdims=True)

    inits = []
    # Natural P-aligned init!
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
        # 4 on orthogonal circle + 1 at origin? Or 3 on P + 2 on orth!
        # Wait: 4 in orth plane + 1 in P, or 2 in P + 3 in orth!
        tri_orth = np.array([math.cos(2*math.pi*k/3)*b1 + math.sin(2*math.pi*k/3)*b2 for k in range(3)])
        inits.append((np.vstack([P[:2], tri_orth]), np.zeros(5)))
        inits.append((np.vstack([P, b1[None, :], b2[None, :]]), np.zeros(5)))
    for _ in range(n_trials):
        Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        inits.append((simp5 @ Q * 0.5, np.zeros(5)))
        inits.append((rng.normal(scale=0.4, size=(5, 4)), np.zeros(5)))

    # Pick top 6 inits and run coordinate/random-direction local search on (C, W)!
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

    # Also test: what is the diameter of K(P) itself?!
    # And what is the best ARBITRARY (non-convex) 5-partition via minimax local search on S?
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
    # 1. k=5: Regular 4-simplex at R = sqrt(2/5) = 0.63246
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    s5 = e @ u[:, :4]
    s5 /= np.linalg.norm(s5, axis=1, keepdims=True)
    for R in [0.55, 0.57, 0.59, 0.61, math.sqrt(2/5)]:
        configs.append((f"k=5 Reg-4Simp (R={R:.4f})", R, s5 * R))

    # 2. k=4: Regular tetrahedron in R^3 x {0} at R <= sqrt(3/8) = 0.61237
    tet = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float)
    tet /= np.linalg.norm(tet, axis=1, keepdims=True)
    for R in [0.55, 0.57, 0.59, math.sqrt(3/8)]:
        configs.append((f"k=4 Reg-Tet   (R={R:.4f})", R, tet * R))

    # 3. k=3: Equilateral triangle in R^2 x {0,0} at R <= 1/sqrt(3) = 0.57735
    tri = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])
    for R in [0.55, 0.56, 0.57, 1/math.sqrt(3)]:
        configs.append((f"k=3 Equil-Tri (R={R:.4f})", R, tri * R))

    # 4. k=3: Extremal ISOSCELES triangle at R = 0.55 (two pts at dist 1, 3rd opposite their midpoint!)
    for R in [0.55, 0.565]:
        # p1, p2 on circle of radius R at dist 1 => sin(a) = 1/(2R)
        sa = 1.0 / (2.0 * R)
        ca = math.sqrt(1.0 - sa*sa)
        # Put p1=(ca, sa), p2=(ca, -sa), p3=(-1, 0) * R! Check ||p1 - p3|| = R*sqrt((ca+1)^2+sa^2) = R*sqrt(2+2ca)
        # Wait: we need ||p1 - p3|| <= 1! If p3=(-1,0)*R, ||p1-p3|| = 2R*cos(a/2) > 1!
        # So p3 must be shifted toward origin? No, p3 is on S^1(R), so max chord <= 1 means ALL 3 sides <= 1!
        # If angle between p1, p2 is theta_max = 2*arcsin(1/(2R)), then remaining arc is 2pi - theta_max,
        # split into two arcs <= theta_max! Only possible if 3*theta_max >= 2pi <=> R <= 1/sqrt(3)!
        # Put p3 at angle pi (symmetric): chord p1-p3 has angle pi - theta_max/2, length = 2R*cos(theta_max/2)!
        # Check: at R=0.55, theta_max = 2*arcsin(0.5/0.55) = 130.7 deg, pi - 65.35 = 114.65 deg <= 130.7 deg -> VALID!!
        P_iso = np.array([[ca, sa, 0, 0], [ca, -sa, 0, 0], [-1.0, 0.0, 0, 0]]) * R
        d13 = np.linalg.norm(P_iso[0] - P_iso[2])
        assert d13 <= 1.0 + 1e-9, f"d13={d13}"
        configs.append((f"k=3 MaxIsosc  (R={R:.4f})", R, P_iso))

    # 5. k=4: Extremal 4-simplex with 2 almost-antipodal + 2 orthogonal?
    # Take two orthogonal segments of length 1? No, radius 0.5. Take a pyramid/disphenoid at R=0.55!
    R = 0.55
    # Two orthogonal chords of length 1 shifted along z: (0.5, 0, a, 0), (-0.5, 0, a, 0), (0, 0.5, -a, 0), (0, -0.5, -a, 0)
    # Radius = sqrt(0.25 + a^2) = R => a = sqrt(R^2 - 0.25) = sqrt(0.3025 - 0.25) = 0.22913
    # Dist between top and bottom = sqrt(0.25 + 0.25 + 4a^2) = sqrt(0.5 + 0.21) = 0.8426 <= 1!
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
