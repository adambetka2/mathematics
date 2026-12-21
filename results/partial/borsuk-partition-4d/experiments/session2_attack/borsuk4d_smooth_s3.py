# Test whether a SMOOTH CURVED (non-convex!) continuum 5-partition of S^3
#   c(x) = argmax_{i=0..4} f_i(x)
# (using degree-3 spherical polynomials / RBF / Petersen-list-colored smooth bumps!)
# can beat sqrt(10/3) = 1.825742 on the TRUE CONTINUUM S^3 (verified on 50,000 fresh points)!!
#
# AND ALSO test the EXACT SAME smooth curved 5-partition on K(Reg-4Simp, R = 0.560)!!
# (Remember: on K(Reg-4Simp, R = 0.560), 5 holes of radius 0.440 are punched in S^3(0.500),
#  so there is NO Borsuk-Ulam obstruction at all — a smooth non-convex 5-partition could drop WELL below 1.000!!)

import itertools, math
import numpy as np

_e = np.eye(5) - 0.2
_u, _, _ = np.linalg.svd(_e)
SIMP5 = _e @ _u[:, :4]
SIMP5 /= np.linalg.norm(SIMP5, axis=1, keepdims=True)
PAIRS = list(itertools.combinations(range(5), 2))
MID10 = np.array([(-SIMP5[a] - SIMP5[b]) / np.linalg.norm(-SIMP5[a] - SIMP5[b]) for a, b in PAIRS])

# Basis of functions on S^3 (all 4 linear + 10 quadratic + 20 cubic = 34 monomials, or 35 with constant)!
MONOS = []
for i in range(4): MONOS.append((i,))
for i in range(4):
    for j in range(i, 4): MONOS.append((i, j))
for i in range(4):
    for j in range(i, 4):
        for k in range(j, 4): MONOS.append((i, j, k))
# Add constant 1
def eval_basis(X):
    # X: (N, 4) -> Phi: (N, 35)
    cols = [np.ones(len(X))]
    for m in MONOS:
        v = np.ones(len(X))
        for idx in m: v = v * X[:, idx]
        cols.append(v)
    return np.column_stack(cols)

def max_diam_of_5part(P, asg):
    diams = []
    for c in range(5):
        pts = P[asg == c]
        if len(pts) < 2: diams.append(0.0); continue
        G = pts @ pts.T
        n2 = np.sum(pts*pts, axis=1)
        d2 = float(np.max(n2[:, None] + n2[None, :] - 2.0 * G))
        diams.append(math.sqrt(max(0.0, d2)))
    return max(diams), diams

def test_curved_5part(name, R, balls, n_train=6000, n_val=30000):
    rng = np.random.default_rng(123)
    def gen_pts(n, seed):
        r = np.random.default_rng(seed)
        U = r.normal(size=(n, 4))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        tmax = np.full(n, R)
        for b in balls:
            dots = U @ b; b2 = float(np.dot(b, b))
            tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
        return U * np.maximum(0.0, tmax)[:, None], U

    P_tr, U_tr = gen_pts(n_train, 10)
    P_val, U_val = gen_pts(n_val, 20)
    # Also include SIMP5, -SIMP5, MID10, -MID10 pushed to K!
    extra_U = np.vstack([SIMP5, -SIMP5, MID10, -MID10])
    tmax_e = np.full(len(extra_U), R)
    for b in balls:
        dots = extra_U @ b; b2 = float(np.dot(b, b))
        tmax_e = np.minimum(tmax_e, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
    P_tr = np.vstack([P_tr, extra_U * tmax_e[:, None]])
    U_tr = np.vstack([U_tr, extra_U])
    P_val = np.vstack([P_val, extra_U * tmax_e[:, None]])
    U_val = np.vstack([U_val, extra_U])

    # Evaluate basis on UNIT directions U (scale-invariant cones on S^3 — smooth & well-conditioned!)
    Phi_tr = eval_basis(U_tr)
    Phi_val = eval_basis(U_val)

    # Precompute pairwise distance matrix on training set P_tr!
    G_tr = P_tr @ P_tr.T
    n2_tr = np.sum(P_tr*P_tr, axis=1)
    D_tr = np.sqrt(np.maximum(0.0, n2_tr[:, None] + n2_tr[None, :] - 2.0 * G_tr))

    # Initialize W (35 x 5) to regular 4-simplex linear cones (rows 1..4 = SIMP5^T)!
    W_best = np.zeros((35, 5))
    W_best[1:5, :] = SIMP5.T
    base_tr, _ = max_diam_of_5part(P_tr, np.argmax(Phi_tr @ W_best, axis=1))
    base_val, _ = max_diam_of_5part(P_val, np.argmax(Phi_val @ W_best, axis=1))

    # Optimize W by targeted gradient-free / soft-margin worst-pair repulsion!
    # At each step: find the top worst pair (u, v) in worst cell c; push f_c down on u or v and push best alternative cell up!
    W = W_best.copy()
    best_tr = base_tr
    for it in range(1200):
        scores = Phi_tr @ W
        asg = np.argmax(scores, axis=1)
        # Find worst cell and worst pair in each cell
        wd = 0.0; worst_pairs = []
        for c in range(5):
            idx = np.where(asg == c)[0]
            if len(idx) < 2: continue
            sub = D_tr[np.ix_(idx, idx)]
            pos = int(np.argmax(sub))
            a, b = divmod(pos, len(idx))
            d = float(sub[a, b])
            worst_pairs.append((d, c, idx[a], idx[b]))
            if d > wd: wd = d
        if wd < best_tr:
            best_tr = wd; W_best = W.copy()
        # Update W to repel the worst pair(s) (smooth perceptron / subgradient on worst cell!)
        worst_pairs.sort(reverse=True)
        lr = 0.04 * (0.2 ** (it / 1200.0))
        d0, c0, u, v = worst_pairs[0]
        # Pick whichever of u, v has smaller margin to its 2nd-best cell (or random)
        # Check best alternative color for u and for v (minimizing max dist to that color!)
        best_alt = None; best_nd = 1e9
        for pt in (u, v):
            for nc in range(5):
                if nc == c0: continue
                idx_nc = np.where(asg == nc)[0]
                nd = float(np.max(D_tr[pt, idx_nc])) if len(idx_nc) > 0 else 0.0
                if nd < best_nd:
                    best_nd = nd; best_alt = (pt, nc)
        pt, nc = best_alt
        phi_p = Phi_tr[pt]
        phi_p = phi_p / (np.linalg.norm(phi_p) + 1e-12)
        W[:, c0] -= lr * phi_p
        W[:, nc] += lr * phi_p
        # Mild L2 regularization on higher-order terms to keep surface smooth!
        W[5:, :] *= 0.999

    # Evaluate on 30,000 fresh validation points!
    val_asg = np.argmax(Phi_val @ W_best, axis=1)
    # Chunked exact validation max diam!
    val_ds = []
    for c in range(5):
        pts = P_val[val_asg == c]
        if len(pts) < 2: val_ds.append(0.0); continue
        mn2 = 0.0
        n2v = np.sum(pts*pts, axis=1)
        for i in range(0, len(pts), 1000):
            d2 = np.max(n2v[i:i+1000, None] + n2v[None, :] - 2.0 * (pts[i:i+1000] @ pts.T))
            if d2 > mn2: mn2 = float(d2)
        val_ds.append(math.sqrt(max(0.0, mn2)))
    val_max = max(val_ds)
    print(f"  {name:26s} | base={base_val:.5f} -> curved_tr={best_tr:.5f}, VAL(30k)={val_max:.5f} | cells={[round(x,4) for x in val_ds]}", flush=True)

print("=== SMOOTH DEGREE-3 NON-CONVEX 5-PARTITION ON S^3 & K(Reg-4Simp, R) ===")
test_curved_5part("Unit S^3 (R=1.000)", 1.000, [])
test_curved_5part("k=5 Reg-4Simp R=0.555", 0.555, [p*0.555 for p in SIMP5])
test_curved_5part("k=5 Reg-4Simp R=0.560", 0.560, [p*0.560 for p in SIMP5])
test_curved_5part("k=5 Reg-4Simp R=0.565", 0.565, [p*0.565 for p in SIMP5])
test_curved_5part("k=5 Reg-4Simp R=0.570", 0.570, [p*0.570 for p in SIMP5])
