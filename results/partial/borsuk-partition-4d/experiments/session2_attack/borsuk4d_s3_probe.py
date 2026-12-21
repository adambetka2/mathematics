# Test non-convex 5-partitions of S^3 (and therefore B^4(1) by coning to 0!)
# 1) First test our EXACT Petersen list-coloring shaving of the 5 regular-simplex Voronoi cells on S^3!
#    Remember: regular 4-simplex Voronoi cells hit max diameter sqrt(10/3) = 1.825742 ONLY at the 15 Petersen pairs
#    of the 10 edge midpoints u_{ab} = (-v_a - v_b) / sqrt(3/2)!
# 2) Also test general non-convex 5-partitions of S^3 (e.g., 10-cell / 15-cell / 24-cell / 600-cell / greedy-colored
#    Voronoi subdivisions grouped into 5 pieces!) to find the TRUE minimum diameter d_5(S^3)!

import itertools, math
import numpy as np

# Regular 4-simplex vertices V[0..4] on S^3
_e = np.eye(5) - 0.2
_u, _, _ = np.linalg.svd(_e)
V = _e @ _u[:, :4]
V /= np.linalg.norm(V, axis=1, keepdims=True)
PAIRS = list(itertools.combinations(range(5), 2))
MID10 = np.array([(-V[a] - V[b]) / np.linalg.norm(-V[a] - V[b]) for a, b in PAIRS])

# 1) Test explicit Petersen list-coloring of MID10:
# Color 0: {1,2}, {1,3}, {1,4}
# Color 1: {0,2}, {0,3}, {0,4}
# Color 2: {3,4}
# Color 3: {2,4}
# Color 4: {2,3}
pet_col = {
    (1,2): 0, (1,3): 0, (1,4): 0,
    (0,2): 1, (0,3): 1, (0,4): 1,
    (3,4): 2, (2,4): 3, (2,3): 4,
    (0,1): 2, # wait: we had 10 pairs! Let's check (0,1)!
}
# Check ALL 10 pairs!
# Color 0: (1,2), (1,3), (1,4) -> none disjoint!
# Color 1: (0,2), (0,3), (0,4) -> none disjoint!
# Remaining 4 pairs: (0,1), (2,3), (2,4), (3,4)!
# Color 2 gets (0,1) and (3,4)? NO! (0,1) and (3,4) ARE disjoint!
# Can we color ALL 10 pairs with 5 colors where c(a,b) not in {a,b} and no color gets a disjoint pair?
# Wait: check! Let's solve exact list-coloring of KG(5,2) in 5 lines!
pet_edges = [(i, j) for i in range(10) for j in range(i+1, 10) if not (set(PAIRS[i]) & set(PAIRS[j]))]
allowed = [[c for c in range(5) if c not in PAIRS[i]] for i in range(10)]
sols = []
def bt(i, cols):
    if i == 10:
        sols.append(list(cols)); return
    for c in allowed[i]:
        ok = True
        for j in range(i):
            if cols[j] == c and not (set(PAIRS[i]) & set(PAIRS[j])):
                ok = False; break
        if ok:
            cols.append(c); bt(i+1, cols); cols.pop()
            if len(sols) >= 5: return
bt(0, [])
print(f"Found {len(sols)} proper list-colorings of KG(5,2) (allowed = {{0..4}} \\ {{a,b}})!")
if sols:
    sc = sols[0]
    for i, p in enumerate(PAIRS): print(f"  {p} -> color {sc[i]}")

# Sample 40,000 points on S^3 (plus exact MID10 + V + -V + 24-cell!)
rng = np.random.default_rng(42)
P = rng.normal(size=(30000, 4))
P /= np.linalg.norm(P, axis=1, keepdims=True)
# Add MID10, V, -V
P = np.vstack([P, MID10, V, -V])

def eval_5part(asg):
    # Compute exact max diameter among 5 parts (subsampled/exact via dot products)
    # Using exact chunked matmul for speed!
    diams = []
    for c in range(5):
        pts = P[asg == c]
        if len(pts) < 2: diams.append(0.0); continue
        # Find min dot product among pts in chunks
        mn = 1.0
        bs = 1000
        for i in range(0, len(pts), bs):
            G = pts[i:i+bs] @ pts.T
            m = float(np.min(G))
            if m < mn: mn = m
        diams.append(math.sqrt(max(0.0, 2.0 - 2.0 * mn)))
    return max(diams), diams

# Baseline: pure regular 4-simplex Voronoi cones!
asg_base = np.argmax(P @ V.T, axis=1)
md, ds = eval_5part(asg_base)
print(f"\nBaseline 5 Voronoi cones on S^3: max_diam = {md:.6f} (theory sqrt(10/3)={math.sqrt(10/3):.6f}, R_ball={1/md:.6f})")

# Test Petersen-shaved Voronoi cells!
# Assign point x to color sc[m] if x . MID10[m] > tau (taking max over m), else argmax(x . V)!
if sols:
    sc = sols[0]
    dots_V = P @ V.T
    dots_M = P @ MID10.T
    best_md = 10.0; best_tau = 0.0
    for tau in np.linspace(0.65, 0.98, 34):
        asg = np.argmax(dots_V, axis=1)
        m_idx = np.argmax(dots_M, axis=1)
        m_val = dots_M[np.arange(len(P)), m_idx]
        override = m_val > tau
        asg[override] = np.array([sc[k] for k in m_idx[override]])
        md, ds = eval_5part(asg)
        if md < best_md:
            best_md = md; best_tau = tau
            print(f"  tau={tau:.3f}: max_diam = {md:.6f} (R_ball = {1/md:.6f}) | cells={[round(x,4) for x in ds]}")

# 2) ALSO test a general fine-grid 5-coloring on S^3 (e.g. 60-cell / 120-cell / 600-cell / 200 Voronoi cells grouped into 5 parts!)
# Take K=120 random/Fibonacci centers on S^3, build K Voronoi cells, and 5-color the K cells to minimize max diameter!
print("\n=== Test 2: Grouping K=120 Voronoi cells of S^3 into 5 non-convex parts! ===")
# Use exact 120 vertices of the regular 600-cell on S^3!!
# 600-cell vertices:
#   8 permutations of (+-1, 0, 0, 0)
#  16 of (+-1/2, +-1/2, +-1/2, +-1/2)
#  96 even permutations of (0, +-1/2, +-phi/2, +-1/(2*phi))
phi = (1 + math.sqrt(5)) / 2
c600 = []
for i in range(4):
    for s in (-1, 1):
        v = [0,0,0,0]; v[i] = s; c600.append(v)
for s0 in (-0.5, 0.5):
    for s1 in (-0.5, 0.5):
        for s2 in (-0.5, 0.5):
            for s3 in (-0.5, 0.5):
                c600.append([s0, s1, s2, s3])
base = [0.0, 0.5, phi/2, 1.0/(2*phi)]
even_perms = []
for p in itertools.permutations(range(4)):
    inv = sum(1 for a in range(4) for b in range(a+1, 4) if p[a] > p[b])
    if inv % 2 == 0: even_perms.append(p)
for p in even_perms:
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            for s3 in (-1, 1):
                vals = [0.0, s1*0.5, s2*phi/2, s3/(2*phi)]
                c600.append([vals[p[k]] for k in range(4)])
C120 = np.array(c600, dtype=float)
assert len(C120) == 120
# Map each sample point in P to its nearest 600-cell vertex
cell_of = np.argmax(P @ C120.T, axis=1)
# Precompute exact cell-to-cell max distance matrix D120[a, b] over sample points in cells a and b!
cell_pts = [P[cell_of == k] for k in range(120)]
D120 = np.zeros((120, 120))
for i in range(120):
    for j in range(i, 120):
        mn = float(np.min(cell_pts[i] @ cell_pts[j].T))
        d = math.sqrt(max(0.0, 2.0 - 2.0 * mn))
        D120[i, j] = D120[j, i] = d
print(f"Computed 120x120 600-cell Voronoi distance matrix! Single-cell max diam = {np.max(np.diag(D120)):.4f}")

# Optimize 5-coloring of the 120 cells to minimize max diameter!
best_glob = 10.0; best_col = None
for rs in range(25):
    if rs < 5:
        Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        col = np.argmax(C120 @ (V @ Q).T, axis=1)
    else:
        col = rng.integers(0, 5, size=120)
    for step in range(5000):
        # Find worst pair (i, j) with col[i] == col[j]
        wd = -1.0; wi = wj = wc = -1
        for c in range(5):
            idx = np.where(col == c)[0]
            if len(idx) == 0: continue
            sub = D120[np.ix_(idx, idx)]
            pos = int(np.argmax(sub))
            a, b = divmod(pos, len(idx))
            if sub[a, b] > wd:
                wd = sub[a, b]; wi, wj, wc = idx[a], idx[b], c
        # Try moving wi or wj to best other color
        best_mv = None; best_nd = wd
        for u in (wi, wj):
            for nc in range(5):
                if nc == wc: continue
                idx = np.where(col == nc)[0]
                nd = max(D120[u, u], float(np.max(D120[u, idx])) if len(idx) > 0 else 0.0)
                if nd < best_nd - 1e-12:
                    best_nd = nd; best_mv = (u, nc)
        if best_mv:
            col[best_mv[0]] = best_mv[1]
        else:
            break
    # recompute exact max
    wd = max(float(np.max(D120[np.ix_(np.where(col==c)[0], np.where(col==c)[0])])) for c in range(5) if np.any(col==c))
    if wd < best_glob:
        best_glob = wd; best_col = col.copy()
        print(f"  restart {rs:2d}: 600-cell 5-partition max_diam = {wd:.6f} (R_ball = {1/wd:.6f}) | sizes={[int(np.sum(col==c)) for c in range(5)]}")
