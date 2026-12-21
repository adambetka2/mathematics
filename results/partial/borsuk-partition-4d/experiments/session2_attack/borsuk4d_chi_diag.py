# Razor-sharp diagnostic on 4D Borsuk (#461):
# 1) Does K = B^4(0, R) cap (cap_i B^4(p_i, 1)) have a 5-coloring of G_{>=1}(K) (NON-CONVEX 5-partition!)?
#    Check BOTH:
#      (a) clique number omega(G_{>=1}(K))! (If K contains 6 points pairwise >= 1, then chi >= 6 IMMEDIATELY!)
#      (b) exact chromatic number / 5-colorability of a dense boundary+MID10+600-cell net of K!
# 2) Test Chalmers's "4 balls + 1 residual" (5 pieces total!) on K(Reg-4Simp, R), K(Reg-Tet, R), K(Equil-Tri, R)
#    across ALL R in [0.548, 0.6325]!
# 3) Test 5 balls of radius < 1/2 covering K(Reg-4Simp, R)!

import itertools, math
import numpy as np
from scipy.optimize import minimize

_e = np.eye(5) - 0.2
_u, _, _ = np.linalg.svd(_e)
SIMP5 = _e @ _u[:, :4]
SIMP5 /= np.linalg.norm(SIMP5, axis=1, keepdims=True)
TET4 = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float) / math.sqrt(3)
TRI3 = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])

# Build deterministic dense 4D direction set: 600-cell (120) + 120-cell vertices (600) + SIMP5 + -SIMP5 + MID10 + 1000 random
def build_dir_net():
    phi = (1 + math.sqrt(5)) / 2
    dirs = []
    # 600-cell (120)
    for i in range(4):
        for s in (-1, 1):
            v = [0,0,0,0]; v[i] = s; dirs.append(v)
    for s in itertools.product((-0.5, 0.5), repeat=4):
        dirs.append(list(s))
    even_perms = [p for p in itertools.permutations(range(4))
                  if sum(1 for a in range(4) for b in range(a+1, 4) if p[a] > p[b]) % 2 == 0]
    for p in even_perms:
        for s1, s2, s3 in itertools.product((-1, 1), repeat=3):
            vals = [0.0, s1*0.5, s2*phi/2, s3/(2*phi)]
            dirs.append([vals[p[k]] for k in range(4)])
    # Add SIMP5, -SIMP5, MID10, -MID10, TET4, -TET4, TRI3, -TRI3
    for a, b in itertools.combinations(range(5), 2):
        m = (-SIMP5[a] - SIMP5[b]); m /= np.linalg.norm(m)
        dirs.append(m.tolist()); dirs.append((-m).tolist())
    for v in list(SIMP5) + list(-SIMP5) + list(TET4) + list(-TET4) + list(TRI3) + list(-TRI3):
        dirs.append(v.tolist())
    # Add 4000 random directions
    rng = np.random.default_rng(2026)
    U = rng.normal(size=(4000, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    dirs = np.vstack([np.array(dirs, dtype=float), U])
    return dirs

DIRS = build_dir_net()

def push_to_K(R, balls):
    tmax = np.full(len(DIRS), R)
    for b in balls:
        dots = DIRS @ b; b2 = float(np.dot(b, b))
        tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
    return DIRS * np.maximum(0.0, tmax)[:, None]

def max_clique_ge(pts, thresh=1.0):
    # Check if there is a 6-clique (or largest clique) of pairwise distances >= thresh!
    # Keep only points with at least 1 neighbor at distance >= thresh!
    G = pts @ pts.T
    n2 = np.sum(pts*pts, axis=1)
    D = np.sqrt(np.maximum(0.0, n2[:, None] + n2[None, :] - 2.0*G))
    deg = np.sum(D >= thresh, axis=1)
    active = np.where(deg >= 5)[0]
    if len(active) == 0:
        return int(np.max(deg) > 0) + 1 if np.any(deg > 0) else 1, 0
    # Subsample active to max 800 highest-degree points for fast Bron-Kerbosch / greedy!
    if len(active) > 800:
        active = active[np.argsort(-deg[active])[:800]]
    subD = (D[np.ix_(active, active)] >= thresh)
    adj_masks = [0]*len(active)
    for i in range(len(active)):
        m = 0
        for j in np.where(subD[i])[0]:
            if j != i: m |= (1 << int(j))
        adj_masks[i] = m
    best_clq = [0]
    def bk(R_sz, P_mask):
        if P_mask == 0:
            if R_sz > best_clq[0]: best_clq[0] = R_sz
            return
        if R_sz + P_mask.bit_count() <= best_clq[0]: return
        if best_clq[0] >= 6: return
        # Pivot
        u = (P_mask & -P_mask).bit_length() - 1
        cand = P_mask & ~adj_masks[u]
        while cand:
            lb = cand & -cand
            v = lb.bit_length() - 1
            cand ^= lb
            bk(R_sz + 1, P_mask & adj_masks[v])
            P_mask &= ~lb
    bk(0, (1 << len(active)) - 1)
    return best_clq[0], len(active)

# 1) Check clique number omega(G_{>=1}(K)) and 5-colorability of G_{>=1}(K)!
print("=== 1. CLIQUE NUMBER omega(G_{>=1}(K)) FOR HARDEST K(P, R) CASES ===")
for name, R, P_base in [
    ("k=5 Reg-4Simp R=0.555", 0.555, SIMP5),
    ("k=5 Reg-4Simp R=0.560", 0.560, SIMP5),
    ("k=5 Reg-4Simp R=0.565", 0.565, SIMP5),
    ("k=5 Reg-4Simp R=0.570", 0.570, SIMP5),
    ("k=5 Reg-4Simp R=0.600", 0.600, SIMP5),
    ("k=5 Reg-4Simp R=0.632", math.sqrt(2/5), SIMP5),
    ("k=4 Reg-Tet   R=0.560", 0.560, TET4),
    ("k=4 Reg-Tet   R=0.585", 0.585, TET4),
    ("k=4 Reg-Tet   R=0.612", math.sqrt(3/8), TET4),
    ("k=3 Equil-Tri R=0.560", 0.560, TRI3),
    ("k=3 Equil-Tri R=0.577", 1/math.sqrt(3), TRI3),
    ("Pure B^4(0, 0.550)   ", 0.550, np.zeros((0, 4))),
    ("Pure B^4(0, 0.560)   ", 0.560, np.zeros((0, 4))),
]:
    balls = [p * R for p in P_base]
    pts = push_to_K(R, balls)
    om, n_act = max_clique_ge(pts, 1.0 - 1e-6)
    om99, _ = max_clique_ge(pts, 0.99)
    print(f"  {name:24s} | omega(>=1.00) = {om}, omega(>=0.99) = {om99} (deg>=5 pts: {n_act})")

# 2) Test 5-BALLS COVERING RADIUS and 4-BALLS + RESIDUAL (5 pieces!) on k=5 Reg-4Simp, k=4 Reg-Tet, k=3 Equil-Tri!
print("\n=== 2. 5-BALLS COVER & 4-BALLS + NON-CONVEX RESIDUAL (EXACT DIAM OF RESIDUAL!) ===")
for name, R, P_base in [
    ("k=5 Reg-4Simp R=0.560", 0.560, SIMP5),
    ("k=5 Reg-4Simp R=0.580", 0.580, SIMP5),
    ("k=5 Reg-4Simp R=0.600", 0.600, SIMP5),
    ("k=5 Reg-4Simp R=0.632", math.sqrt(2/5), SIMP5),
    ("k=4 Reg-Tet   R=0.580", 0.580, TET4),
    ("k=4 Reg-Tet   R=0.612", math.sqrt(3/8), TET4),
    ("k=3 Equil-Tri R=0.577", 1/math.sqrt(3), TRI3),
]:
    balls = [p * R for p in P_base]
    pts = push_to_K(R, balls)
    # Test 5 balls centered at alpha * SIMP5!
    best_r5 = 10.0; best_a5 = 0.0
    for alpha in np.linspace(0.05, 0.45, 41):
        C = SIMP5 * alpha
        dmin = np.min(np.linalg.norm(pts[:, None, :] - C[None, :, :], axis=-1), axis=1)
        r = float(np.max(dmin))
        if r < best_r5: best_r5 = r; best_a5 = alpha
    # Test 4 balls of radius r = 0.495 centered at alpha * P_base[:4] (or SIMP5[:4]), check max diam of residual!
    best_res = 10.0; best_a4 = 0.0
    C4_dir = P_base[:4] if len(P_base) >= 4 else SIMP5[:4]
    for alpha in np.linspace(0.05, 0.55, 51):
        C4 = C4_dir * alpha
        dmin4 = np.min(np.linalg.norm(pts[:, None, :] - C4[None, :, :], axis=-1), axis=1)
        rem = pts[dmin4 >= 0.495]
        if len(rem) < 2:
            rd = 0.0
        else:
            G = rem @ rem.T; n2 = np.sum(rem*rem, axis=1)
            rd = math.sqrt(max(0.0, float(np.max(n2[:, None] + n2[None, :] - 2.0*G))))
        if rd < best_res: best_res = rd; best_a4 = alpha
    print(f"  {name:24s} | 5-balls min_r = {best_r5:.4f} (need <0.500, alpha={best_a5:.2f}) | 4-balls(0.495)+res diam = {best_res:.4f} (alpha={best_a4:.2f})")
