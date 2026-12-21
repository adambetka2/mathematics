import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from itertools import combinations
import random, time
import sys
sys.path.insert(0, '.scratch/oda164')
from oda_hunt import SmoothFan, enumerate_lattice_points, fan_Pn, fan_twisted_bundle

# === HUNT FOR NON-IDP PAIRS (P_0, P_1) WITH THE *EXACT SAME* SMOOTH NORMAL FAN Sigma ===
# Theorem: If P_0, P_1 in R^d share the SAME smooth complete projective fan Sigma,
# then C = Cayley(P_0, P_1) in R^{d+1} is a SMOOTH lattice (d+1)-polytope!
# If (P_0 \cap Z^d) + (P_1 \cap Z^d) != (P_0 + P_1) \cap Z^d, then C fails IDP at k=2,
# 100% UNCONDITIONALLY DISPROVING ODA'S CONJECTURE (#164) in dimension d+1!

def find_extreme_ample_bs(F, k_samples=8, rng=None):
    rels = F.wall_relations()
    if not rels: return []
    m = len(F.rays)
    c0 = set(F.cones[0])
    free = [i for i in range(m) if i not in c0]
    fmap = {i: idx for idx, i in enumerate(free)}
    nf = len(free)
    A = np.zeros((len(rels), nf))
    for ri, (_, _, _, rel) in enumerate(rels):
        for k, coeff in rel.items():
            if k in fmap: A[ri, fmap[k]] = coeff

    # Also compute edge-length objectives: minimizing SPECIFIC wall-lengths (rel . b == 1)
    # forces specific edges to have length 1 (making P_i super thin along those walls while wide elsewhere!)
    bs = []
    seen = set()
    for s in range(k_samples):
        if s == 0:
            c_obj = np.ones(nf)
        elif s <= len(rels):
            # Weight heavily on a random subset of walls to force them to length 1!
            w_sub = rng.sample(range(len(rels)), max(1, len(rels)//3))
            c_obj = np.zeros(nf)
            for ri in w_sub: c_obj += A[ri]
            # Add tiny positive regularization on all walls to keep bounded
            c_obj += 0.05 * np.sum(A, axis=0)
        else:
            c_obj = np.array([rng.uniform(0.01, 10.0) for _ in range(nf)])
        res = milp(c=c_obj, integrality=np.ones(nf),
                   bounds=Bounds(lb=-60, ub=60),
                   constraints=LinearConstraint(A, lb=np.ones(len(rels)), ub=np.full(len(rels), np.inf)))
        if not res.success: continue
        b = np.zeros(m, dtype=np.int64)
        for i, idx in fmap.items(): b[i] = int(round(res.x[idx]))
        if any(sum(coeff * b[k] for k, coeff in rel.items()) < 1 for _, _, _, rel in rels):
            continue
        bt = tuple(b.tolist())
        if bt not in seen:
            seen.add(bt)
            bs.append(b)
    return bs

def check_pair_idp(U, b0, b1):
    S0 = enumerate_lattice_points(U, b0, scale=1)
    if S0 is None or len(S0) > 350: return None, 0, 0, 0
    S1 = enumerate_lattice_points(U, b1, scale=1)
    if S1 is None or len(S1) > 350: return None, len(S0), 0, 0
    # Minkowski sum P0 + P1 has EXACT facet heights b0 + b1 (since SAME normal fan!)
    T = enumerate_lattice_points(U, b0 + b1, scale=1)
    if T is None: return None, len(S0), len(S1), 0
    d = U.shape[1]
    sums = set()
    for p in S0:
        for q in S1:
            sums.add(tuple(p[k] + q[k] for k in range(d)))
    missing = [x for x in T if x not in sums]
    return missing, len(S0), len(S1), len(T)

# Also build a TORIC RESOLUTION of non-IDP 3D/4D simplices (like Reeve's simplex!)
# Wait: start from ANY non-unimodular 3D/4D fan (e.g. normal fan of Reeve(r=2,3,4)) and resolve it
# by stellar subdivision of non-smooth cones!
def resolve_fan_to_smooth(d, rays, cones, max_rays=25):
    rays = [np.array(r, dtype=np.int64) for r in rays]
    cones = [tuple(sorted(c)) for c in cones]
    while len(rays) < max_rays:
        bad = None; bad_det = 1
        for c in cones:
            M = np.array([rays[i] for i in c], dtype=np.int64)
            det = abs(int(round(np.linalg.det(M))))
            if det > bad_det:
                bad_det = det; bad = c
        if bad is None:
            return SmoothFan(d, rays, cones)
        # Find a primitive lattice vector strictly inside cone(bad) (or on a non-unimodular face of bad)!
        M = np.array([rays[i] for i in bad], dtype=np.int64) # rows are rays
        # Check all integer combos sum alpha_i r_i / det with 0 <= alpha_i < det!
        found_v = None; best_norm = 1e18
        # Enumerate lattice points in fundamental parallelepiped of M^T
        # Use Smith/Hermite or simple search over M^{-1} * Z^d!
        Minv = np.linalg.inv(M.astype(np.float64))
        # Generate random/exhaustive fractional coords in [0, 1)^d with denom = bad_det
        for trial in range(min(bad_det**d, 5000)):
            # Actually compute exact integer points inside fundamental box using Hermite or direct search on small det!
            if bad_det <= 6:
                break
        # Simple exact search over all faces of bad (subfaces of size 2..d) with non-unit gcd/det,
        # or find nonzero lattice point v = sum c_i rays[bad[i]] with c_i in [0, 1), not all 0!
        # Let's use exact integer search on bounding box of fundamental parallelepiped:
        verts = []
        for mask in range(1 << d):
            pt = np.zeros(d, dtype=np.int64)
            for k in range(d):
                if (mask >> k) & 1: pt += M[k]
            verts.append(pt)
        V = np.array(verts)
        lo = V.min(axis=0); hi = V.max(axis=0)
        if np.prod(hi - lo + 1) > 100000:
            return None
        grids = [np.arange(lo[k], hi[k]+1) for k in range(d)]
        mesh = np.meshgrid(*grids, indexing='ij')
        pts = np.stack([g.ravel() for g in mesh], axis=1)
        coords = pts @ Minv # row vector pt = coords @ M
        # Keep strictly nonzero points with all coords in [0, 1 - 1e-6] and sum(coords) > 1e-6!
        ok = np.all(coords >= -1e-6, axis=1) & np.all(coords < 1.0 - 1e-6, axis=1) & (np.sum(coords, axis=1) > 1e-6)
        cands = pts[ok]
        cand_coords = coords[ok]
        if len(cands) == 0:
            return None
        # Prefer minimal support (smallest face!) and smallest sum(coords)
        best_score = (999, 999.0)
        best_v = None; best_face = None
        for pt, cc in zip(cands, cand_coords):
            g = int(np.gcd.reduce(np.abs(pt)))
            if g != 1: continue
            supp = tuple(sorted(bad[k] for k in range(d) if cc[k] > 1e-6))
            sc = (len(supp), float(np.sum(cc)))
            if sc < best_score:
                best_score = sc; best_v = pt; best_face = supp
        if best_v is None: return None
        # Star subdivide ALL cones containing best_face at best_v!
        new_idx = len(rays)
        rays.append(best_v)
        fset = set(best_face)
        new_cones = []
        for c in cones:
            if fset.issubset(c):
                for r in best_face:
                    new_cones.append(tuple(sorted([x for x in c if x != r] + [new_idx])))
            else:
                new_cones.append(c)
        cones = new_cones
    return None

# TEST 1: Resolve Reeve 3-simplices (r = 2, 3, 4, 5) and 4D empty non-IDP simplices!
print("=== Testing Smooth Resolutions of Reeve 3D & 4D Simplices (Single + Cayley Pairs!) ===")
rng = random.Random(2026)
for r in [2, 3, 4, 5]:
    # Normal fan of Reeve(r): rays = [(0,0,-1), (-r,0,1), (0,-r,1), (r,r,-1)]?
    # Check Reeve(r) = conv{(0,0,0),(1,0,0),(0,1,0),(1,1,r)}:
    # Facets:
    #   z >= 0 -> (0,0,-1)
    #   r*x - z >= 0 -> (-r, 0, 1)  [at (0,0,0),(0,1,0),(1,1,r): 0, 0, 0; at (1,0,0): -r < 0!]
    #   r*y - z >= 0 -> (0, -r, 1)
    #   r*x + r*y - z <= r -> (r, r, -1) [at (1,0,0),(0,1,0),(1,1,r): r, r, r; at (0,0,0): 0 < r!]
    rays = [[0,0,-1], [-r,0,1], [0,-r,1], [r,r,-1]]
    cones = list(combinations(range(4), 3))
    F = resolve_fan_to_smooth(3, rays, cones, max_rays=25)
    if F is None:
        print(f"  Reeve3(r={r}): resolution > 25 rays, skipped")
        continue
    bs = find_extreme_ample_bs(F, k_samples=12, rng=rng)
    U = np.array(F.rays, dtype=np.int64)
    pairs_checked = 0
    for i in range(len(bs)):
        for j in range(i, len(bs)):
            miss, n0, n1, nT = check_pair_idp(U, bs[i], bs[j])
            if miss is None: continue
            pairs_checked += 1
            if miss:
                print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (Cayley in d=4 from Reeve3(r={r})) !!!")
                print(f"  missing={miss[:5]}, rays={F.rays}, b0={bs[i]}, b1={bs[j]}")
                raise SystemExit(0)
    print(f"  Reeve3(r={r}) resolved: rays={len(F.rays)}, cones={len(F.cones)}, extreme_b={len(bs)}, pairs_checked={pairs_checked}, all IDP")

# TEST 2: Random high-Picard-rank twisted/flopped smooth fans in d=3 (up to 15 rays -> Cayley in d=4!) and d=4 (up to 12 rays -> Cayley in d=5!)
t0 = time.time()
for d, blow_range, n_fans in [(3, (5, 11), 150), (4, (3, 7), 100)]:
    tot_pairs = 0; max_rays = 0; flips = 0
    for fi in range(n_fans):
        if fi % 2 == 0: F = fan_Pn(d)
        else: F = fan_twisted_bundle(d, [rng.choice([1,2,3,4,-2,-3])])
        for _ in range(rng.randint(*blow_range)):
            cn = rng.choice(F.cones)
            face = tuple(sorted(rng.sample(cn, rng.randint(2, d))))
            F = F.star_subdivide(face)
            for _ in range(2):
                F2 = F.try_flop_or_flip(rng)
                if F2 is not None: F = F2; flips += 1
        bs = find_extreme_ample_bs(F, k_samples=8, rng=rng)
        if not bs: continue
        U = np.array(F.rays, dtype=np.int64)
        for i in range(len(bs)):
            for j in range(i, len(bs)):
                miss, n0, n1, nT = check_pair_idp(U, bs[i], bs[j])
                if miss is None: continue
                tot_pairs += 1
                if len(F.rays) > max_rays: max_rays = len(F.rays)
                if miss:
                    print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (Cayley in d={d+1}) !!!")
                    print(f"  rays={F.rays}")
                    print(f"  b0={bs[i].tolist()}, b1={bs[j].tolist()}, missing={miss[:5]}")
                    raise SystemExit(0)
    print(f"Cayley d->{d+1} (base d={d}): checked {tot_pairs} extreme smooth pairs across {n_fans} fans (flips={flips}, max_rays={max_rays}, {time.time()-t0:.1f}s)", flush=True)
