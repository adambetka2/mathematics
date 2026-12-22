import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from itertools import combinations
import random, time


class SmoothFan:
    def __init__(self, d, rays, cones):
        self.d = d
        self.rays = [np.array(r, dtype=np.int64) for r in rays]
        self.cones = [tuple(sorted(c)) for c in cones]

    def verify_smooth(self):
        for c in self.cones:
            M = np.array([self.rays[i] for i in c], dtype=np.int64)
            det = int(round(np.linalg.det(M)))
            if abs(det) != 1:
                return False
        return True

    def wall_relations(self):
        wall_map = {}
        for ci, c in enumerate(self.cones):
            for k in range(self.d):
                w = c[:k] + c[k+1:]
                wall_map.setdefault(w, []).append((ci, c[k]))
        rels = []
        for w, inc in wall_map.items():
            if len(inc) != 2:
                return None
            (_, a), (_, c) = inc
            B = np.array([self.rays[a]] + [self.rays[k] for k in w], dtype=np.float64).T
            sol = np.linalg.solve(B, -self.rays[c].astype(np.float64))
            isol = np.round(sol).astype(np.int64)
            check = isol[0]*self.rays[a] + self.rays[c] + sum(isol[j+1]*self.rays[w[j]] for j in range(self.d-1))
            if not np.all(check == 0) or isol[0] != 1:
                return None
            rel = {a: 1, c: 1}
            for j, k in enumerate(w):
                if isol[j+1] != 0:
                    rel[k] = int(isol[j+1])
            rels.append((w, a, c, rel))
        return rels

    def star_subdivide(self, face_rays):
        face_set = set(face_rays)
        new_u = sum(self.rays[i] for i in face_rays)
        new_idx = len(self.rays)
        new_rays = list(self.rays) + [new_u]
        new_cones = []
        touched = 0
        for c in self.cones:
            if face_set.issubset(c):
                touched += 1
                for r in face_rays:
                    nc = tuple(sorted([x for x in c if x != r] + [new_idx]))
                    new_cones.append(nc)
            else:
                new_cones.append(c)
        assert touched > 0
        return SmoothFan(self.d, new_rays, new_cones)

    def try_flop_or_flip(self, rng):
        rels = self.wall_relations()
        if not rels: return None
        rng.shuffle(rels)
        for (w, a, c, rel) in rels:
            pos = [k for k, v in rel.items() if v == 1]
            neg = [k for k, v in rel.items() if v == -1]
            if len(pos) + len(neg) != len(rel): continue
            if len(neg) < 2: continue
            neg_set = set(neg)
            pos_set = set(pos)
            star_neg = [cn for cn in self.cones if neg_set.issubset(cn)]
            extras = {}
            ok = True
            for cn in star_neg:
                rem = set(cn) - neg_set
                in_pos = rem & pos_set
                if len(in_pos) != len(pos) - 1:
                    ok = False; break
                extra = tuple(sorted(rem - pos_set))
                missing_p = next(iter(pos_set - in_pos))
                extras.setdefault(extra, set()).add(missing_p)
            if not ok or not extras: continue
            if not all(len(v) == len(pos) for v in extras.values()): continue
            new_cones = [cn for cn in self.cones if not neg_set.issubset(cn)]
            for extra in extras:
                for q in neg:
                    nc = tuple(sorted(list(pos_set) + [x for x in neg if x != q] + list(extra)))
                    new_cones.append(nc)
            nf = SmoothFan(self.d, self.rays, new_cones)
            if nf.verify_smooth():
                return nf
        return None

    def find_minimal_ample_b(self, rng=None):
        rels = self.wall_relations()
        if not rels: return None
        m = len(self.rays)
        c0 = set(self.cones[0])
        free = [i for i in range(m) if i not in c0]
        fmap = {i: idx for idx, i in enumerate(free)}
        nf = len(free)
        A = np.zeros((len(rels), nf))
        for ri, (_, _, _, rel) in enumerate(rels):
            for k, coeff in rel.items():
                if k in fmap: A[ri, fmap[k]] = coeff
        if rng is None:
            c_obj = np.ones(nf)
        else:
            c_obj = np.array([rng.uniform(0.5, 2.5) for _ in range(nf)])
        res = milp(c=c_obj, integrality=np.ones(nf),
                   bounds=Bounds(lb=-50, ub=50),
                   constraints=LinearConstraint(A, lb=np.ones(len(rels)), ub=np.full(len(rels), np.inf)))
        if not res.success: return None
        b = np.zeros(m, dtype=np.int64)
        for i, idx in fmap.items():
            b[i] = int(round(res.x[idx]))
        for _, _, _, rel in rels:
            if sum(coeff * b[k] for k, coeff in rel.items()) < 1:
                return None
        return b

def enumerate_lattice_points(U, b, scale=1):
    m, d = U.shape
    bs = b * scale
    lo = np.zeros(d, dtype=np.int64); hi = np.zeros(d, dtype=np.int64)
    for k in range(d):
        e = np.zeros(d); e[k] = 1.0
        r1 = linprog(e, A_ub=U, b_ub=bs, bounds=(None, None))
        r2 = linprog(-e, A_ub=U, b_ub=bs, bounds=(None, None))
        if not r1.success or not r2.success: return None
        lo[k] = int(np.floor(r1.fun - 1e-6))
        hi[k] = int(np.ceil(-r2.fun + 1e-6))
    vol_box = 1
    for k in range(d): vol_box *= max(0, hi[k] - lo[k] + 1)
    if vol_box > 300000: return None
    grids = [np.arange(lo[k], hi[k] + 1, dtype=np.int64) for k in range(d)]
    mesh = np.meshgrid(*grids, indexing='ij')
    pts = np.stack([g.ravel() for g in mesh], axis=1)
    mask = np.all(pts @ U.T <= bs[None, :], axis=1)
    return [tuple(p) for p in pts[mask]]

def check_idp_2(U, b):
    S = enumerate_lattice_points(U, b, scale=1)
    if S is None or len(S) > 400: return None, 0, 0
    T2 = enumerate_lattice_points(U, b, scale=2)
    if T2 is None: return None, len(S), 0
    S_set = set(S)
    d = U.shape[1]
    sums = set()
    nS = len(S)
    for i in range(nS):
        p = S[i]
        for j in range(i, nS):
            q = S[j]
            sums.add(tuple(p[k] + q[k] for k in range(d)))
    missing = [x for x in T2 if x not in sums]
    return missing, len(S), len(T2)

U_reeve = np.array([[0,0,-1],[-2,0,1],[0,-2,1],[2,2,-1]], dtype=np.int64)
b_reeve = np.array([0, 0, 0, 2], dtype=np.int64)
miss, nS, nT2 = check_idp_2(U_reeve, b_reeve)
print(f"POSITIVE CONTROL Reeve(r=2): |P|={nS}, |2P|={nT2}, missing in 2P\\(P+P) = {miss}")
assert (1, 1, 1) in miss, "Reeve control failed!"

def fan_Pn(d):
    rays = [ [1 if j==i else 0 for j in range(d)] for i in range(d) ] + [[-1]*d]
    cones = [tuple(c) for c in combinations(range(d+1), d)]
    return SmoothFan(d, rays, cones)

def fan_twisted_bundle(d, twists):
    rays = [[1 if j==i else 0 for j in range(d)] for i in range(d-1)]
    rays.append([-1]*(d-1) + [twists[0]])
    rays.append([0]*(d-1) + [1])
    rays.append([0]*(d-1) + [-1])
    cones = []
    for base in combinations(range(d), d-1):
        cones.append(base + (d,))
        cones.append(base + (d+1,))
    return SmoothFan(d, rays, cones)

rng = random.Random(2026)
t0 = time.time()
for d, n_blow_range, n_trials in [(3, (4, 10), 250), (4, (2, 7), 200), (5, (1, 5), 120)]:
    checked = 0; flips_done = 0; max_facets = 0; min_pts = 999999
    for trial in range(n_trials):
        if trial % 2 == 0:
            F = fan_Pn(d)
        else:
            tw = rng.choice([0, 1, 2, 3, 4, 5, -2, -3])
            F = fan_twisted_bundle(d, [tw])
        nb = rng.randint(*n_blow_range)
        for _ in range(nb):
            cn = rng.choice(F.cones)
            k = rng.randint(2, d)
            face = tuple(sorted(rng.sample(cn, k)))
            F = F.star_subdivide(face)
            if rng.random() < 0.7:
                F2 = F.try_flop_or_flip(rng)
                if F2 is not None:
                    F = F2; flips_done += 1
        for _ in range(2):
            b = F.find_minimal_ample_b(rng)
            if b is None: continue
            U = np.array(F.rays, dtype=np.int64)
            miss, nS, nT2 = check_idp_2(U, b)
            if miss is None: continue
            checked += 1
            if len(F.rays) > max_facets: max_facets = len(F.rays)
            if nS < min_pts: min_pts = nS
            if len(miss) > 0:
                print(f"!!! BREAKTHROUGH COUNTEREXAMPLE TO ODA'S CONJECTURE (#164) IN d={d} !!!")
                print(f"  facets={len(F.rays)}, |P|={nS}, |2P|={nT2}, missing={miss[:10]}")
                print(f"  rays={F.rays}")
                print(f"  b={b.tolist()}")
                raise SystemExit(0)
    print(f"d={d}: checked {checked} smooth minimal-ample polytopes (flips={flips_done}, max_facets={max_facets}, min|P|={min_pts}, {time.time()-t0:.1f}s)", flush=True)
