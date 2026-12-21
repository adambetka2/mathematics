import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from itertools import combinations
import random, time

# Standalone fast smooth fan + Cayley pair/triple + k=2,3 IDP hunter for #164 Oda's Conjecture
# Focusing on:
#   1. Smooth resolutions of 4D non-IDP empty simplices (determinant q, weights (1, a, b, c)) -> d=4 single & d=5 Cayley!
#   2. High-twist mixed-sign Bott towers in d=4, 5 + iterated blowups + smooth bistellar flips!
#   3. Checking BOTH k=2 (P0+P1) AND k=3 (P0+P1+P2 and 3P) holes!

class SmoothFan:
    def __init__(self, d, rays, cones):
        self.d = d
        self.rays = [np.array(r, dtype=np.int64) for r in rays]
        self.cones = [tuple(sorted(c)) for c in cones]
    def verify_smooth(self):
        for c in self.cones:
            M = np.array([self.rays[i] for i in c], dtype=np.int64)
            if abs(int(round(np.linalg.det(M)))) != 1: return False
        return True
    def wall_relations(self):
        wall_map = {}
        for ci, c in enumerate(self.cones):
            for k in range(self.d):
                wall_map.setdefault(c[:k] + c[k+1:], []).append((ci, c[k]))
        rels = []
        for w, inc in wall_map.items():
            if len(inc) != 2: return None
            (_, a), (_, c) = inc
            B = np.array([self.rays[a]] + [self.rays[k] for k in w], dtype=np.float64).T
            sol = np.linalg.solve(B, -self.rays[c].astype(np.float64))
            isol = np.round(sol).astype(np.int64)
            check = isol[0]*self.rays[a] + self.rays[c] + sum(isol[j+1]*self.rays[w[j]] for j in range(self.d-1))
            if not np.all(check == 0) or isol[0] != 1: return None
            rel = {a: 1, c: 1}
            for j, k in enumerate(w):
                if isol[j+1] != 0: rel[k] = int(isol[j+1])
            rels.append((w, a, c, rel))
        return rels
    def star_subdivide(self, face_rays):
        face_set = set(face_rays)
        new_u = sum(self.rays[i] for i in face_rays)
        new_idx = len(self.rays)
        new_rays = list(self.rays) + [new_u]
        new_cones = []
        for c in self.cones:
            if face_set.issubset(c):
                for r in face_rays:
                    new_cones.append(tuple(sorted([x for x in c if x != r] + [new_idx])))
            else:
                new_cones.append(c)
        return SmoothFan(self.d, new_rays, new_cones)
    def try_flip(self, rng):
        rels = self.wall_relations()
        if not rels: return None
        rng.shuffle(rels)
        for (w, a, c, rel) in rels:
            pos = [k for k, v in rel.items() if v == 1]
            neg = [k for k, v in rel.items() if v == -1]
            if len(pos) + len(neg) != len(rel) or len(neg) < 2: continue
            neg_set, pos_set = set(neg), set(pos)
            star_neg = [cn for cn in self.cones if neg_set.issubset(cn)]
            extras = {}; ok = True
            for cn in star_neg:
                rem = set(cn) - neg_set
                in_pos = rem & pos_set
                if len(in_pos) != len(pos) - 1: ok = False; break
                extra = tuple(sorted(rem - pos_set))
                extras.setdefault(extra, set()).add(next(iter(pos_set - in_pos)))
            if not ok or not extras or not all(len(v) == len(pos) for v in extras.values()): continue
            new_cones = [cn for cn in self.cones if not neg_set.issubset(cn)]
            for extra in extras:
                for q in neg:
                    new_cones.append(tuple(sorted(list(pos_set) + [x for x in neg if x != q] + list(extra))))
            nf = SmoothFan(self.d, self.rays, new_cones)
            if nf.verify_smooth(): return nf
        return None

def bott_tower_fan(d, C_mat):
    # Bott tower of dimension d: rays u_0..u_{d-1} = e_0..e_{d-1},
    # and v_i = -e_i + sum_{j > i} C_mat[i][j] * e_j for i = 0..d-1!
    # Cones: all 2^d choices of picking either u_i or v_i for each i!
    # Check det: upper triangular with +/-1 on diagonal => ALWAYS |det| == 1 (100% SMOOTH & PROJECTIVE)!!
    rays = []
    for i in range(d):
        e = [0]*d; e[i] = 1; rays.append(e)
    for i in range(d):
        v = [0]*d; v[i] = -1
        for j in range(i+1, d): v[j] = C_mat[i][j]
        rays.append(v)
    cones = []
    for mask in range(1 << d):
        cones.append(tuple(sorted(i if ((mask >> i) & 1) == 0 else (d + i) for i in range(d))))
    return SmoothFan(d, rays, cones)

def find_extreme_bs(F, k_samples=10, rng=None):
    rels = F.wall_relations()
    if not rels: return []
    m = len(F.rays); c0 = set(F.cones[0])
    free = [i for i in range(m) if i not in c0]
    fmap = {i: idx for idx, i in enumerate(free)}
    nf = len(free)
    A = np.zeros((len(rels), nf))
    for ri, (_, _, _, rel) in enumerate(rels):
        for k, coeff in rel.items():
            if k in fmap: A[ri, fmap[k]] = coeff
    bs = []; seen = set()
    for s in range(k_samples):
        if s == 0: c_obj = np.sum(A, axis=0)
        else:
            w_sub = rng.sample(range(len(rels)), max(1, len(rels)//3))
            c_obj = 0.02 * np.sum(A, axis=0)
            for ri in w_sub: c_obj += A[ri] * rng.uniform(0.5, 3.0)
        res = milp(c=c_obj, integrality=np.ones(nf), bounds=Bounds(lb=-80, ub=80),
                   constraints=LinearConstraint(A, lb=np.ones(len(rels)), ub=np.full(len(rels), np.inf)))
        if not res.success: continue
        b = np.zeros(m, dtype=np.int64)
        for i, idx in fmap.items(): b[i] = int(round(res.x[idx]))
        if any(sum(coeff * b[k] for k, coeff in rel.items()) < 1 for _, _, _, rel in rels): continue
        bt = tuple(b.tolist())
        if bt not in seen: seen.add(bt); bs.append(b)
    return bs

def enum_pts(U, b, max_box=250000):
    m, d = U.shape
    lo = np.zeros(d, dtype=np.int64); hi = np.zeros(d, dtype=np.int64)
    for k in range(d):
        e = np.zeros(d); e[k] = 1.0
        r1 = linprog(e, A_ub=U, b_ub=b, bounds=(None, None))
        r2 = linprog(-e, A_ub=U, b_ub=b, bounds=(None, None))
        if not r1.success or not r2.success: return None
        lo[k] = int(np.floor(r1.fun - 1e-6))
        hi[k] = int(np.ceil(-r2.fun + 1e-6))
    vol = 1
    for k in range(d): vol *= max(0, hi[k] - lo[k] + 1)
    if vol > max_box: return None
    grids = [np.arange(lo[k], hi[k]+1, dtype=np.int64) for k in range(d)]
    mesh = np.meshgrid(*grids, indexing='ij')
    pts = np.stack([g.ravel() for g in mesh], axis=1)
    mask = np.all(pts @ U.T <= b[None, :], axis=1)
    return pts[mask]

def check_sum_idp(U, b_list, max_pts=250):
    Ss = []
    for b in b_list:
        S = enum_pts(U, b)
        if S is None or len(S) > max_pts: return None
        Ss.append([tuple(p) for p in S])
    T = enum_pts(U, sum(b_list))
    if T is None: return None
    d = U.shape[1]
    cur = set(Ss[0])
    for S in Ss[1:]:
        nxt = set()
        for p in cur:
            for q in S:
                nxt.add(tuple(p[k] + q[k] for k in range(d)))
        cur = nxt
    missing = [tuple(x) for x in T if tuple(x) not in cur]
    return missing

rng = random.Random(999)
t0 = time.time()

# 1. Twisted Bott towers + blowups + flips in d = 4 (Cayley pairs -> d=5, triples -> d=6!) and d = 5!
for d, n_fans, nb_range in [(4, 80, (1, 5)), (5, 50, (1, 3))]:
    checked2 = 0; checked3 = 0; flips = 0
    for fi in range(n_fans):
        C_mat = [[0]*d for _ in range(d)]
        for i in range(d):
            for j in range(i+1, d):
                C_mat[i][j] = rng.choice([-3, -2, -1, 0, 1, 2, 3])
        F = bott_tower_fan(d, C_mat)
        for _ in range(rng.randint(*nb_range)):
            cn = rng.choice(F.cones)
            face = tuple(sorted(rng.sample(cn, rng.randint(2, d))))
            F = F.star_subdivide(face)
            for _ in range(2):
                F2 = F.try_flip(rng)
                if F2 is not None: F = F2; flips += 1
        bs = find_extreme_bs(F, k_samples=7, rng=rng)
        if not bs: continue
        U = np.array(F.rays, dtype=np.int64)
        # Check pairs (Cayley in d+1)
        for i in range(len(bs)):
            for j in range(i, len(bs)):
                m2 = check_sum_idp(U, [bs[i], bs[j]], max_pts=220)
                if m2 is None: continue
                checked2 += 1
                if m2:
                    print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (Bott-flip Cayley d={d+1}) !!!")
                    print(f"  missing={m2[:5]}, rays={F.rays}, b0={bs[i].tolist()}, b1={bs[j].tolist()}")
                    raise SystemExit(0)
        # Check 3P and triples (Cayley in d+2) on smallest bs
        if len(bs) >= 2:
            m3 = check_sum_idp(U, [bs[0], bs[0], bs[0]], max_pts=80)
            if m3 is not None:
                checked3 += 1
                if m3:
                    print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (3P in d={d}) !!!")
                    print(f"  missing={m3[:5]}, rays={F.rays}, b0={bs[0].tolist()}")
                    raise SystemExit(0)
            if len(bs) >= 3:
                m3b = check_sum_idp(U, [bs[0], bs[1], bs[2]], max_pts=80)
                if m3b is not None:
                    checked3 += 1
                    if m3b:
                        print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (Cayley triple d={d+2}) !!!")
                        print(f"  missing={m3b[:5]}, rays={F.rays}, bs={[bs[0].tolist(), bs[1].tolist(), bs[2].tolist()]}")
                        raise SystemExit(0)
    print(f"Bott+blowup+flip d={d}: checked2={checked2}, checked3={checked3}, flips={flips} ({time.time()-t0:.1f}s)", flush=True)
