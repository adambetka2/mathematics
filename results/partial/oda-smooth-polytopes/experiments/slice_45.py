import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from itertools import combinations
import random, time
import sys
sys.path.insert(0, '.scratch/oda164')
from dimensions_456 import SmoothFan, bott_tower_fan, find_extreme_bs

def enum_pts_unimodular(F, b, max_pts=400):
    U = np.array(F.rays, dtype=np.int64)
    d = F.d
    c0 = F.cones[0]
    R0 = np.array([F.rays[i] for i in c0], dtype=np.int64)
    R0_inv = np.round(np.linalg.inv(R0.astype(np.float64))).astype(np.int64)
    assert np.all(R0 @ R0_inv == np.eye(d, dtype=np.int64))
    b_c0 = np.array([b[i] for i in c0], dtype=np.int64)
    U_y = -(U @ R0_inv)
    b_y = b - U @ (R0_inv @ b_c0)
    pts = []
    hi = np.zeros(d, dtype=np.int64)
    for k in range(d):
        e = np.zeros(d); e[k] = -1.0
        r = linprog(e, A_ub=U_y, b_ub=b_y, bounds=(0, None))
        if not r.success: return None
        hi[k] = int(np.ceil(-r.fun + 1e-6))
    m = U_y.shape[0]
    min_rem = np.zeros((d + 1, m), dtype=np.int64)
    for k in range(d - 1, -1, -1):
        min_rem[k] = min_rem[k + 1] + np.minimum(U_y[:, k], 0) * hi[k]

    cur_y = np.zeros(d, dtype=np.int64)
    aborted = False
    def dfs(k, rem_b):
        nonlocal aborted
        if aborted: return
        if k == d:
            if np.all(rem_b >= 0):
                pts.append(tuple(cur_y.tolist()))
                if len(pts) > max_pts: aborted = True
            return
        slack = rem_b - min_rem[k + 1]
        col = U_y[:, k]
        lo_k = 0; hi_k = int(hi[k])
        for r in range(m):
            a = col[r]; s = slack[r]
            if a > 0:
                if s < 0: return
                ub = s // a
                if ub < hi_k: hi_k = int(ub)
            elif a < 0:
                if s < 0:
                    lb = (-s + (-a) - 1) // (-a)
                    if lb > lo_k: lo_k = int(lb)
            else:
                if s < 0: return
        if lo_k > hi_k: return
        for val in range(lo_k, hi_k + 1):
            cur_y[k] = val
            dfs(k + 1, rem_b - col * val)
            if aborted: return

    dfs(0, b_y.copy())
    if aborted: return None
    return pts

rng = random.Random(2027)
t0 = time.time()
for d, n_fans, nb_range in [(4, 150, (1, 5)), (5, 100, (1, 4))]:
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
        bs = find_extreme_bs(F, k_samples=6, rng=rng)
        if not bs: continue
        Ss = []
        for b in bs:
            S = enum_pts_unimodular(F, b, max_pts=300)
            if S is not None: Ss.append((b, S))
        for i in range(len(Ss)):
            for j in range(i, len(Ss)):
                b0, S0 = Ss[i]; b1, S1 = Ss[j]
                if len(S0) * len(S1) > 80000: continue
                T = enum_pts_unimodular(F, b0 + b1, max_pts=5000)
                if T is None: continue
                checked2 += 1
                sums = set()
                for p in S0:
                    for q in S1:
                        sums.add(tuple(p[k] + q[k] for k in range(d)))
                miss = [x for x in T if x not in sums]
                if miss:
                    print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (Bott-flip Cayley d={d+1}) !!!")
                    print(f"  |S0|={len(S0)}, |S1|={len(S1)}, |T|={len(T)}, missing={miss[:5]}")
                    print(f"  rays={[r.tolist() for r in F.rays]}")
                    print(f"  b0={b0.tolist()}, b1={b1.tolist()}")
                    raise SystemExit(0)
        if Ss:
            b0, S0 = min(Ss, key=lambda x: len(x[1]))
            if len(S0) <= 60:
                T3 = enum_pts_unimodular(F, 3*b0, max_pts=5000)
                if T3 is not None:
                    checked3 += 1
                    s2 = {tuple(p[k]+q[k] for k in range(d)) for p in S0 for q in S0}
                    s3 = {tuple(p[k]+q[k] for k in range(d)) for p in s2 for q in S0}
                    miss3 = [x for x in T3 if x not in s3]
                    if miss3:
                        print(f"!!! BREAKTHROUGH ODA #164 COUNTEREXAMPLE (3P in d={d}) !!!")
                        print(f"  missing={miss3[:5]}, rays={[r.tolist() for r in F.rays]}, b0={b0.tolist()}")
                        raise SystemExit(0)
    print(f"Unimodular Bott+blowup+flip d={d}: checked2={checked2}, checked3={checked3}, flips={flips} ({time.time()-t0:.1f}s)", flush=True)
