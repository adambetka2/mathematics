# Step 2531: Run small-twist Bott+blowup+flip Oda #164 hunt in d=4,5,6
python3 - <<'EOF'
# Test smooth resolutions of 4D non-IDP empty simplices + Bott towers with small twists {-1,0,1,2} in d=4,5!
import numpy as np
from itertools import combinations
import random, time, sys
sys.path.insert(0, '.scratch/oda164')
from oda_deep_456 import SmoothFan, bott_tower_fan, find_extreme_bs
from oda_slice_45 import enum_pts_unimodular

rng = random.Random(31415)
t0 = time.time()
for d, n_fans, nb_range, tws in [(4, 150, (1, 4), [-1, 0, 1, 2]), (5, 100, (1, 3), [-1, 0, 1])]:
    checked2 = 0; checked3 = 0; flips = 0
    for fi in range(n_fans):
        C_mat = [[0]*d for _ in range(d)]
        for i in range(d):
            for j in range(i+1, d):
                C_mat[i][j] = rng.choice(tws)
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
            S = enum_pts_unimodular(F, b, max_pts=250)
            if S is not None: Ss.append((b, S))
        for i in range(len(Ss)):
            for j in range(i, len(Ss)):
                b0, S0 = Ss[i]; b1, S1 = Ss[j]
                if len(S0) * len(S1) > 60000: continue
                T = enum_pts_unimodular(F, b0 + b1, max_pts=4000)
                if T is None: continue
                checked2 += 1
                sums = {tuple(p[k]+q[k] for k in range(d)) for p in S0 for q in S1}
                miss = [x for x in T if x not in sums]
                if miss:
                    print(f"!!! BREAKTHROUGH ODA #164 (d={d+1} Cayley) !!!")
                    print(f"  missing={miss[:5]}, rays={[r.tolist() for r in F.rays]}, b0={b0.tolist()}, b1={b1.tolist()}")
                    raise SystemExit(0)
        if Ss:
            b0, S0 = min(Ss, key=lambda x: len(x[1]))
            if len(S0) <= 50:
                T3 = enum_pts_unimodular(F, 3*b0, max_pts=4000)
                if T3 is not None:
                    checked3 += 1
                    s2 = {tuple(p[k]+q[k] for k in range(d)) for p in S0 for q in S0}
                    s3 = {tuple(p[k]+q[k] for k in range(d)) for p in s2 for q in S0}
                    miss3 = [x for x in T3 if x not in s3]
                    if miss3:
                        print(f"!!! BREAKTHROUGH ODA #164 (3P in d={d}) !!!")
                        raise SystemExit(0)
    print(f"Small-twist Bott+blowup+flip d={d}: checked2={checked2}, checked3={checked3}, flips={flips} ({time.time()-t0:.1f}s)", flush=True)
EOF
