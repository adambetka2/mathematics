python3 - <<'EOF'
import numpy as np
from math import ceil


def is_k4_free_circ(n, S_set):
    S = sorted(S_set)
    for i, a in enumerate(S):
        for j in range(i+1, len(S)):
            b = S[j]
            if (b - a) % n not in S_set: continue
            for k in range(j+1, len(S)):
                c = S[k]
                if (c - a) % n in S_set and (c - b) % n in S_set:
                    return False
    return True

def exact_alpha_circ(n, S_set):
    adj = [0] * n
    for u in range(n):
        for s in S_set:
            adj[u] |= (1 << ((u + s) % n))
    all_mask = (1 << n) - 1
    cand = all_mask & ~adj[0] & ~1
    best = [1]
    def bt(cur_sz, cands):
        if cur_sz + cands.bit_count() <= best[0]: return
        if cands == 0:
            if cur_sz > best[0]: best[0] = cur_sz
            return
        lb = cands & -cands
        v = lb.bit_length() - 1
        rest = cands ^ lb
        bt(cur_sz + 1, rest & ~adj[v])
        bt(cur_sz, rest)
    bt(1, cand)
    return best[0]

import random
rng = random.Random(42)
best_margin = -1e9
for n in [13, 16, 19, 22, 25, 28, 31, 34, 37]:
    half = list(range(1, n // 2 + 1))
    best_n = (-999, 0, 0, [])
    for tr in range(400):
        rng.shuffle(half)
        S = set()
        for x in half:
            cand = S | {x, n - x}
            if is_k4_free_circ(n, cand):
                S = cand
        d = len(S)
        if d <= n // 3: continue
        al = exact_alpha_circ(n, S)
        reed = ceil((n - d + al) / 2)
        lb = ceil(n / 3)
        score = d - al - n / 3.0
        if score > best_n[0]:
            best_n = (score, d, al, sorted(x for x in S if x <= n // 2))
        if lb > reed:
            print(f"BOOM!! COUNTEREXAMPLE TO REED #408!! n={n} d={d} alpha={al} lb={lb} > reed={reed} S={sorted(S)}")
    print(f"n={n:2d}: best (d - alpha - n/3) = {best_n[0]:+.4f} (d={best_n[1]:2d}, alpha={best_n[2]:2d}, ceil(n/3)={ceil(n/3)}, reed={ceil((n-best_n[1]+best_n[2])/2)})")
EOF
