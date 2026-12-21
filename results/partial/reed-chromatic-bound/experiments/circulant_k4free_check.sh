# Step 2349: Test K_4-free circulants against Reed #408 bound delta - alpha > n/3
python3 - <<'EOF'
import numpy as np
from math import ceil

# === TEST REED'S CONJECTURE (#408) FOR alpha(G) = 3 (K_4-FREE COMPLEMENT H = G^c)! ===
# Recall: If H is K_4-free on n vertices with minimum degree delta(H) and independence number alpha(H),
# then G = H^c has:
#   alpha(G) <= 3  =>  chi(G) >= ceil(n / 3)
#   Delta(G) = n - 1 - delta(H),  omega(G) = alpha(H)
#   Reed bound = ceil((Delta(G) + 1 + omega(G)) / 2) = ceil((n - (delta(H) - alpha(H))) / 2)!
# If delta(H) - alpha(H) > n / 3 (specifically ceil((n - delta(H) + alpha(H))/2) < ceil(n/3)),
# then G = H^c is an INSTANT 100% UNCONDITIONAL COUNTEREXAMPLE TO REED'S CONJECTURE #408!!
#
# Wait: ALSO check the exact Szemeredi / Fox-Loh-Zhao / Balogh-Lenz upper bound on e(H) for K_4-free H!
# Let's test ALL circulant K_4-free graphs on n = 10..40 AND check if any achieves delta(H) - alpha(H) > n/3!!

def is_k4_free_circ(n, S_set):
    # Check if there exist a, b, c in S_set with 0, a, b, c forming K_4!
    # i.e. a, b, c distinct in S_set with (b-a)%n in S_set, (c-a)%n in S_set, (c-b)%n in S_set!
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
    # Max independent set in circulant(n, S_set) containing 0 (by vertex-transitivity!)
    adj = [0] * n
    for u in range(n):
        for s in S_set:
            adj[u] |= (1 << ((u + s) % n))
    # Branch and bound starting with 0 included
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

# Search maximal K_4-free circulants on n = 11..35 (via fast randomized greedy + local swaps)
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
        # Only compute alpha if d > n / 3
        if d <= n // 3: continue
        al = exact_alpha_circ(n, S)
        # Reed gap: ceil(n/3) - ceil((n - d + al)/2)
        reed = ceil((n - d + al) / 2)
        lb = ceil(n / 3)
        score = d - al - n / 3.0
        if score > best_n[0]:
            best_n = (score, d, al, sorted(x for x in S if x <= n // 2))
        if lb > reed:
            print(f"BOOM!! COUNTEREXAMPLE TO REED #408!! n={n} d={d} alpha={al} lb={lb} > reed={reed} S={sorted(S)}")
    print(f"n={n:2d}: best (d - alpha - n/3) = {best_n[0]:+.4f} (d={best_n[1]:2d}, alpha={best_n[2]:2d}, ceil(n/3)={ceil(n/3)}, reed={ceil((n-best_n[1]+best_n[2])/2)})")
EOF
