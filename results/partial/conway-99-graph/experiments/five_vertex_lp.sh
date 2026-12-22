python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations
from scipy.optimize import linprog


def canon(n, edges):
    best = None
    adj = [[0]*n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = 1
    for p in permutations(range(n)):
        mask = 0
        bit = 0
        for i in range(n):
            for j in range(i+1, n):
                if adj[p[i]][p[j]]:
                    mask |= (1 << bit)
                bit += 1
        if best is None or mask < best:
            best = mask
    return best

def has_forbidden(n, adj):
    for u in range(n):
        for v in range(u+1, n):
            cn = sum(adj[u][w] and adj[v][w] for w in range(n) if w != u and w != v)
            if adj[u][v] and cn >= 2:
                return True
            if (not adj[u][v]) and cn >= 3:
                return True
    return False

def mask_to_adj(n, mask):
    adj = [[0]*n for _ in range(n)]
    bit = 0
    for i in range(n):
        for j in range(i+1, n):
            if (mask >> bit) & 1:
                adj[i][j] = adj[j][i] = 1
            bit += 1
    return adj

seen5 = {}
for mask in range(1 << 10):
    adj = mask_to_adj(5, mask)
    if has_forbidden(5, adj):
        continue
    edges = [(i,j) for i in range(5) for j in range(i+1,5) if adj[i][j]]
    c = canon(5, edges)
    if c not in seen5:
        seen5[c] = (len(edges), adj)

graphs5 = sorted(seen5.items(), key=lambda kv: (kv[1][0], kv[0]))
print(f"Total valid (diamond-free, K_{{2,3}}-free) 5-vertex induced graphs: {len(graphs5)}")

seen4 = {}
for mask in range(1 << 6):
    adj = mask_to_adj(4, mask)
    if has_forbidden(4, adj):
        continue
    edges = [(i,j) for i in range(4) for j in range(i+1,4) if adj[i][j]]
    c = canon(4, edges)
    if c not in seen4:
        seen4[c] = (len(edges), adj)
graphs4 = sorted(seen4.items(), key=lambda kv: (kv[1][0], kv[0]))
print(f"Total valid 4-vertex induced graphs: {len(graphs4)}")

exact4_by_sig = {
    (0, (0,0,0,0)): 1477476,
    (1, (0,0,1,1)): 1501038,
    (2, (0,1,1,2)): 507276,
    (2, (1,1,1,1)): 135135,
    (3, (1,1,2,2)): 91476,
    (3, (0,2,2,2)): 13860,
    (3, (1,1,1,3)): 27720,
    (4, (1,2,2,3)): 8316,
    (4, (2,2,2,2)): 2079,
}
vec4 = []
for c, (ne, adj) in graphs4:
    sig = (ne, tuple(sorted(sum(row) for row in adj)))
    vec4.append(exact4_by_sig[sig])
    print(f"  G4 sig={sig}: count={exact4_by_sig[sig]}")

M4 = np.zeros((len(graphs4), len(graphs5)), dtype=float)
g4_idx = {c: i for i, (c, _) in enumerate(graphs4)}
for j, (c5, (ne5, adj5)) in enumerate(graphs5):
    for sub in combinations(range(5), 4):
        edges = [(a, b) for a in range(4) for b in range(a+1, 4) if adj5[sub[a]][sub[b]]]
        c4 = canon(4, edges)
        M4[g4_idx[c4], j] += 1.0

rhs4 = 95.0 * np.array(vec4, dtype=float)

extra_rows = []
extra_rhs = []

for i4, (c4, (ne4, adj4)) in enumerate(graphs4):
    N4 = vec4[i4]
    degs4 = [sum(row) for row in adj4]
    for d in set(degs4):
        cnt_d = sum(1 for x in degs4 if x == d)
        row = np.zeros(len(graphs5))
        for j, (c5, (_, adj5)) in enumerate(graphs5):
            for sub in combinations(range(5), 4):
                edges = [(a, b) for a in range(4) for b in range(a+1, 4) if adj5[sub[a]][sub[b]]]
                if canon(4, edges) == c4:
                    x = (set(range(5)) - set(sub)).pop()
                    for a in sub:
                        da = sum(adj5[a][b] for b in sub)
                        if da == d and adj5[x][a]:
                            row[j] += 1.0
        extra_rows.append(row)
        extra_rhs.append(N4 * cnt_d * (14 - d))

    pair_types = {}
    for a in range(4):
        for b in range(a+1, 4):
            cn = sum(adj4[a][w] and adj4[b][w] for w in range(4) if w != a and w != b)
            pt = (adj4[a][b], tuple(sorted((degs4[a], degs4[b]))), cn)
            pair_types[pt] = pair_types.get(pt, 0) + 1
    for pt, cnt_pt in pair_types.items():
        e_ab, _, cn_ab = pt
        target_cn = (1 if e_ab else 2) - cn_ab
        row = np.zeros(len(graphs5))
        for j, (c5, (_, adj5)) in enumerate(graphs5):
            for sub in combinations(range(5), 4):
                edges = [(a, b) for a in range(4) for b in range(a+1, 4) if adj5[sub[a]][sub[b]]]
                if canon(4, edges) == c4:
                    x = (set(range(5)) - set(sub)).pop()
                    for a, b in combinations(sub, 2):
                        da = sum(adj5[a][w] for w in sub)
                        db = sum(adj5[b][w] for w in sub)
                        cn = sum(adj5[a][w] and adj5[b][w] for w in sub if w != a and w != b)
                        if (adj5[a][b], tuple(sorted((da, db))), cn) == pt:
                            if adj5[x][a] and adj5[x][b]:
                                row[j] += 1.0
        extra_rows.append(row)
        extra_rhs.append(N4 * cnt_pt * target_cn)

A_eq = np.vstack([M4, np.array(extra_rows)])
b_eq = np.concatenate([rhs4, np.array(extra_rhs)])
U, s, Vt = np.linalg.svd(A_eq, full_matrices=True)
rank = np.sum(s > 1e-7)
print(f"\n5-vertex count variables: {len(graphs5)}, exact linear equations rank: {rank}, free degrees of freedom: {len(graphs5) - rank}")

res_feas = linprog(np.zeros(len(graphs5)), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
print("LP feasibility of 5-vertex counts:", res_feas.success, res_feas.message)
if res_feas.success:
    for j, (c5, (ne5, adj5)) in enumerate(graphs5):
        degs = tuple(sorted(sum(r) for r in adj5))
        c_min = np.zeros(len(graphs5)); c_min[j] = 1.0
        rmin = linprog(c_min, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
        rmax = linprog(-c_min, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
        print(f"  G5 #{j:2d} (e={ne5}, degs={degs}): [{rmin.fun:10.1f}, {-rmax.fun:10.1f}]")
EOF
