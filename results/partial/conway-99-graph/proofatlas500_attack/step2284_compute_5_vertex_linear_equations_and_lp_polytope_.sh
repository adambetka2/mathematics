# Step 2284: Compute 5-vertex linear equations and LP polytope for Conway-99
python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations
from scipy.optimize import linprog

# === 5-VERTEX EXACT SUBGRAPH COUNTS & FLAG ALGEBRA SDP FOR srg(99, 14, 1, 2) ===
# Wait: FIRST let's enumerate ALL non-isomorphic graphs on 5 vertices that are (K4, diamond)-free!
# Even better: also check if any 5-vertex graph violates lam=1 or mu=2 directly!
#   - Any edge in >= 2 triangles -> forbidden (contains diamond K4-e).
#   - Any non-edge with >= 3 common neighbors -> FORBIDDEN (contains K_{2,3}!! Wait: mu = 2 means NO K_{2,3} subgraph AT ALL!!)
# WHOA!! NO K_{2,3} SUBGRAPH (not even non-induced)!! Because two non-adjacent vertices have ONLY 2 common neighbors!!

def canon(n, edges):
    # canonical bitmask over all permutations of n vertices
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
    # Check diamond (two triangles sharing an edge): adj pair (u,v) with >=2 common neighbors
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

# Enumerate all valid 5-vertex induced graphs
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

# Enumerate all 11 4-vertex graphs (9 valid)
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

# Map our exact 4-vertex counts of srg(99, 14, 1, 2) to graphs4!
# Identify each 4-vertex graph by (edges, deg_seq)
exact4_by_sig = {
    (0, (0,0,0,0)): 1477476,  # I4
    (1, (0,0,1,1)): 1501038,  # K2+2K1
    (2, (0,1,1,2)): 507276,   # P3+K1
    (2, (1,1,1,1)): 135135,   # 2K2
    (3, (1,1,2,2)): 91476,    # P4
    (3, (0,2,2,2)): 13860,    # K3+K1
    (3, (1,1,1,3)): 27720,    # Claw
    (4, (1,2,2,3)): 8316,     # Paw
    (4, (2,2,2,2)): 2079,     # C4
}
vec4 = []
for c, (ne, adj) in graphs4:
    sig = (ne, tuple(sorted(sum(row) for row in adj)))
    vec4.append(exact4_by_sig[sig])
    print(f"  G4 sig={sig}: count={exact4_by_sig[sig]}")

# Build linear constraint matrix M (9 x len(graphs5)):
# Each 5-vertex subgraph contains 5 induced 4-vertex subgraphs -> sum_j M[i,j] * N_j = (99 - 4) * N4_i = 95 * N4_i!
M4 = np.zeros((len(graphs4), len(graphs5)), dtype=float)
g4_idx = {c: i for i, (c, _) in enumerate(graphs4)}
for j, (c5, (ne5, adj5)) in enumerate(graphs5):
    for sub in combinations(range(5), 4):
        edges = [(a, b) for a in range(4) for b in range(a+1, 4) if adj5[sub[a]][sub[b]]]
        c4 = canon(4, edges)
        M4[g4_idx[c4], j] += 1.0

rhs4 = 95.0 * np.array(vec4, dtype=float)

# WAIT A SECOND!! THERE ARE **MANY MORE** EXACT LINEAR EQUATIONS ON 5-VERTEX COUNTS FROM srg(99, 14, 1, 2)!!
# For EVERY 4-vertex induced graph H4, AND EVERY PAIR (u, v) in H4:
#   - Count of vertices x outside H4 adjacent to u = 14 - deg_{H4}(u)!
#   - Count of vertices x outside H4 adjacent to BOTH u and v = (1 if u~v else 2) - common_{H4}(u, v)!
#   - Count of vertices x outside H4 adjacent to ALL THREE of a triangle {u,v,w} = 0 (already automatic since no diamond)
#   - Count of vertices x outside H4 adjacent to ALL THREE of a P3 {u~v~w} = 0 (already automatic since no diamond)
#   Let's collect ALL these exact linear identities on 5-vertex counts N_j!!
extra_rows = []
extra_rhs = []

# For each 4-vertex graph H4, pick every vertex orbit (degree constraint) and pair orbit (common-neighbor constraint):
for i4, (c4, (ne4, adj4)) in enumerate(graphs4):
    N4 = vec4[i4]
    # Sum over all labeled embeddings of H4 in G (divide by |Aut(H4)| to normalize to unlabeled 4-sets,
    # wait: even cleaner, sum over all ordered 4-tuples inducing H4, or sum over all unlabeled H4 copies!).
    # Wait: for each 5-vertex graph H5 and each 4-subset S of H5 isomorphic to H4,
    # look at the 5th vertex x not in S:
    # Let f(S, x) be a symmetry-invariant function of the attachment pattern of x to S!
    # 1. Sum_{u in S} [x ~ u]: across all 95 vertices x not in S, sum_x sum_{u in S} [x~u] = sum_{u in S} (14 - deg_S(u)) = 56 - 2*ne4!
    #    (wait: that's already implied by edge counts in 4-sets -> check!)
    # 2. For EACH vertex degree d in S: sum_{u in S, deg_S(u)=d} [x ~ u] -> sum_x = (#{u in S: deg=d}) * (14 - d)!
    degs4 = [sum(row) for row in adj4]
    for d in set(degs4):
        cnt_d = sum(1 for x in degs4 if x == d)
        row = np.zeros(len(graphs5))
        for j, (c5, (_, adj5)) in enumerate(graphs5):
            for sub in combinations(range(5), 4):
                edges = [(a, b) for a in range(4) for b in range(a+1, 4) if adj5[sub[a]][sub[b]]]
                if canon(4, edges) == c4:
                    x = (set(range(5)) - set(sub)).pop()
                    # vertices in sub with degree d inside sub
                    for a in sub:
                        da = sum(adj5[a][b] for b in sub)
                        if da == d and adj5[x][a]:
                            row[j] += 1.0
        extra_rows.append(row)
        extra_rhs.append(N4 * cnt_d * (14 - d))

    # 3. For EACH unordered pair type in S characterized by (adj(u,v), {deg_S(u), deg_S(v)}, common_S(u,v)):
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
# Compute rank and nullspace dimension!
U, s, Vt = np.linalg.svd(A_eq, full_matrices=True)
rank = np.sum(s > 1e-7)
print(f"\n5-vertex count variables: {len(graphs5)}, exact linear equations rank: {rank}, free degrees of freedom: {len(graphs5) - rank}")

# Check LP feasibility & exact ranges of every 5-vertex subgraph count (e.g. C5, bull, house, etc.)!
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
