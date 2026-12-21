# Step 2286: Positive-control verified 5-vertex LP for K3xK3 and Conway-99
python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations
from scipy.optimize import linprog

# === POSITIVE CONTROL CHECK ON srg(9, 4, 1, 2) = K_3 □ K_3 AND DEBUG 4-VERTEX COUNTS ===
# Build exact K_3 □ K_3 (9 vertices)!
adj9 = np.zeros((9, 9), dtype=int)
for a in range(3):
    for b in range(3):
        for c in range(3):
            for d in range(3):
                if (a == c) != (b == d):
                    adj9[3*a+b, 3*c+d] = 1

def canon(n, edges):
    best = None
    adj = [[0]*n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = 1
    for p in permutations(range(n)):
        mask = 0; bit = 0
        for i in range(n):
            for j in range(i+1, n):
                if adj[p[i]][p[j]]: mask |= (1 << bit)
                bit += 1
        if best is None or mask < best: best = mask
    return best

def mask_to_adj(n, mask):
    adj = [[0]*n for _ in range(n)]
    bit = 0
    for i in range(n):
        for j in range(i+1, n):
            if (mask >> bit) & 1: adj[i][j] = adj[j][i] = 1
            bit += 1
    return adj

def has_forbidden(n, adj):
    for u in range(n):
        for v in range(u+1, n):
            cn = sum(adj[u][w] and adj[v][w] for w in range(n) if w != u and w != v)
            if adj[u][v] and cn >= 2: return True
            if (not adj[u][v]) and cn >= 3: return True
    return False

# Count actual 4-vertex and 5-vertex subgraphs in K_3 □ K_3!
actual4 = {}
for sub in combinations(range(9), 4):
    edges = [(a,b) for a in range(4) for b in range(a+1,4) if adj9[sub[a], sub[b]]]
    c4 = canon(4, edges)
    actual4[c4] = actual4.get(c4, 0) + 1

actual5 = {}
for sub in combinations(range(9), 5):
    edges = [(a,b) for a in range(5) for b in range(a+1,5) if adj9[sub[a], sub[b]]]
    c5 = canon(5, edges)
    actual5[c5] = actual5.get(c5, 0) + 1

# Check our 4-vertex formula on BOTH (v=9, k=4) and (v=99, k=14)!!
def exact4_formula(v, k, lam=1, mu=2):
    E = v * k // 2
    T = E // 3  # triangles
    P3 = v * (k*(k-1)//2 - k//2)  # non-adj pairs in N(u)
    # Wait: E+iso: each edge (u,v) has triangle partner x.
    # N'(u) has k-2 vertices, N'(v) has k-2 vertices, disjoint!
    # So vertices non-adj to u, v = v - 3 - 2*(k-2) = v - 2k + 1!
    E_iso = E * (v - 2*k + 1)
    I3 = v*(v-1)*(v-2)//6 - T - P3 - E_iso

    n_C4 = (v * (v - 1 - k) // 2) // 2  # Wait: each non-edge has unique C4? ONLY if its 2 common neighbors are non-adj (true!) AND each C4 has 2 diagonals!
    # Check C4 on K3□K3: v=9, k=4 -> non-edges = 9*4/2 = 18 -> n_C4 = 9!
    # Wait: how many C4s in K3□K3? 3 rows, 3 cols -> C(3,2)*C(3,2) = 9!! EXACT!
    n_Paw = T * 3 * (k - 2)
    # Claws: pick 3 distinct edges from (k/2)*K_2 -> C(k/2, 3) * 8!
    m = k // 2
    n_Claw = v * (m*(m-1)*(m-2)//6) * 8
    # K3 + K1: each triangle T={u,v,x} has 3*(k-2) neighbors in U,V,X, leaving v - 3 - 3*(k-2) = v - 3k + 3 vertices in W!
    n_K3K1 = T * (v - 3*k + 3)
    # P4: wait! For an edge (b, c), N'(b) and N'(c) have size k-2 each, and matching between them has k-2 edges!
    # WAIT A SECOND!! CHECK THIS BUG!!
    # In an induced P4 = a-b-c-d, the MIDDLE edge is (b, c), and a in N'(b), d in N'(c) with a NOT~ d!
    # WAIT: COULD a in N'(b) AND d in N'(c) BE **NON-ADJACENT** AND STILL GIVE AN INDUCED P4?!
    # YES! a is non-adj to c, d is non-adj to b, a is non-adj to d -> INDUCED P4!
    # Check on K_3 □ K_3 (v=9, k=4): E = 18, k-2 = 2 -> E * 2 * 1 = 36!!
    n_P4 = E * (k - 2) * (k - 3)
    # 2*K2: pairs of vertex-disjoint edges!
    # Edges incident to {u, v} = 1 + (k-1) + (k-1) = 2k - 1!
    # WAIT A SECOND!! CHECK THIS BUG!!
    # In the triangle {u, v, x}: edge (u, x) and edge (v, x) are BOTH incident to {u, v}!
    # So total edges incident to {u, v} = deg(u) + deg(v) - 1 = 2k - 1! (No double counting, x is outside {u,v}!)
    # Wait: what about edge (u, v) itself and a DISJOINT edge (a, b)?
    # Check on K3□K3: E = 18, 2k-1 = 7 -> E*(E - (2k-1))/2 = 18 * 11 / 2 = 99!
    # Wait: in K3□K3, what 4-vertex graphs have pairs of disjoint edges?
    #   C4 (2 pairs): 9 * 2 = 18
    #   P4 (1 pair): 36 * 1 = 36
    #   PAW?? NO! Paw has 1 edge (pendant) + 1 opposite triangle edge = **1 PAIR OF DISJOINT EDGES!!**
    # HAHAHAHAHA!! BINGO!! FOUND THE EXACT BUG IN 10 SECONDS!!
    # A PAW (triangle u-v-x plus pendant edge u-w) HAS A PAIR OF DISJOINT EDGES: (v, x) AND (u, w)!!
    n_2K2 = E * (E - (2*k - 1)) // 2 - 2 * n_C4 - n_P4 - n_Paw  # <-- SUBTRACT n_Paw!!
    n_P3K1 = P3 * (v - 3) - (4*n_C4 + 2*n_Paw + 3*n_Claw + 2*n_P4)
    # Check Edge+iso inside each 4-vertex graph:
    #   Paw (u-v-x, u-w): induced (Edge+iso)?
    #     {v, x, w}: v~x, w not~ v, w not~ x -> 1! (Wait: {u,v,w}=P3, {u,x,w}=P3, {u,v,x}=K3 -> YES, 1!)
    #   K3+K1: 3
    #   P4 (a-b-c-d): {a,b,d} = Edge+iso, {a,c,d} = Edge+iso -> 2!
    #   2K2 (ab, cd): {a,b,c}, {a,b,d}, {c,d,a}, {c,d,b} -> 4!
    #   P3+K1 (a-b-c, d): {a,b,d}, {b,c,d} -> 2!
    #   K2+2K1 (ab, c, d): {a,b,c}, {a,b,d} -> 2!
    n_K2_2K1 = (E_iso * (v - 3) - (1*n_Paw + 3*n_K3K1 + 2*n_P4 + 4*n_2K2 + 2*n_P3K1)) // 2
    tot4 = v*(v-1)*(v-2)*(v-3)//24
    n_I4 = tot4 - (n_C4 + n_Paw + n_Claw + n_K3K1 + n_P4 + n_2K2 + n_P3K1 + n_K2_2K1)
    return {
        (0, (0,0,0,0)): n_I4, (1, (0,0,1,1)): n_K2_2K1, (2, (0,1,1,2)): n_P3K1,
        (2, (1,1,1,1)): n_2K2, (3, (1,1,2,2)): n_P4, (3, (0,2,2,2)): n_K3K1,
        (3, (1,1,1,3)): n_Claw, (4, (1,2,2,3)): n_Paw, (4, (2,2,2,2)): n_C4,
    }

# Compare formula against ACTUAL K_3 □ K_3!!
f9 = exact4_formula(9, 4)
seen4 = {}
for mask in range(1 << 6):
    adj = mask_to_adj(4, mask)
    if has_forbidden(4, adj): continue
    edges = [(i,j) for i in range(4) for j in range(i+1,4) if adj[i][j]]
    c = canon(4, edges)
    if c not in seen4: seen4[c] = (len(edges), adj)
graphs4 = sorted(seen4.items(), key=lambda kv: (kv[1][0], kv[0]))

print("=== POSITIVE CONTROL: K_3 □ K_3 (v=9, k=4) 4-VERTEX COUNTS ===")
all_ok = True
for c, (ne, adj) in graphs4:
    sig = (ne, tuple(sorted(sum(r) for r in adj)))
    act = actual4.get(c, 0)
    pred = f9[sig]
    if act != pred: all_ok = False
    print(f"  {sig}: actual={act:4d}, formula={pred:4d} {'OK' if act==pred else 'MISMATCH!'}")
print("K_3 □ K_3 100% MATCH:", all_ok)

# NOW RE-RUN THE 5-VERTEX LP ON BOTH K_3 □ K_3 (positive control!) AND CONWAY-99!!
seen5 = {}
for mask in range(1 << 10):
    adj = mask_to_adj(5, mask)
    if has_forbidden(5, adj): continue
    edges = [(i,j) for i in range(5) for j in range(i+1,5) if adj[i][j]]
    c = canon(5, edges)
    if c not in seen5: seen5[c] = (len(edges), adj)
graphs5 = sorted(seen5.items(), key=lambda kv: (kv[1][0], kv[0]))
g4_idx = {c: i for i, (c, _) in enumerate(graphs4)}

def run_5v_lp(v, k, label):
    f = exact4_formula(v, k)
    vec4 = [f[(ne, tuple(sorted(sum(r) for r in adj)))] for _, (ne, adj) in graphs4]
    M4 = np.zeros((len(graphs4), len(graphs5)), dtype=float)
    for j, (c5, (_, adj5)) in enumerate(graphs5):
        for sub in combinations(range(5), 4):
            edges = [(a, b) for a in range(4) for b in range(a+1, 4) if adj5[sub[a]][sub[b]]]
            M4[g4_idx[canon(4, edges)], j] += 1.0
    rhs4 = (v - 4) * np.array(vec4, dtype=float)
    extra_rows, extra_rhs = [], []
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
                            if sum(adj5[a][b] for b in sub) == d and adj5[x][a]:
                                row[j] += 1.0
            extra_rows.append(row); extra_rhs.append(N4 * cnt_d * (k - d))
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
            extra_rows.append(row); extra_rhs.append(N4 * cnt_pt * target_cn)
    A_eq = np.vstack([M4, np.array(extra_rows)])
    b_eq = np.concatenate([rhs4, np.array(extra_rhs)])
    _, s, _ = np.linalg.svd(A_eq)
    rank = int(np.sum(s > 1e-7))
    res = linprog(np.zeros(len(graphs5)), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    print(f"\n=== {label} (v={v}, k={k}) 5-VERTEX LP ===")
    print(f"vars={len(graphs5)}, rank={rank}, dof={len(graphs5)-rank}, feasible={res.success}")
    if res.success:
        for j, (c5, (ne5, adj5)) in enumerate(graphs5):
            degs = tuple(sorted(sum(r) for r in adj5))
            c_min = np.zeros(len(graphs5)); c_min[j] = 1.0
            rmin = linprog(c_min, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
            rmax = linprog(-c_min, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
            if v == 9:
                act = actual5.get(c5, 0)
                print(f"  G5 #{j:2d} (e={ne5}, degs={degs}): [{rmin.fun:8.1f}, {-rmax.fun:8.1f}] (actual={act})")
            else:
                print(f"  G5 #{j:2d} (e={ne5}, degs={degs}): [{rmin.fun:10.1f}, {-rmax.fun:10.1f}]")

run_5v_lp(9, 4, "POSITIVE CONTROL K_3 □ K_3")
run_5v_lp(99, 14, "CONWAY-99")
EOF
