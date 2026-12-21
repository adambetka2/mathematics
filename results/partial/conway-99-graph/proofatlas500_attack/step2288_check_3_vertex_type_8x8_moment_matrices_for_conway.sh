# Step 2288: Check 3-vertex-type 8x8 moment matrices for Conway-99
python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations

def canon(n, edges):
    best = None
    adj = [[0]*n for _ in range(n)]
    for u, v in edges: adj[u][v] = adj[v][u] = 1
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

def exact4_formula(v, k):
    E = v * k // 2; T = E // 3
    P3 = v * (k*(k-1)//2 - k//2)
    E_iso = E * (v - 2*k + 1)
    n_C4 = (v * (v - 1 - k) // 2) // 2
    n_Paw = T * 3 * (k - 2)
    m = k // 2
    n_Claw = v * (m*(m-1)*(m-2)//6) * 8
    n_K3K1 = T * (v - 3*k + 3)
    n_P4 = E * (k - 2) * (k - 3)
    n_2K2 = E * (E - (2*k - 1)) // 2 - 2 * n_C4 - n_P4 - n_Paw
    n_P3K1 = P3 * (v - 3) - (4*n_C4 + 2*n_Paw + 3*n_Claw + 2*n_P4)
    n_K2_2K1 = (E_iso * (v - 3) - (1*n_Paw + 3*n_K3K1 + 2*n_P4 + 4*n_2K2 + 2*n_P3K1)) // 2
    tot4 = v*(v-1)*(v-2)*(v-3)//24
    n_I4 = tot4 - (n_C4 + n_Paw + n_Claw + n_K3K1 + n_P4 + n_2K2 + n_P3K1 + n_K2_2K1)
    return {
        (0, (0,0,0,0)): n_I4, (1, (0,0,1,1)): n_K2_2K1, (2, (0,1,1,2)): n_P3K1,
        (2, (1,1,1,1)): n_2K2, (3, (1,1,2,2)): n_P4, (3, (0,2,2,2)): n_K3K1,
        (3, (1,1,1,3)): n_Claw, (4, (1,2,2,3)): n_Paw, (4, (2,2,2,2)): n_C4,
    }

seen4, seen5 = {}, {}
for mask in range(1 << 6):
    adj = mask_to_adj(4, mask)
    if has_forbidden(4, adj): continue
    c = canon(4, [(i,j) for i in range(4) for j in range(i+1,4) if adj[i][j]])
    if c not in seen4: seen4[c] = (sum(sum(r) for r in adj)//2, adj)
graphs4 = sorted(seen4.items(), key=lambda kv: (kv[1][0], kv[0]))
g4_idx = {c: i for i, (c, _) in enumerate(graphs4)}

for mask in range(1 << 10):
    adj = mask_to_adj(5, mask)
    if has_forbidden(5, adj): continue
    c = canon(5, [(i,j) for i in range(5) for j in range(i+1,5) if adj[i][j]])
    if c not in seen5: seen5[c] = (sum(sum(r) for r in adj)//2, adj)
graphs5 = sorted(seen5.items(), key=lambda kv: (kv[1][0], kv[0]))

def solve_5v(v, k):
    f = exact4_formula(v, k)
    vec4 = [f[(ne, tuple(sorted(sum(r) for r in adj)))] for _, (ne, adj) in graphs4]
    M4 = np.zeros((len(graphs4), len(graphs5)))
    for j, (c5, (_, adj5)) in enumerate(graphs5):
        for sub in combinations(range(5), 4):
            M4[g4_idx[canon(4, [(a,b) for a in range(4) for b in range(a+1,4) if adj5[sub[a]][sub[b]]])], j] += 1.0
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
                    if canon(4, [(a,b) for a in range(4) for b in range(a+1,4) if adj5[sub[a]][sub[b]]]) == c4:
                        x = (set(range(5)) - set(sub)).pop()
                        for a in sub:
                            if sum(adj5[a][b] for b in sub) == d and adj5[x][a]: row[j] += 1.0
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
                    if canon(4, [(a,b) for a in range(4) for b in range(a+1,4) if adj5[sub[a]][sub[b]]]) == c4:
                        x = (set(range(5)) - set(sub)).pop()
                        for a, b in combinations(sub, 2):
                            da = sum(adj5[a][w] for w in sub); db = sum(adj5[b][w] for w in sub)
                            cn = sum(adj5[a][w] and adj5[b][w] for w in sub if w != a and w != b)
                            if (adj5[a][b], tuple(sorted((da, db))), cn) == pt and adj5[x][a] and adj5[x][b]:
                                row[j] += 1.0
            extra_rows.append(row); extra_rhs.append(N4 * cnt_pt * target_cn)
    A_eq = np.vstack([M4, np.array(extra_rows)])
    b_eq = np.concatenate([rhs4, np.array(extra_rhs)])
    sol, _, _, _ = np.linalg.lstsq(A_eq, b_eq, rcond=None)
    assert np.max(np.abs(A_eq @ sol - b_eq)) < 1e-6
    return {graphs4[i][0]: vec4[i] for i in range(len(graphs4))}, {graphs5[j][0]: round(sol[j]) for j in range(len(graphs5))}

# Compute exact 3-vertex-type PSD moment matrices!
# For a fixed ORDERED 3-vertex type sigma = (0, 1, 2) with adjacency adj_sig:
# A 4-vertex flag is simply a bitvector b in {0,1}^3 specifying edges from the 4th vertex x to (0,1,2)!
# For every ordered copy of sigma in G, let c_b(sigma) = #{x outside sigma : adj(x, sigma) = b}!
# Then the 8x8 matrix M(sigma)[b1, b2] = sum_{ordered sigma} c_{b1}(sigma) * c_{b2}(sigma) MUST BE PSD!!
# Notice:
#   - Diagonal term (x = y): sum_{ordered sigma} c_b(sigma)  (from 4-vertex counts!)
#   - Off-diagonal term (x != y): sum_{ordered (sigma, x, y)} [adj(x,sigma)=b1 & adj(y,sigma)=b2] (from 5-vertex counts!)
def check_3type_psd(v, k, label):
    c4_map, c5_map = solve_5v(v, k)
    # Four 3-vertex types:
    types3 = [
        ("Triangle", [[0,1,1],[1,0,1],[1,1,0]]),
        ("P3 (0-1-2)", [[0,1,0],[1,0,1],[0,1,0]]),
        ("Edge(0-1)+iso(2)", [[0,1,0],[1,0,0],[0,0,0]]),
        ("Indep I3", [[0,0,0],[0,0,0],[0,0,0]]),
    ]
    print(f"\n=== 3-VERTEX-TYPE 8x8 MOMENT MATRICES: {label} (v={v}, k={k}) ===")
    for tname, tadj in types3:
        M = np.zeros((8, 8))
        # Diagonal from 4-vertex graphs:
        for c4, (_, adj4) in graphs4:
            cnt4 = c4_map[c4]
            if cnt4 == 0: continue
            # Count ordered embeddings (p0,p1,p2) of tadj into this unlabeled 4-set, with 4th vertex p3
            # Wait: each unlabeled 4-set in G contributes (for every permutation p of 0..3 where p[0..2] induces tadj)
            for p in permutations(range(4)):
                ok = all(adj4[p[a]][p[b]] == tadj[a][b] for a in range(3) for b in range(3))
                if ok:
                    b = adj4[p[3]][p[0]] + 2*adj4[p[3]][p[1]] + 4*adj4[p[3]][p[2]]
                    M[b, b] += cnt4
        # Off-diagonal (x != y) from 5-vertex graphs:
        for c5, (_, adj5) in graphs5:
            cnt5 = c5_map[c5]
            if cnt5 == 0: continue
            for p in permutations(range(5)):
                ok = all(adj5[p[a]][p[b]] == tadj[a][b] for a in range(3) for b in range(3))
                if ok:
                    b1 = adj5[p[3]][p[0]] + 2*adj5[p[3]][p[1]] + 4*adj5[p[3]][p[2]]
                    b2 = adj5[p[4]][p[0]] + 2*adj5[p[4]][p[1]] + 4*adj5[p[4]][p[2]]
                    M[b1, b2] += cnt5
        ev = np.linalg.eigvalsh(M)
        print(f"  Type {tname:18s}: min_eig = {ev[0]:14.4f}, all eigs = {np.round(ev, 2)}")

check_3type_psd(9, 4, "POSITIVE CONTROL K_3 □ K_3")
check_3type_psd(99, 14, "CONWAY-99")
EOF
