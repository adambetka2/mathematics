# Step 2290: Run 6-vertex LP on K3xK3 and Conway-99
python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations
from scipy.optimize import linprog
import time

t0 = time.time()
# === 6-VERTEX EXACT SUBGRAPH COUNTS & LP FOR srg(99, 14, 1, 2) (WITH K3□K3 POSITIVE CONTROL!) ===
# Fast canonicalizer for 6-vertex graphs using degree-partitioned permutations!
def has_forbidden(n, adj):
    for u in range(n):
        for v in range(u+1, n):
            cn = 0
            for w in range(n):
                if w != u and w != v and adj[u][w] and adj[v][w]:
                    cn += 1
            if adj[u][v] and cn >= 2: return True
            if (not adj[u][v]) and cn >= 3: return True
    return False

def canon_fast(n, adj):
    # Partition vertices by (degree, sorted neighbor degrees)
    degs = [sum(adj[i]) for i in range(n)]
    sigs = [(degs[i], tuple(sorted(degs[j] for j in range(n) if adj[i][j]))) for i in range(n)]
    groups = {}
    for i, s in enumerate(sigs):
        groups.setdefault(s, []).append(i)
    ordered_groups = [groups[k] for k in sorted(groups.keys())]
    # Generate permutations respecting ordered_groups
    perms = [[]]
    for g in ordered_groups:
        new_perms = []
        gperms = list(permutations(g))
        for p in perms:
            for gp in gperms:
                new_perms.append(p + list(gp))
        perms = new_perms
    best = None
    for p in perms:
        mask = 0; bit = 0
        for i in range(n):
            row = adj[p[i]]
            for j in range(i+1, n):
                if row[p[j]]: mask |= (1 << bit)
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

# Generate all valid 5-vertex graphs first
seen5 = {}
for mask in range(1 << 10):
    adj = mask_to_adj(5, mask)
    if has_forbidden(5, adj): continue
    c = canon_fast(5, adj)
    if c not in seen5: seen5[c] = (sum(sum(r) for r in adj)//2, adj)
graphs5 = sorted(seen5.items(), key=lambda kv: (kv[1][0], kv[0]))
g5_idx = {c: i for i, (c, _) in enumerate(graphs5)}

# Generate all valid 6-vertex graphs by extending valid 5-vertex graphs by 1 vertex (32 extensions each)!
seen6 = {}
for c5, (ne5, adj5) in graphs5:
    for ext in range(1 << 5):
        adj6 = [row[:] + [(ext >> i) & 1] for i, row in enumerate(adj5)]
        adj6.append([(ext >> i) & 1 for i in range(5)] + [0])
        if has_forbidden(6, adj6): continue
        c6 = canon_fast(6, adj6)
        if c6 not in seen6:
            seen6[c6] = (ne5 + bin(ext).count('1'), adj6)

graphs6 = sorted(seen6.items(), key=lambda kv: (kv[1][0], kv[0]))
print(f"Total valid (diamond-free, K_{{2,3}}-free) 6-vertex induced graphs: {len(graphs6)} (computed in {time.time()-t0:.2f}s)")

# Also compute exact 5-vertex counts from our verified formula!
seen4 = {}
for mask in range(1 << 6):
    adj = mask_to_adj(4, mask)
    if has_forbidden(4, adj): continue
    c = canon_fast(4, adj)
    if c not in seen4: seen4[c] = (sum(sum(r) for r in adj)//2, adj)
graphs4 = sorted(seen4.items(), key=lambda kv: (kv[1][0], kv[0]))
g4_idx = {c: i for i, (c, _) in enumerate(graphs4)}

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

def solve_5v(v, k):
    f = exact4_formula(v, k)
    vec4 = [f[(ne, tuple(sorted(sum(r) for r in adj)))] for _, (ne, adj) in graphs4]
    M4 = np.zeros((len(graphs4), len(graphs5)))
    for j, (_, (_, adj5)) in enumerate(graphs5):
        for sub in combinations(range(5), 4):
            sub_adj = [[adj5[sub[a]][sub[b]] for b in range(4)] for a in range(4)]
            M4[g4_idx[canon_fast(4, sub_adj)], j] += 1.0
    rhs4 = (v - 4) * np.array(vec4, dtype=float)
    extra_rows, extra_rhs = [], []
    for i4, (c4, (ne4, adj4)) in enumerate(graphs4):
        N4 = vec4[i4]
        degs4 = [sum(row) for row in adj4]
        for d in set(degs4):
            cnt_d = sum(1 for x in degs4 if x == d)
            row = np.zeros(len(graphs5))
            for j, (_, (_, adj5)) in enumerate(graphs5):
                for sub in combinations(range(5), 4):
                    sub_adj = [[adj5[sub[a]][sub[b]] for b in range(4)] for a in range(4)]
                    if canon_fast(4, sub_adj) == c4:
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
            for j, (_, (_, adj5)) in enumerate(graphs5):
                for sub in combinations(range(5), 4):
                    sub_adj = [[adj5[sub[a]][sub[b]] for b in range(4)] for a in range(4)]
                    if canon_fast(4, sub_adj) == c4:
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
    return [round(x) for x in sol]

# Build 6-vertex linear constraint matrix!
# Precompute for each 6-vertex graph all 6 induced 5-subgraphs and their attachments
sub5_info = []
for j, (c6, (ne6, adj6)) in enumerate(graphs6):
    entries = []
    for x in range(6):
        sub = [i for i in range(6) if i != x]
        sub_adj = [[adj6[sub[a]][sub[b]] for b in range(5)] for a in range(5)]
        i5 = g5_idx[canon_fast(5, sub_adj)]
        degs = [sum(sub_adj[a]) for a in range(5)]
        ext_bits = [adj6[x][sub[a]] for a in range(5)]
        entries.append((i5, sub_adj, degs, ext_bits))
    sub5_info.append(entries)

# Build exact vertex-orbit and pair-orbit signatures for each 5-vertex graph
def run_6v_lp(v, k, label):
    vec5 = solve_5v(v, k)
    n6 = len(graphs6)
    rows = []
    rhs = []
    # 1. Inclusion counts: sum_j (# of i5 in j) * N6_j = (v - 5) * N5_i5
    M5 = np.zeros((len(graphs5), n6))
    for j in range(n6):
        for (i5, _, _, _) in sub5_info[j]:
            M5[i5, j] += 1.0
    for i5 in range(len(graphs5)):
        rows.append(M5[i5]); rhs.append((v - 5) * vec5[i5])

    # 2. For each 5-vertex graph i5, degree constraints & pair common-neighbor constraints!
    # Use automorphism orbits of vertices and unordered pairs in graphs5[i5]!
    for i5, (c5, (_, adj5)) in enumerate(graphs5):
        N5 = vec5[i5]
        # Vertex sig = (deg, sorted neighbor degs) — exact isomorphism invariant for 5-vertex graphs!
        degs5 = [sum(adj5[a]) for a in range(5)]
        vsigs5 = [(degs5[a], tuple(sorted(degs5[b] for b in range(5) if adj5[a][b]))) for a in range(5)]
        for vs in set(vsigs5):
            cnt_vs = sum(1 for s in vsigs5 if s == vs)
            d_vs = vs[0]
            row = np.zeros(n6)
            for j in range(n6):
                for (ii5, sa, degs, ext) in sub5_info[j]:
                    if ii5 == i5:
                        for a in range(5):
                            if ext[a]:
                                vsa = (degs[a], tuple(sorted(degs[b] for b in range(5) if sa[a][b])))
                                if vsa == vs: row[j] += 1.0
            rows.append(row); rhs.append(N5 * cnt_vs * (k - d_vs))

        # Pair sig = (adj(a,b), sorted(vsig[a], vsig[b]), common(a,b))
        psigs5 = {}
        for a in range(5):
            for b in range(a+1, 5):
                cn = sum(adj5[a][w] and adj5[b][w] for w in range(5) if w != a and w != b)
                ps = (adj5[a][b], tuple(sorted((vsigs5[a], vsigs5[b]))), cn)
                psigs5[ps] = psigs5.get(ps, 0) + 1
        for ps, cnt_ps in psigs5.items():
            e_ab, _, cn_ab = ps
            target_cn = (1 if e_ab else 2) - cn_ab
            row = np.zeros(n6)
            for j in range(n6):
                for (ii5, sa, degs, ext) in sub5_info[j]:
                    if ii5 == i5:
                        vs_local = [(degs[a], tuple(sorted(degs[b] for b in range(5) if sa[a][b]))) for a in range(5)]
                        for a in range(5):
                            if not ext[a]: continue
                            for b in range(a+1, 5):
                                if not ext[b]: continue
                                cn = sum(sa[a][w] and sa[b][w] for w in range(5) if w != a and w != b)
                                psl = (sa[a][b], tuple(sorted((vs_local[a], vs_local[b]))), cn)
                                if psl == ps: row[j] += 1.0
            rows.append(row); rhs.append(N5 * cnt_ps * target_cn)

    A_eq = np.array(rows)
    b_eq = np.array(rhs, dtype=float)
    _, s, _ = np.linalg.svd(A_eq)
    rank = int(np.sum(s > 1e-6))
    res = linprog(np.zeros(n6), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    print(f"\n=== {label} (v={v}, k={k}) 6-VERTEX LP ===")
    print(f"vars={n6}, eqs={len(rows)}, rank={rank}, dof={n6-rank}, feasible={res.success}")
    # Find triangular prism K_3 □ K_2 (6 vertices, 9 edges, 3-regular, 2 triangles!)
    for j, (c6, (ne6, adj6)) in enumerate(graphs6):
        degs = tuple(sorted(sum(r) for r in adj6))
        if ne6 == 9 and degs == (3,3,3,3,3,3):
            # Count triangles
            ntri = sum(1 for a,b,c in combinations(range(6),3) if adj6[a][b] and adj6[b][c] and adj6[a][c])
            c_min = np.zeros(n6); c_min[j] = 1.0
            rmin = linprog(c_min, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
            rmax = linprog(-c_min, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
            print(f"  3-reg 6v #{j} (ntri={ntri}): count in [{rmin.fun:.1f}, {-rmax.fun:.1f}]")

run_6v_lp(9, 4, "POSITIVE CONTROL K_3 □ K_3")
run_6v_lp(99, 14, "CONWAY-99")
EOF
