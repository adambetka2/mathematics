# Step 2292: Check 4-vertex-type 16x16 PSD moment matrices for Conway-99
python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations

def has_forbidden(n, adj):
    for u in range(n):
        for v in range(u+1, n):
            cn = 0
            for w in range(n):
                if w != u and w != v and adj[u][w] and adj[v][w]: cn += 1
            if adj[u][v] and cn >= 2: return True
            if (not adj[u][v]) and cn >= 3: return True
    return False

def canon_fast(n, adj):
    degs = [sum(adj[i]) for i in range(n)]
    sigs = [(degs[i], tuple(sorted(degs[j] for j in range(n) if adj[i][j]))) for i in range(n)]
    groups = {}
    for i, s in enumerate(sigs): groups.setdefault(s, []).append(i)
    ordered_groups = [groups[k] for k in sorted(groups.keys())]
    perms = [[]]
    for g in ordered_groups:
        gperms = list(permutations(g))
        perms = [p + list(gp) for p in perms for gp in gperms]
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

seen4, seen5, seen6 = {}, {}, {}
for mask in range(1 << 6):
    adj = mask_to_adj(4, mask)
    if has_forbidden(4, adj): continue
    c = canon_fast(4, adj)
    if c not in seen4: seen4[c] = (sum(sum(r) for r in adj)//2, adj)
graphs4 = sorted(seen4.items(), key=lambda kv: (kv[1][0], kv[0]))
g4_idx = {c: i for i, (c, _) in enumerate(graphs4)}

for mask in range(1 << 10):
    adj = mask_to_adj(5, mask)
    if has_forbidden(5, adj): continue
    c = canon_fast(5, adj)
    if c not in seen5: seen5[c] = (sum(sum(r) for r in adj)//2, adj)
graphs5 = sorted(seen5.items(), key=lambda kv: (kv[1][0], kv[0]))
g5_idx = {c: i for i, (c, _) in enumerate(graphs5)}

for c5, (ne5, adj5) in graphs5:
    for ext in range(1 << 5):
        adj6 = [row[:] + [(ext >> i) & 1] for i, row in enumerate(adj5)]
        adj6.append([(ext >> i) & 1 for i in range(5)] + [0])
        if has_forbidden(6, adj6): continue
        c6 = canon_fast(6, adj6)
        if c6 not in seen6: seen6[c6] = (ne5 + bin(ext).count('1'), adj6)
graphs6 = sorted(seen6.items(), key=lambda kv: (kv[1][0], kv[0]))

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

def solve_5v_6v_param(v, k):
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
        N4 = vec4[i4]; degs4 = [sum(row) for row in adj4]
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
            e_ab, _, cn_ab = pt; target_cn = (1 if e_ab else 2) - cn_ab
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
    vec5 = [round(x) for x in np.linalg.lstsq(np.vstack([M4, extra_rows]), np.concatenate([rhs4, extra_rhs]), rcond=None)[0]]

    # 6-vertex system -> affine line N6(P) = v0 + P * v1 where P = count of graph6 #61 (triangular prism)!
    n6 = len(graphs6)
    sub5_info = []
    for j, (_, (_, adj6)) in enumerate(graphs6):
        entries = []
        for x in range(6):
            sub = [i for i in range(6) if i != x]
            sub_adj = [[adj6[sub[a]][sub[b]] for b in range(5)] for a in range(5)]
            i5 = g5_idx[canon_fast(5, sub_adj)]
            degs = [sum(sub_adj[a]) for a in range(5)]
            ext = [adj6[x][sub[a]] for a in range(5)]
            entries.append((i5, sub_adj, degs, ext))
        sub5_info.append(entries)
    rows, rhs = [], []
    M5 = np.zeros((len(graphs5), n6))
    for j in range(n6):
        for (i5, _, _, _) in sub5_info[j]: M5[i5, j] += 1.0
    for i5 in range(len(graphs5)):
        rows.append(M5[i5]); rhs.append((v - 5) * vec5[i5])
    for i5, (_, (_, adj5)) in enumerate(graphs5):
        N5 = vec5[i5]; degs5 = [sum(adj5[a]) for a in range(5)]
        vsigs5 = [(degs5[a], tuple(sorted(degs5[b] for b in range(5) if adj5[a][b]))) for a in range(5)]
        for vs in set(vsigs5):
            cnt_vs = sum(1 for s in vsigs5 if s == vs)
            row = np.zeros(n6)
            for j in range(n6):
                for (ii5, sa, degs, ext) in sub5_info[j]:
                    if ii5 == i5:
                        for a in range(5):
                            if ext[a] and (degs[a], tuple(sorted(degs[b] for b in range(5) if sa[a][b]))) == vs:
                                row[j] += 1.0
            rows.append(row); rhs.append(N5 * cnt_vs * (k - vs[0]))
        psigs5 = {}
        for a in range(5):
            for b in range(a+1, 5):
                cn = sum(adj5[a][w] and adj5[b][w] for w in range(5) if w != a and w != b)
                ps = (adj5[a][b], tuple(sorted((vsigs5[a], vsigs5[b]))), cn)
                psigs5[ps] = psigs5.get(ps, 0) + 1
        for ps, cnt_ps in psigs5.items():
            target_cn = (1 if ps[0] else 2) - ps[2]
            row = np.zeros(n6)
            for j in range(n6):
                for (ii5, sa, degs, ext) in sub5_info[j]:
                    if ii5 == i5:
                        vsl = [(degs[a], tuple(sorted(degs[b] for b in range(5) if sa[a][b]))) for a in range(5)]
                        for a in range(5):
                            if not ext[a]: continue
                            for b in range(a+1, 5):
                                if not ext[b]: continue
                                cn = sum(sa[a][w] and sa[b][w] for w in range(5) if w != a and w != b)
                                if (sa[a][b], tuple(sorted((vsl[a], vsl[b]))), cn) == ps:
                                    row[j] += 1.0
            rows.append(row); rhs.append(N5 * cnt_ps * target_cn)
    A_eq = np.array(rows); b_eq = np.array(rhs, dtype=float)
    # Solve with P = 0 and P = 1 to get exact affine parameterization N6(P) = v0 + P * v1!
    e_prism = np.zeros((1, n6)); e_prism[0, 61] = 1.0
    v0 = np.linalg.lstsq(np.vstack([A_eq, e_prism]), np.concatenate([b_eq, [0.0]]), rcond=None)[0]
    v1_plus = np.linalg.lstsq(np.vstack([A_eq, e_prism]), np.concatenate([b_eq, [1.0]]), rcond=None)[0]
    v1 = v1_plus - v0
    assert np.max(np.abs(A_eq @ v0 - b_eq)) < 1e-5
    assert np.max(np.abs(A_eq @ v1)) < 1e-5
    return vec5, v0, v1

# Precompute 4-vertex-type 16x16 moment matrix coefficients for each of the 9 four-vertex types!
# For a fixed 4-vertex type t4 = graphs4[i4]:
#   M(t4)[b1, b2] = diag_from_5v + offdiag_from_6v(P)
#   where b1, b2 in 0..15 encode edges from x, y to (0,1,2,3) in t4!
def check_4type_psd(v, k, P_grid, label):
    vec5, v0, v1 = solve_5v_6v_param(v, k)
    print(f"\n=== 4-VERTEX-TYPE 16x16 MOMENT MATRICES: {label} (v={v}, k={k}) ===")
    # Check nonnegativity interval from v0 + P * v1 >= 0:
    lo, hi = -1e18, 1e18
    for j in range(len(graphs6)):
        if v1[j] > 1e-9: lo = max(lo, -v0[j] / v1[j])
        elif v1[j] < -1e-9: hi = min(hi, -v0[j] / v1[j])
    print(f"  Exact nonnegativity interval for P = #prisms: [{lo:.4f}, {hi:.4f}]")
    # Also check how many 6-vertex graphs actually depend on P (v1[j] != 0)!
    nonzero_v1 = [(j, round(v0[j], 2), round(v1[j], 4)) for j in range(len(graphs6)) if abs(v1[j]) > 1e-7]
    print(f"  Number of 6-vertex graphs depending on P: {len(nonzero_v1)} / {len(graphs6)}")
    for j, a0, a1 in nonzero_v1:
        ne6, adj6 = graphs6[j][1]
        degs = tuple(sorted(sum(r) for r in adj6))
        print(f"    G6 #{j:2d} (e={ne6:2d}, degs={degs}): {a0:12.1f} + ({a1:8.3f}) * P")

    # Compute M0 + P * M1 for EVERY 4-vertex type!
    feasible_P_lo, feasible_P_hi = lo, hi
    for i4, (c4, (ne4, adj4)) in enumerate(graphs4):
        sig4 = (ne4, tuple(sorted(sum(r) for r in adj4)))
        M_diag = np.zeros((16, 16))
        for j5, (_, (_, adj5)) in enumerate(graphs5):
            cnt5 = vec5[j5]
            if cnt5 == 0: continue
            for p in permutations(range(5)):
                if all(adj5[p[a]][p[b]] == adj4[a][b] for a in range(4) for b in range(4)):
                    b = adj5[p[4]][p[0]] + 2*adj5[p[4]][p[1]] + 4*adj5[p[4]][p[2]] + 8*adj5[p[4]][p[3]]
                    M_diag[b, b] += cnt5
        M0 = M_diag.copy()
        M1 = np.zeros((16, 16))
        for j6, (_, (_, adj6)) in enumerate(graphs6):
            c0_6, c1_6 = v0[j6], v1[j6]
            if abs(c0_6) < 1e-9 and abs(c1_6) < 1e-9: continue
            # Loop over ordered 4-tuples in 0..5 matching adj4!
            for p4 in permutations(range(6), 4):
                if all(adj6[p4[a]][p4[b]] == adj4[a][b] for a in range(4) for b in range(4)):
                    rem = [x for x in range(6) if x not in p4]
                    # Two orderings of rem: (rem[0], rem[1]) and (rem[1], rem[0])
                    x, y = rem[0], rem[1]
                    bx = adj6[x][p4[0]] + 2*adj6[x][p4[1]] + 4*adj6[x][p4[2]] + 8*adj6[x][p4[3]]
                    by = adj6[y][p4[0]] + 2*adj6[y][p4[1]] + 4*adj6[y][p4[2]] + 8*adj6[y][p4[3]]
                    M0[bx, by] += c0_6; M0[by, bx] += c0_6
                    M1[bx, by] += c1_6; M1[by, bx] += c1_6
        # Check eigenvalues across P_grid!
        evals_grid = [(P, np.linalg.eigvalsh(M0 + P * M1)[0]) for P in P_grid]
        psd_Ps = [P for P, e in evals_grid if e >= -1e-4]
        min_e_lo = evals_grid[0][1]
        min_e_hi = evals_grid[-1][1]
        max_min_e = max(e for _, e in evals_grid)
        print(f"  Type {str(sig4):22s}: min_eig(lo)={min_e_lo:11.2f}, min_eig(hi)={min_e_hi:11.2f}, max_over_P(min_eig)={max_min_e:11.2f}, #PSD_pts={len(psd_Ps)}/{len(P_grid)}")

check_4type_psd(9, 4, [6.0], "POSITIVE CONTROL K_3 □ K_3")
check_4type_psd(99, 14, np.linspace(0, 1386, 29), "CONWAY-99")
EOF
