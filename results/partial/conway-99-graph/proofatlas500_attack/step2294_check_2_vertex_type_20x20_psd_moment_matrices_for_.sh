# Step 2294: Check 2-vertex-type 20x20 PSD moment matrices for Conway-99
python3 - <<'EOF'
import numpy as np
from itertools import combinations, permutations

# Re-run with exact Fraction / high precision print of min_eig on P=0, 693, 1386 AND also check 2-vertex-type (size-4 flags -> 6-vertex)!
def has_forbidden(n, adj):
    for u in range(n):
        for v in range(u+1, n):
            cn = sum(adj[u][w] and adj[v][w] for w in range(n) if w != u and w != v)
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

def solve_all(v, k):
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
            target_cn = (1 if pt[0] else 2) - pt[2]
            row = np.zeros(len(graphs5))
            for j, (_, (_, adj5)) in enumerate(graphs5):
                for sub in combinations(range(5), 4):
                    sub_adj = [[adj5[sub[a]][sub[b]] for b in range(4)] for a in range(4)]
                    if canon_fast(4, sub_adj) == c4:
                        x = (set(range(5)) - set(sub)).pop()
                        for a, b in combinations(sub, 2):
                            da = sum(adj5[a][w] for w in sub); db = sum(adj5[b][w] for w in sub)
                            cn = sum(adj5[a][w] and adj5[b][w] for w in sub if w != a and w != b)
                            if (adj5[a][b], tuple(sorted((da, db))), cn) == pt and adj5[x][a] and adj5[x][b]: row[j] += 1.0
            extra_rows.append(row); extra_rhs.append(N4 * cnt_pt * target_cn)
    vec5 = [round(x) for x in np.linalg.lstsq(np.vstack([M4, extra_rows]), np.concatenate([rhs4, extra_rhs]), rcond=None)[0]]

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
                            if ext[a] and (degs[a], tuple(sorted(degs[b] for b in range(5) if sa[a][b]))) == vs: row[j] += 1.0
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
                                if (sa[a][b], tuple(sorted((vsl[a], vsl[b]))), cn) == ps: row[j] += 1.0
            rows.append(row); rhs.append(N5 * cnt_ps * target_cn)
    A_eq = np.array(rows); b_eq = np.array(rhs, dtype=float)
    e_prism = np.zeros((1, n6)); e_prism[0, 61] = 1.0
    v0 = np.round(np.linalg.lstsq(np.vstack([A_eq, e_prism]), np.concatenate([b_eq, [0.0]]), rcond=None)[0])
    v1 = np.round(np.linalg.lstsq(np.vstack([A_eq, e_prism]), np.concatenate([b_eq, [1.0]]), rcond=None)[0]) - v0
    return vec4, vec5, v0, v1

# 2-VERTEX TYPE (Edge (0,1) or Non-edge (0,1)) with UNORDERED 2-VERTEX EXTENSIONS {x, y} -> 4-vertex flags -> 6-vertex graphs!
# How many 4-vertex flags on ordered pair (0,1)?
#   For unordered pair {x, y}: edge(x,y) in {0,1}, attachments (b_x, b_y) where b_x in {0,1,2,3} (bits to 0 and 1), canonicalized b_x <= b_y!
#   There are 2 * (4*5/2) = 20 distinct 4-vertex flags on (0, 1)!
# For each ordered copy of (0,1) in G, let c_F(0,1) = #{unordered {x, y} outside {0,1} forming flag F with (0,1)}!
# Then M[F1, F2] = sum_{ordered (0,1)} c_{F1}(0,1) c_{F2}(0,1) MUST BE PSD!!
# It decomposes cleanly into:
#   - |{x1,y1} cap {x2,y2}| = 2 (same pair -> 4-vertex count!)
#   - |{x1,y1} cap {x2,y2}| = 1 (share 1 vertex -> 5-vertex count!)
#   - |{x1,y1} cap {x2,y2}| = 0 (disjoint pairs -> 6-vertex count = v0 + P * v1!)
def flag2_id(e_xy, bx, by):
    if bx > by: bx, by = by, bx
    return (e_xy, bx, by)

all_f2 = sorted(set(flag2_id(e, bx, by) for e in (0,1) for bx in range(4) for by in range(4)))
f2_idx = {f: i for i, f in enumerate(all_f2)}
nf2 = len(all_f2)

def check_2type_6v_psd(v, k, P_vals, label):
    vec4, vec5, v0, v1 = solve_all(v, k)
    print(f"\n=== 2-VERTEX-TYPE 20x20 MOMENT MATRICES (6-VERTEX): {label} (v={v}, k={k}) ===")
    for tname, e01 in [("Edge (0~1)", 1), ("Non-edge (0!~1)", 0)]:
        M0 = np.zeros((nf2, nf2))
        M1 = np.zeros((nf2, nf2))
        # Overlap = 2 (from 4-vertex graphs):
        for i4, (_, (_, adj4)) in enumerate(graphs4):
            cnt4 = vec4[i4]
            if cnt4 == 0: continue
            for p0, p1 in permutations(range(4), 2):
                if adj4[p0][p1] != e01: continue
                rem = [z for z in range(4) if z != p0 and z != p1]
                x, y = rem[0], rem[1]
                f = f2_idx[flag2_id(adj4[x][y], adj4[x][p0] + 2*adj4[x][p1], adj4[y][p0] + 2*adj4[y][p1])]
                M0[f, f] += cnt4
        # Overlap = 1 (from 5-vertex graphs):
        for i5, (_, (_, adj5)) in enumerate(graphs5):
            cnt5 = vec5[i5]
            if cnt5 == 0: continue
            for p0, p1 in permutations(range(5), 2):
                if adj5[p0][p1] != e01: continue
                rem = [z for z in range(5) if z != p0 and z != p1]
                # pick shared vertex s in rem, and two distinct others u, w
                for s in rem:
                    others = [z for z in rem if z != s]
                    u, w = others[0], others[1]
                    bs = adj5[s][p0] + 2*adj5[s][p1]
                    bu = adj5[u][p0] + 2*adj5[u][p1]
                    bw = adj5[w][p0] + 2*adj5[w][p1]
                    f1 = f2_idx[flag2_id(adj5[s][u], bs, bu)]
                    f2 = f2_idx[flag2_id(adj5[s][w], bs, bw)]
                    M0[f1, f2] += cnt5; M0[f2, f1] += cnt5
        # Overlap = 0 (from 6-vertex graphs):
        for i6, (_, (_, adj6)) in enumerate(graphs6):
            c0, c1 = v0[i6], v1[i6]
            if c0 == 0 and c1 == 0: continue
            for p0, p1 in permutations(range(6), 2):
                if adj6[p0][p1] != e01: continue
                rem = [z for z in range(6) if z != p0 and z != p1]
                # 6 ordered ways to split 4 elements into ({x1,y1}, {x2,y2})
                a, b, c, d = rem
                splits = [((a,b),(c,d)), ((c,d),(a,b)), ((a,c),(b,d)), ((b,d),(a,c)), ((a,d),(b,c)), ((b,c),(a,d))]
                for (x1, y1), (x2, y2) in splits:
                    f1 = f2_idx[flag2_id(adj6[x1][y1], adj6[x1][p0]+2*adj6[x1][p1], adj6[y1][p0]+2*adj6[y1][p1])]
                    f2 = f2_idx[flag2_id(adj6[x2][y2], adj6[x2][p0]+2*adj6[x2][p1], adj6[y2][p0]+2*adj6[y2][p1])]
                    M0[f1, f2] += c0; M1[f1, f2] += c1
        for P in P_vals:
            ev = np.linalg.eigvalsh(M0 + P * M1)
            print(f"  {tname:16s} P={P:6.1f}: min_eig = {ev[0]:14.4f}, 2nd_eig = {ev[1]:14.4f}, max_eig = {ev[-1]:14.2f}")

check_2type_6v_psd(9, 4, [6.0], "POSITIVE CONTROL K_3 □ K_3")
check_2type_6v_psd(99, 14, [0.0, 200.0, 693.0, 1000.0, 1386.0], "CONWAY-99")
EOF
