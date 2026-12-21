# Dump all exact spherical C_6 + cherry(v0) drawings (fixing 8 edges: e0..e5, r1=f0, r2=f_{b-1})
# in canonical symmetry-reduced form, AND test PicoSAT speedup on C_6 . C_8 (1 cherry) & C_6 . C_10 (1 cherry)!
import itertools, time, subprocess

cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

class PlanarMap:
    def __init__(self, rho, twin, dart_edge):
        self.rho = list(rho); self.twin = list(twin); self.dart_edge = list(dart_edge)
        self.compute_faces()
    def compute_faces(self):
        nd = len(self.rho)
        self.face_of = [-1]*nd; self.faces = []
        for d0 in range(nd):
            if self.face_of[d0] != -1: continue
            fid = len(self.faces); cyc = []; d = d0
            while True:
                self.face_of[d] = fid; cyc.append(d); d = self.rho[self.twin[d]]
                if d == d0: break
            self.faces.append(cyc)
        seen = [False]*nd; nv = 0; self.vert_of = [-1]*nd
        for d0 in range(nd):
            if seen[d0]: continue
            d = d0
            while not seen[d]: seen[d] = True; self.vert_of[d] = nv; d = self.rho[d]
            nv += 1
        self.nv = nv; self.ne = nd // 2; self.nf = len(self.faces)
        self.chi = self.nv - self.ne + self.nf
        self.face_pos = [{d: idx for idx, d in enumerate(cyc)} for cyc in self.faces]
    def insert_ray(self, d_after, path_darts, new_edge_id):
        rho = list(self.rho); twin = list(self.twin); dart_edge = list(self.dart_edge)
        rho_inv = [0]*len(rho)
        for d, nxt in enumerate(rho): rho_inv[nxt] = d
        k = len(path_darts)
        ray_f = []; ray_b = []
        for i in range(k + 1):
            df = len(rho); db = df + 1
            rho.extend([0, 0]); twin.extend([db, df]); dart_edge.extend([new_edge_id, new_edge_id])
            ray_f.append(df); ray_b.append(db)
        dp = rho_inv[d_after]; rho[dp] = ray_f[0]; rho[ray_f[0]] = d_after
        rho[ray_b[k]] = ray_b[k]
        for i, d_i in enumerate(path_darts):
            t_i = twin[d_i]; e_old = dart_edge[d_i]
            d_in_orig = len(rho); d_out_orig = d_in_orig + 1
            rho.extend([0, 0]); twin.extend([d_i, t_i]); dart_edge.extend([e_old, e_old])
            twin[d_i] = d_in_orig; twin[t_i] = d_out_orig
            cyc = [d_out_orig, ray_f[i+1], d_in_orig, ray_b[i]]
            for r in range(4): rho[cyc[r]] = cyc[(r+1)%4]
        return PlanarMap(rho, twin, dart_edge), ray_b[k], ray_f[0]

def build_c6_map(ps, full_s):
    rho = [0]*48; v_darts = []
    for i in range(6):
        d1 = 2*(4*i + 0); d2 = 2*(4*((i+5)%6) + 3) + 1
        rho[d1] = d2; rho[d2] = d1; v_darts.append((d1, d2))
    edge_pos = {}
    for e in range(6):
        perm = perms3[ps[e]]
        for k in range(3): edge_pos[(e, edge_cids[e][perm[k]])] = k
    for c, (a, b) in enumerate(cross_pairs):
        ka, kb = edge_pos[(a, c)], edge_pos[(b, c)]
        da_in, da_out = 2*(4*a + ka) + 1, 2*(4*a + ka + 1)
        db_in, db_out = 2*(4*b + kb) + 1, 2*(4*b + kb + 1)
        sgn = (full_s >> c) & 1
        cyc = [da_out, db_out, da_in, db_in] if sgn else [da_out, db_in, da_in, db_out]
        for r in range(4): rho[cyc[r]] = cyc[(r+1)%4]
    return PlanarMap(rho, [d ^ 1 for d in range(48)], [d >> 3 for d in range(48)]), v_darts

def is_self_simple_path(pm, darts, start_corner_dart=None):
    by_f = {}
    if start_corner_dart is not None:
        f0 = pm.face_of[start_corner_dart]
        by_f.setdefault(f0, []).append((pm.face_pos[f0][start_corner_dart] - 0.5, pm.face_pos[f0][darts[0]]))
    for i in range(len(darts) - 1):
        d_in = pm.twin[darts[i]]; d_out = darts[i+1]; f = pm.face_of[d_out]
        p1, p2 = pm.face_pos[f][d_in], pm.face_pos[f][d_out]
        if p1 == p2: return False
        by_f.setdefault(f, []).append((p1, p2))
    for f, chs in by_f.items():
        for (a1, a2), (b1, b2) in itertools.combinations(chs, 2):
            x1, x2 = (a1, a2) if a1 < a2 else (a2, a1)
            if (x1 < b1 < x2) != (x1 < b2 < x2): return False
    return True

def enumerate_simple_paths(pm, required_edges, start_corner_dart, forbidden_edges):
    req_mask = 0
    for e in required_edges: req_mask |= (1 << e)
    res = []
    f0 = pm.face_of[start_corner_dart]
    def dfs(f, mask, path):
        if mask == req_mask:
            if is_self_simple_path(pm, path, start_corner_dart=start_corner_dart):
                res.append((f0, f, tuple(path)))
            return
        for d in pm.faces[f]:
            e = pm.dart_edge[d]
            if e in forbidden_edges or ((mask >> e) & 1): continue
            dfs(pm.face_of[pm.twin[d]], mask | (1 << e), path + [d])
    dfs(f0, 0, [])
    return res

def extract_orders_and_signs(pm, start_darts_by_edge):
    """
    Given PlanarMap `pm` and for each edge e (0..7) its STARTING dart (oriented from eu[e] -> ev[e]):
    Extract:
      - crossing order along each edge e (list of crossed edge ids)
      - exact crossing sign S(e1, e2) in {0, 1} for e1 < e2:
        1 iff e2 crosses e1 from RIGHT to LEFT (i.e. CCW order at crossing is [e1_out, e2_out, e1_in, e2_in])!
    Note: for r2 = edge 7, in C_6 . C_b, f_{b-1} goes (v_{b-1} -> v0), whereas our ray starts at v0 -> v_{b-1}!
    So we record edge 7 in the ray direction (v0 -> leaf) and let the caller reverse edge 7 & flip its signs!
    """
    orders = {}
    cross_info = {} # (e, other_e) -> (d_in_e, d_out_e) at the crossing vertex
    for e, d0 in start_darts_by_edge.items():
        cur = d0
        ord_e = []
        while True:
            y = pm.twin[cur] # arrives at head of cur
            # degree of vertex at tail(y)
            r1 = pm.rho[y]
            if r1 == y: break # deg 1 (leaf)
            r2 = pm.rho[r1]
            if r2 == y: break # deg 2 (graph vertex of C_6!)
            # Check if tail(y) is v0 (which has dart_edge in {0,5,6,7} all at v0):
            if pm.vert_of[y] == pm.vert_of[start_darts_by_edge[0]]:
                break
            # Crossing vertex (deg 4): straight through is r2!
            other_e = pm.dart_edge[r1]
            ord_e.append(other_e)
            cross_info[(e, other_e)] = (y, r2) # y = e_in (leaving c back to prev), r2 = e_out (leaving c forward)
            cur = r2
        orders[e] = ord_e
    signs = {}
    for e1 in range(8):
        for e2 in range(e1+1, 8):
            if (e1, e2) not in cross_info: continue
            e1_in, e1_out = cross_info[(e1, e2)]
            e2_in, e2_out = cross_info[(e2, e1)]
            # CCW order around crossing: e1_out -> rho[e1_out] -> e1_in -> rho[e1_in]
            # If rho[e1_out] == e2_out: sgn = 1 (e2 crosses e1 from right to left!)
            # If rho[e1_out] == e2_in:  sgn = 0 (e2 crosses e1 from left to right!)
            if pm.rho[e1_out] == e2_out:
                signs[(e1, e2)] = 1
            elif pm.rho[e1_out] == e2_in:
                signs[(e1, e2)] = 0
            else:
                raise RuntimeError("Bad crossing rotation!")
    return orders, signs

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
out = open('.scratch/thrackle_attack/c6_cherries.txt', 'w')
total = 0
for idx in [0, 1, 5]:
    ps = lines[idx][:6]; full_s = lines[idx][6]
    pm0, v_darts = build_c6_map(ps, full_s)
    # start darts of edges 0..5: e_i starts at v_i via v_darts[i][0]
    for corner_d in v_darts[0]:
        rays1 = enumerate_simple_paths(pm0, {1,2,3,4}, start_corner_dart=corner_d, forbidden_edges={0,5})
        for _, _, p1 in rays1:
            pm1, u1_d, r1_start = pm0.insert_ray(corner_d, p1, 6)
            if pm1.chi != 2: continue
            rays2 = enumerate_simple_paths(pm1, {1,2,3,4}, start_corner_dart=r1_start, forbidden_edges={0,5,6})
            for _, _, p2 in rays2:
                pm2, u2_d, r2_start = pm1.insert_ray(r1_start, p2, 7)
                if pm2.chi != 2: continue
                starts = {i: v_darts[i][0] for i in range(6)}
                starts[6] = r1_start
                starts[7] = r2_start
                orders, signs = extract_orders_and_signs(pm2, starts)
                # Write one line: idx corner_d | orders[0..7] | signs
                # Convert edge 7 from (v0 -> leaf) to (leaf -> v0) = f_{b-1} orientation!
                # Reversing edge 7 reverses orders[7] and flips signs[(e, 7)]!
                orders[7] = list(reversed(orders[7]))
                for e in range(6):
                    if (e, 7) in signs: signs[(e, 7)] ^= 1
                # Verify C_6 signs match c6_all.txt!
                for c, (i, j) in enumerate(cross_pairs):
                    assert signs[(i, j)] == ((full_s >> c) & 1)
                # Serialize: total 17 crossing pairs among 0..7!
                s_items = sorted(signs.items())
                assert len(s_items) == 17
                rec = [idx, corner_d]
                for e in range(8):
                    rec.append(len(orders[e]))
                    rec.extend(orders[e])
                for (i, j), v in s_items:
                    rec.extend([i, j, v])
                out.write(" ".join(map(str, rec)) + "\n")
                total += 1
out.close()
print(f"Dumped {total} exact spherical C_6+cherry drawings to c6_cherries.txt!")
