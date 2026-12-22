from sympy import Symbol, Integer, expand, simplify, Matrix, Poly, factor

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

t = Symbol('t')

def compute_z_cover_matrix(pm, vert_charge, face_charge=None):
    if face_charge is None: face_charge = {}
    tot_q = sum(vert_charge.values()) + sum(face_charge.values())
    assert tot_q == 0, f"Total charge must be 0, got {tot_q}"
    nd = len(pm.rho)

    v_shift = [0]*nd
    for v, q in vert_charge.items():
        if q == 0: continue
        d_v = next(d for d in range(nd) if pm.vert_of[d] == v)
        v_shift[d_v] = q

    target = [0]*pm.nf
    for fid, cyc in enumerate(pm.faces):
        s = -face_charge.get(fid, 0) - sum(v_shift[pm.twin[d]] for d in cyc)
        target[fid] = s
    assert sum(target) == 0

    parent = [-1]*pm.nf; parent_dart = [-1]*pm.nf; order = [0]; parent[0] = 0
    for u in order:
        for d in pm.faces[u]:
            v = pm.face_of[pm.twin[d]]
            if parent[v] == -1: parent[v] = u; parent_dart[v] = d; order.append(v)
    mu = [0]*nd; rem = list(target)
    for u in reversed(order[1:]):
        val = rem[u]
        if val != 0:
            d = parent_dart[u]
            mu[pm.twin[d]] += val
            mu[d] -= val
            rem[u] -= val
            rem[parent[u]] += val
    assert all(r == 0 for r in rem)
    for fid, cyc in enumerate(pm.faces):
        chk = sum(mu[d] + v_shift[pm.twin[d]] for d in cyc)
        assert chk == -face_charge.get(fid, 0), f"Face {fid}: {chk}"


    edges_ids = sorted(set(pm.dart_edge))
    a_verts = {v for v, q in vert_charge.items() if q == +1}
    b_verts = {v for v, q in vert_charge.items() if q == -1}

    edge_a = {}; edge_b = {}
    edge_d0 = {}; edge_yb = {}
    edge_s_end = {}
    edge_cross_s = {}

    for e in edges_ids:
        d0 = next(d for d in range(nd) if pm.dart_edge[d] == e and pm.vert_of[d] in a_verts)
        edge_a[e] = pm.vert_of[d0]
        edge_d0[e] = d0
        cur = d0; s = 0
        while True:
            y = pm.twin[cur]
            s += mu[cur] + v_shift[y]
            vh = pm.vert_of[y]
            if vh in b_verts:
                edge_b[e] = vh; edge_yb[e] = y; edge_s_end[e] = s
                break
            s += v_shift[pm.rho[y]]
            nxt = pm.rho[pm.rho[y]]
            edge_cross_s[(e, vh)] = (s, y, nxt)
            cur = nxt

    def W_ccw(d_from, d_to):
        tot = 0; x = pm.rho[d_from]
        while x != d_to:
            tot += v_shift[x]; x = pm.rho[x]
        return tot

    m = len(edges_ids)
    M = [[Integer(0)]*m for _ in range(m)]
    for i, e in enumerate(edges_ids):
        for j, f in enumerate(edges_ids):
            if i == j: continue
            val = 0
            if edge_a[e] == edge_a[f]:
                alpha = v_shift[edge_d0[e]] + W_ccw(edge_d0[e], edge_d0[f])
                val += (t**alpha) * (1 - t**(-1))
            if edge_b[e] == edge_b[f]:
                gam = v_shift[edge_yb[f]] + W_ccw(edge_yb[e], edge_yb[f])
                val += (t**(edge_s_end[e] - edge_s_end[f] + gam)) * (1 - t)
            for (ee, cv), (se, ein, eout) in edge_cross_s.items():
                if ee != e: continue
                if (f, cv) in edge_cross_s:
                    sf, fin, fout = edge_cross_s[(f, cv)]
                    sgn = +1 if pm.rho[eout] == fout else -1
                    val += (+sgn) * (t**(se - sf)) * (1 - t) * (1 - t**(-1))
            M[i][j] = expand(val)
    return M

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
for name, idx in [("C_6 Type I (#0)", 0), ("C_6 Type II (#1)", 1), ("C_6 Type III (#5)", 5)]:
    pm, vd = build_c6_map(lines[idx][:6], lines[idx][6])
    v_ids = [pm.vert_of[d1] for (d1, _) in vd]
    vq = {v_ids[i]: (+1 if i % 2 == 0 else -1) for i in range(6)}
    M = compute_z_cover_matrix(pm, vq)
    for i in range(6):
        for j in range(6):
            assert simplify(M[j][i] + M[i][j].subs(t, 1/t)) == 0, f"Skew-Herm failed at {i},{j}"
    Mat = Matrix(M)
    r_num = Matrix([[M[i][j].subs(t, 2) for j in range(6)] for i in range(6)]).rank()
    r_3   = Matrix([[M[i][j].subs(t, 3) for j in range(6)] for i in range(6)]).rank()
    r_m1  = Matrix([[M[i][j].subs(t, -1) for j in range(6)] for i in range(6)]).rank()
    print(f"\n=== {name} ===")
    print(f"  rank(t=-1) = {r_m1}, rank(t=2) = {r_num}, rank(t=3) = {r_3}")
    print(f"  det(t=2) = {Matrix([[M[i][j].subs(t, 2) for j in range(6)] for i in range(6)]).det()}")
    sub4 = Matrix([[M[i][j] for j in range(4)] for i in range(4)])
    print(f"  4x4 minor det(t) = {factor(simplify(sub4.det()))}")
    ns = Mat.nullspace()
    print(f"  symbolic nullspace dim = {len(ns)}")
    for v in ns:
        print("   ", [factor(simplify(x)) for x in v])
