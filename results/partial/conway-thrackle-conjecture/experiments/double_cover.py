import numpy as np
from sympy import Matrix
from c6_cherry_automaton import build_c6_map, PlanarMap

def compute_double_cover_matrix(pm, branch_verts, branch_faces=()):
    assert (len(branch_verts) + len(branch_faces)) % 2 == 0
    nd = len(pm.rho)
    v_flip = [0]*nd
    for v in branch_verts:
        d_v = next(d for d in range(nd) if pm.vert_of[d] == v)
        v_flip[d_v] = 1
    target = [0]*pm.nf
    for fid, cyc in enumerate(pm.faces):
        t = 1 if fid in branch_faces else 0
        for d in cyc:
            t ^= v_flip[pm.twin[d]]
        target[fid] = t
    assert sum(target) % 2 == 0

    parent = [-1]*pm.nf
    parent_dart = [-1]*pm.nf
    order = [0]
    parent[0] = 0
    for u in order:
        for d in pm.faces[u]:
            v = pm.face_of[pm.twin[d]]
            if parent[v] == -1:
                parent[v] = u
                parent_dart[v] = d
                order.append(v)
    assert len(order) == pm.nf
    mu = [0]*nd
    rem = list(target)
    for u in reversed(order[1:]):
        if rem[u] == 1:
            d = parent_dart[u]
            mu[d] ^= 1
            mu[pm.twin[d]] ^= 1
            rem[u] ^= 1
            rem[parent[u]] ^= 1
    assert all(r == 0 for r in rem)

    nc = 2 * nd
    rho_c = [0]*nc
    twin_c = [0]*nc
    for d in range(nd):
        for sh in (0, 1):
            rho_c[2*d + sh] = 2*pm.rho[d] + (sh ^ v_flip[d])
            twin_c[2*d + sh] = 2*pm.twin[d] + (sh ^ mu[d])
    seen = [False]*nc; nv_c = 0
    for x0 in range(nc):
        if seen[x0]: continue
        nv_c += 1; x = x0
        while not seen[x]: seen[x] = True; x = rho_c[x]
    seen = [False]*nc; nf_c = 0
    for x0 in range(nc):
        if seen[x0]: continue
        nf_c += 1; x = x0
        while not seen[x]: seen[x] = True; x = rho_c[twin_c[x]]
    chi_c = nv_c - (nc // 2) + nf_c
    g = (2 - chi_c) // 2
    assert chi_c == 4 - (len(branch_verts) + len(branch_faces)), f"chi_c={chi_c}"

    edges_ids = sorted(set(pm.dart_edge))
    bv_set = set(branch_verts)
    lifts = {}
    for e in edges_ids:
        d0 = next(d for d in range(nd) if pm.dart_edge[d] == e and pm.vert_of[d] in bv_set)
        x = 2*d0 + 0
        cyc = []
        while True:
            cyc.append(x)
            y = twin_c[x]
            v_head = pm.vert_of[y >> 1]
            if v_head in bv_set:
                x = y ^ 1
            else:
                x = rho_c[rho_c[y]]
            if x == 2*d0 + 0:
                break
        lifts[e] = cyc

    vert_c = [-1]*nc
    pos_c = [0]*nc
    v_deg_c = []
    for x0 in range(nc):
        if vert_c[x0] != -1: continue
        vid = len(v_deg_c); x = x0; k = 0
        while vert_c[x] == -1:
            vert_c[x] = vid; pos_c[x] = k; k += 1; x = rho_c[x]
        v_deg_c.append(k)

    def cross_sign_at_vertex(a_in, a_out, b_in, b_out):
        assert vert_c[a_in] == vert_c[a_out] == vert_c[b_in] == vert_c[b_out]
        if len({a_in, a_out, b_in, b_out}) < 4:
            raise ValueError("Shared dart!")
        L = v_deg_c[vert_c[a_in]]
        pa1, pa2, pb1, pb2 = pos_c[a_in], pos_c[a_out], pos_c[b_in], pos_c[b_out]
        qa2 = (pa2 - pa1) % L
        qb1 = (pb1 - pa1) % L
        qb2 = (pb2 - pa1) % L
        in_right = (0 < qb1 < qa2)
        out_right = (0 < qb2 < qa2)
        if in_right and not out_right: return +1
        if not in_right and out_right: return -1
        return 0

    visits = {}
    for e, cyc in lifts.items():
        vs = {}
        L = len(cyc)
        for i in range(L):
            d_in = twin_c[cyc[i]]
            d_out = cyc[(i + 1) % L]
            w = vert_c[d_in]
            assert w == vert_c[d_out]
            vs.setdefault(w, []).append((d_in, d_out))
        visits[e] = vs

    m = len(edges_ids)
    M = [[0]*m for _ in range(m)]
    for i, e in enumerate(edges_ids):
        for j, f in enumerate(edges_ids):
            if i == j: continue
            tot = 0
            for w in set(visits[e].keys()) & set(visits[f].keys()):
                for (a_in, a_out) in visits[e][w]:
                    for (b_in, b_out) in visits[f][w]:
                        tot += cross_sign_at_vertex(a_in, a_out, b_in, b_out)
            M[i][j] = tot
    return M, g

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
for name, idx in [("C_6 Type I (#0)", 0), ("C_6 Type II (#1)", 1), ("C_6 Type III (#5)", 5)]:
    ps = lines[idx][:6]; full_s = lines[idx][6]
    rho0, v_darts = build_c6_map(ps, full_s)
    pm0 = PlanarMap(rho0, [d ^ 1 for d in range(48)], [d >> 3 for d in range(48)])
    bverts = [pm0.vert_of[d1] for (d1, _) in v_darts]
    M, g = compute_double_cover_matrix(pm0, bverts)
    Mat = Matrix(M)
    print(f"\n=== {name} (g={g}, 2g={2*g}) ===")
    for row in M:
        print(" ", " ".join(f"{x:+2d}" for x in row))
    print(f"  rank = {Mat.rank()}, det = {Mat.det()}, nullspace = {[list(v) for v in Mat.nullspace()]}")
    from sympy.matrices.normalforms import smith_normal_form
    snf = smith_normal_form(Mat)
    print(f"  SNF diag = {[snf[i,i] for i in range(6)]}")
