import time
from itertools import combinations
from z3 import *

def fig8(a, b):
    edges = [(i, (i+1)%a) for i in range(a)]
    verts2 = [0] + list(range(a, a+b-1))
    edges += [(verts2[i], verts2[(i+1)%b]) for i in range(b)]
    return a+b-1, edges

def test_sub_AC(name, a, b, filter_A, filter_C, A_no_corners=False, A_only_alt=False, C_only_parity=False, fix_c6_idx=None, timeout_ms=30000):
    t0 = time.time()
    n_verts, edges = fig8(a, b)
    m = len(edges)
    adj = [[False]*m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i == j or (set(edges[i]) & set(edges[j])):
                adj[i][j] = True
    non_adj = [[j for j in range(m) if not adj[i][j]] for i in range(m)]

    s = Solver()
    s.set("timeout", timeout_ms)

    S = {}
    for i in range(m):
        for j in range(i+1, m):
            if not adj[i][j]:
                S[(i, j)] = Bool(f"s_{i}_{j}")
    def sign_bool(x, y):
        return S[(x, y)] if x < y else Not(S[(y, x)])

    B = {}
    for e in range(m):
        na = non_adj[e]
        for idx1 in range(len(na)):
            for idx2 in range(idx1+1, len(na)):
                f, g = na[idx1], na[idx2]
                B[(e, f, g)] = Bool(f"b_{e}_{f}_{g}")
    def bef(e, f, g):
        return B[(e, f, g)] if f < g else Not(B[(e, g, f)])

    for e in range(m):
        na = non_adj[e]
        for f, g, h in combinations(na, 3):
            bfg, bgh, bfh = bef(e, f, g), bef(e, g, h), bef(e, f, h)
            s.add(Or(Not(bfg), Not(bgh), bfh))
            s.add(Or(bfg, bgh, Not(bfh)))

    # Optional: fix C_6 drawing from c6_all.txt!
    if fix_c6_idx is not None and a == 6:
        lines = [list(map(int, l.split())) for l in open('.scratch/thrackle57/c6_all.txt')]
        ps = lines[fix_c6_idx][:6]; full_s = lines[fix_c6_idx][6]
        cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
        edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
        perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
        # Fix crossing signs of C_6:
        # Note: in build_c6_map, (full_s >> c) & 1 sets rho[a]=x,rho[x]=b,rho[b]=y,rho[y]=a.
        # Check whether (full_s >> c)&1 corresponds to s(i,j)=True or False (doesn't matter if we test both mirror images; actually Type I,II,III are self-mirror up to flip!).
        for c, (i, j) in enumerate(cross_pairs):
            s.add(S[(i, j)] == bool((full_s >> c) & 1))
        for e in range(6):
            order = []
            for k in range(3):
                cid = edge_cids[e][perms3[ps[e]][k]]
                other = cross_pairs[cid][1] if cross_pairs[cid][0] == e else cross_pairs[cid][0]
                order.append(other)
            s.add(bef(e, order[0], order[1]))
            s.add(bef(e, order[1], order[2]))

    def between(e, x, u, v):
        return bef(e, u, x) == bef(e, x, v)
    def corner_cont_side(x, d_x, y, d_y):
        return Not(d_x == (d_y == sign_bool(x, y)))

    j_id = 0
    def add_jordan(verts_on_J, arcs, corners, no_corners=False, only_alt=False, only_par=False):
        nonlocal j_id
        jid = j_id; j_id += 1
        (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
        side = {v: Bool(f"sd_{jid}_{v}") for v in range(n_verts) if v not in verts_on_J}
        if not no_corners and not only_alt:
            for (x, d_x, y, d_y) in corners:
                cs = corner_cont_side(x, d_x, y, d_y)
                ux0, ux1 = edges[x]
                if ux1 not in verts_on_J: s.add(Implies(d_x, side[ux1] == cs))
                if ux0 not in verts_on_J: s.add(Implies(Not(d_x), side[ux0] == cs))
                uy0, uy1 = edges[y]
                if uy0 not in verts_on_J: s.add(Implies(d_y, side[uy0] == cs))
                if uy1 not in verts_on_J: s.add(Implies(Not(d_y), side[uy1] == cs))
        for h in range(m):
            if h in (e1, e2, e3): continue
            u, v = edges[h]
            if u in verts_on_J or v in verts_on_J: continue
            c1 = BoolVal(False) if adj[h][e1] else cf1(h)
            c2 = BoolVal(False) if adj[h][e2] else cf2(h)
            c3 = BoolVal(False) if adj[h][e3] else cf3(h)
            sg1 = BoolVal(False) if adj[h][e1] else (d1 == sign_bool(e1, h))
            sg2 = BoolVal(False) if adj[h][e2] else (d2 == sign_bool(e2, h))
            sg3 = BoolVal(False) if adj[h][e3] else (d3 == sign_bool(e3, h))
            su, sv = side[u], side[v]
            if only_par:
                s.add((su != sv) == Xor(c1, Xor(c2, c3)))
                continue
            if not only_alt:
                s.add(Implies(And(Not(c1), Not(c2), Not(c3)), su == sv))
                if not adj[h][e1]: s.add(Implies(And(c1, Not(c2), Not(c3)), And(su == Not(sg1), sv == sg1)))
                if not adj[h][e2]: s.add(Implies(And(c2, Not(c1), Not(c3)), And(su == Not(sg2), sv == sg2)))
                if not adj[h][e3]: s.add(Implies(And(c3, Not(c1), Not(c2)), And(su == Not(sg3), sv == sg3)))
            if not adj[h][e1] and not adj[h][e2]:
                cond = sg1 != sg2 if only_alt else And(sg1 != sg2, su == sv, If(bef(h, e1, e2), su == Not(sg1), su == Not(sg2)))
                s.add(Implies(And(c1, c2, Not(c3)), cond))
            if not adj[h][e1] and not adj[h][e3]:
                cond = sg1 != sg3 if only_alt else And(sg1 != sg3, su == sv, If(bef(h, e1, e3), su == Not(sg1), su == Not(sg3)))
                s.add(Implies(And(c1, c3, Not(c2)), cond))
            if not adj[h][e2] and not adj[h][e3]:
                cond = sg2 != sg3 if only_alt else And(sg2 != sg3, su == sv, If(bef(h, e2, e3), su == Not(sg2), su == Not(sg3)))
                s.add(Implies(And(c2, c3, Not(c1)), cond))
            if not adj[h][e1] and not adj[h][e2] and not adj[h][e3]:
                b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
                all3 = And(c1, c2, c3)
                mid1 = (b12 != b13); mid2 = (b12 == b23); mid3 = (b13 != b23)
                s.add(Implies(And(all3, mid1), And(sg1 != sg2, sg1 != sg3)))
                s.add(Implies(And(all3, mid2), And(sg2 != sg1, sg2 != sg3)))
                s.add(Implies(And(all3, mid3), And(sg3 != sg1, sg3 != sg2)))
                if not only_alt:
                    first1 = And(b12, b13); first2 = And(Not(b12), b23); first3 = And(Not(b13), Not(b23))
                    s.add(Implies(And(all3, first1), And(su == Not(sg1), sv == sg1)))
                    s.add(Implies(And(all3, first2), And(su == Not(sg2), sv == sg2)))
                    s.add(Implies(And(all3, first3), And(su == Not(sg3), sv == sg3)))

    for e1, e2, e3 in combinations(range(m), 3):
        if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
            if not filter_A(e1, e2, e3): continue
            d1 = bef(e1, e3, e2); d2 = bef(e2, e1, e3); d3 = bef(e3, e2, e1)
            add_jordan(set(),
                [(e1, d1, lambda h, e1=e1, e2=e2, e3=e3: between(e1, h, e3, e2)),
                 (e2, d2, lambda h, e1=e1, e2=e2, e3=e3: between(e2, h, e1, e3)),
                 (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e2, e1))],
                [(e1, d1, e2, d2), (e2, d2, e3, d3), (e3, d3, e1, d1)],
                no_corners=A_no_corners, only_alt=A_only_alt)

    for e2 in range(m):
        v1, v2 = edges[e2]
        inc1 = [e for e in range(m) if e != e2 and v1 in edges[e]]
        inc2 = [e for e in range(m) if e != e2 and v2 in edges[e]]
        for e1 in inc1:
            for e3 in inc2:
                if adj[e1][e3]: continue
                if not filter_C(e1, e2, e3): continue
                to_v1 = (edges[e1][1] == v1); from_v2 = (edges[e3][0] == v2)
                d1 = BoolVal(to_v1); d2 = BoolVal(True); d3 = BoolVal(from_v2)
                cf1 = (lambda h, e1=e1, e3=e3, tv1=to_v1: bef(e1, e3, h) if tv1 else bef(e1, h, e3))
                cf2 = (lambda h: BoolVal(True))
                cf3 = (lambda h, e1=e1, e3=e3, fv2=from_v2: bef(e3, h, e1) if fv2 else bef(e3, e1, h))
                add_jordan({v1, v2}, [(e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3)],
                           [(e3, d3, e1, d1)], only_par=C_only_parity)

    if fix_c6_idx is None and S:
        s.add(S[next(iter(S))] == True)
    res = s.check()
    print(f"{name:40s}: J={j_id:3d} -> {str(res):7s} in {time.time()-t0:.2f}s", flush=True)

ALL = lambda x, y, z: True
# For C_6 · C_6: edges 0..5 are Cycle 1, edges 6..11 are Cycle 2!
in_same = lambda x, y, z: (max(x,y,z) < 6) or (min(x,y,z) >= 6)
cross_v0 = lambda x, y, z: not in_same(x, y, z)
only_c1_A = lambda x, y, z: max(x,y,z) < 6
mix_A = lambda x, y, z: not in_same(x, y, z)

test_sub_AC("C6·C6 A(all) + C(within cycles ONLY)", 6, 6, ALL, in_same)
test_sub_AC("C6·C6 A(all) + C(cross v0 ONLY)", 6, 6, ALL, cross_v0)
test_sub_AC("C6·C6 A(within ONLY) + C(all)", 6, 6, in_same, ALL)
test_sub_AC("C6·C6 A(mixed ONLY) + C(all)", 6, 6, mix_A, ALL)
test_sub_AC("C6·C6 A(ONLY ALT, no side!) + C(all)", 6, 6, ALL, ALL, A_only_alt=True)
test_sub_AC("C6·C6 A(no corners) + C(all)", 6, 6, ALL, ALL, A_no_corners=True)
test_sub_AC("C6·C6 A(all) + C(ONLY PARITY!)", 6, 6, ALL, ALL, C_only_parity=True)
