import time
from itertools import combinations, permutations
from z3 import *

def solve_thrackle_jordan4(name, n_verts, edges, fix_c6=None, check_core=False):
    t0 = time.time()
    m = len(edges)
    adj = [[False]*m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i == j or (set(edges[i]) & set(edges[j])):
                adj[i][j] = True
    non_adj = [[j for j in range(m) if not adj[i][j]] for i in range(m)]

    s = Solver()
    S = {}
    for i in range(m):
        for j in range(i+1, m):
            if not adj[i][j]:
                S[(i, j)] = Bool(f"s_{i}_{j}")
    def sign_bool(a, b):
        return S[(a, b)] if a < b else Not(S[(b, a)])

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

    def between(e, x, a, b):
        return bef(e, a, x) == bef(e, x, b)

    def add_alternation(h, e1, c1, d1, e2, c2, d2, e3, c3, d3):
        sg1 = (d1 == sign_bool(e1, h))
        sg2 = (d2 == sign_bool(e2, h))
        sg3 = (d3 == sign_bool(e3, h))
        s.add(Implies(And(c1, c2, Not(c3)), sg1 != sg2))
        s.add(Implies(And(c1, c3, Not(c2)), sg1 != sg3))
        s.add(Implies(And(c2, c3, Not(c1)), sg2 != sg3))
        b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
        mid1 = (b12 != b13)
        mid2 = (b12 == b23)
        mid3 = (b13 != b23)
        all3 = And(c1, c2, c3)
        s.add(Implies(And(all3, mid1), And(sg1 != sg2, sg1 != sg3)))
        s.add(Implies(And(all3, mid2), And(sg2 != sg1, sg2 != sg3)))
        s.add(Implies(And(all3, mid3), And(sg3 != sg1, sg3 != sg2)))

    j_id = 0
    def add_jordan_curve(verts_on_J, arcs):
        nonlocal j_id
        jid = j_id; j_id += 1
        (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
        side = {}
        for v in range(n_verts):
            if v not in verts_on_J:
                side[v] = Bool(f"sd_{jid}_{v}")
        for h in range(m):
            if h in (e1, e2, e3): continue
            u, v = edges[h]
            if adj[h][e1] or adj[h][e2] or adj[h][e3]: continue
            c1 = cf1(h); c2 = cf2(h); c3 = cf3(h)
            add_alternation(h, e1, c1, d1, e2, c2, d2, e3, c3, d3)
            sg1 = (d1 == sign_bool(e1, h))
            sg2 = (d2 == sign_bool(e2, h))
            sg3 = (d3 == sign_bool(e3, h))
            su, sv = side[u], side[v]
            s.add(Implies(And(Not(c1), Not(c2), Not(c3)), su == sv))
            s.add(Implies(And(c1, Not(c2), Not(c3)), And(su == Not(sg1), sv == sg1)))
            s.add(Implies(And(c2, Not(c1), Not(c3)), And(su == Not(sg2), sv == sg2)))
            s.add(Implies(And(c3, Not(c1), Not(c2)), And(su == Not(sg3), sv == sg3)))
            s.add(Implies(And(c1, c2, Not(c3)), And(su == sv, If(bef(h, e1, e2), su == Not(sg1), su == Not(sg2)))))
            s.add(Implies(And(c1, c3, Not(c2)), And(su == sv, If(bef(h, e1, e3), su == Not(sg1), su == Not(sg3)))))
            s.add(Implies(And(c2, c3, Not(c1)), And(su == sv, If(bef(h, e2, e3), su == Not(sg2), su == Not(sg3)))))
            b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
            first1 = And(b12, b13)
            first2 = And(Not(b12), b23)
            first3 = And(Not(b13), Not(b23))
            s.add(Implies(And(c1, c2, c3, first1), And(su == Not(sg1), sv == sg1)))
            s.add(Implies(And(c1, c2, c3, first2), And(su == Not(sg2), sv == sg2)))
            s.add(Implies(And(c1, c2, c3, first3), And(su == Not(sg3), sv == sg3)))

    cnt_A = cnt_B = cnt_C = 0
    for e1, e2, e3 in combinations(range(m), 3):
        if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
            cnt_A += 1
            d1 = bef(e1, e3, e2)
            d2 = bef(e2, e1, e3)
            d3 = bef(e3, e2, e1)
            add_jordan_curve(set(), [
                (e1, d1, lambda h, e1=e1, e2=e2, e3=e3: between(e1, h, e3, e2)),
                (e2, d2, lambda h, e1=e1, e2=e2, e3=e3: between(e2, h, e1, e3)),
                (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e2, e1)),
            ])
    for e1, e2 in combinations(range(m), 2):
        common = set(edges[e1]) & set(edges[e2])
        if len(common) != 1: continue
        v = next(iter(common))
        away1 = (edges[e1][0] == v)
        away2 = (edges[e2][0] == v)
        for e3 in range(m):
            if adj[e3][e1] or adj[e3][e2]: continue
            cnt_B += 1
            d1 = BoolVal(away1)
            d3 = bef(e3, e1, e2)
            d2 = BoolVal(not away2)
            cf1 = (lambda h, e1=e1, e3=e3, a1=away1: bef(e1, h, e3) if a1 else bef(e1, e3, h))
            cf2 = (lambda h, e2=e2, e3=e3, a2=away2: bef(e2, h, e3) if a2 else bef(e2, e3, h))
            cf3 = (lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e1, e2))
            add_jordan_curve({v}, [(e1, d1, cf1), (e3, d3, cf3), (e2, d2, cf2)])

    for e2 in range(m):
        v1, v2 = edges[e2]
        inc1 = [e for e in range(m) if e != e2 and v1 in edges[e]]
        inc2 = [e for e in range(m) if e != e2 and v2 in edges[e]]
        for e1 in inc1:
            for e3 in inc2:
                if adj[e1][e3]: continue
                cnt_C += 1
                to_v1 = (edges[e1][1] == v1)
                from_v2 = (edges[e3][0] == v2)
                d1 = BoolVal(to_v1)
                d2 = BoolVal(True)
                d3 = BoolVal(from_v2)
                cf1 = (lambda h, e1=e1, e3=e3, tv1=to_v1: bef(e1, e3, h) if tv1 else bef(e1, h, e3))
                cf2 = (lambda h: BoolVal(True))
                cf3 = (lambda h, e1=e1, e3=e3, fv2=from_v2: bef(e3, h, e1) if fv2 else bef(e3, e1, h))
                add_jordan_curve({v1, v2}, [(e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3)])

    if S:
        first_pair = next(iter(S))
        s.add(S[first_pair] == True)

    res = s.check()
    print(f"{name:14s} (V={n_verts:2d}, E={m:2d}, J={cnt_A}+{cnt_B}+{cnt_C}={j_id:4d}): {str(res):6s} in {time.time()-t0:.2f}s")
    return res, s

solve_thrackle_jordan4("C_4", 4, [(0,1),(1,2),(2,3),(3,0)])
solve_thrackle_jordan4("C_5", 5, [(0,1),(1,2),(2,3),(3,4),(4,0)])
solve_thrackle_jordan4("C_6", 6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)])
solve_thrackle_jordan4("C_3·C_3", 5, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)])
solve_thrackle_jordan4("C_3·C_5", 7, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6),(6,0)])
solve_thrackle_jordan4("C_5·C_5", 9, [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6),(6,7),(7,8),(8,0)])
c6c6_edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(6,7),(7,8),(8,9),(9,10),(10,0)]
solve_thrackle_jordan4("C_6·C_6", 11, c6c6_edges)
