import time
from itertools import combinations
from z3 import *

def fig8(a, b):
    edges = [(i, (i+1)%a) for i in range(a)]
    verts2 = [0] + list(range(a, a+b-1))
    edges += [(verts2[i], verts2[(i+1)%b]) for i in range(b)]
    return a+b-1, edges

def test_ablation(name, n_verts, edges, use_A=True, use_B=True, use_C=True, use_alt=True, use_side=True, use_corners=True, only_parity=False, timeout_ms=25000):
    t0 = time.time()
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

    def corner_cont_side(a, d_a, b, d_b):
        return Not(d_a == (d_b == sign_bool(a, b)))

    j_id = 0
    def add_jordan_curve(verts_on_J, arcs, corners):
        nonlocal j_id
        jid = j_id; j_id += 1
        (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
        side = {}
        for v in range(n_verts):
            if v not in verts_on_J:
                side[v] = Bool(f"sd_{jid}_{v}")

        if use_corners:
            for (a, d_a, b, d_b) in corners:
                cs = corner_cont_side(a, d_a, b, d_b)
                ua0, ua1 = edges[a]
                if ua1 not in verts_on_J: s.add(Implies(d_a, side[ua1] == cs))
                if ua0 not in verts_on_J: s.add(Implies(Not(d_a), side[ua0] == cs))
                ub0, ub1 = edges[b]
                if ub0 not in verts_on_J: s.add(Implies(d_b, side[ub0] == cs))
                if ub1 not in verts_on_J: s.add(Implies(Not(d_b), side[ub1] == cs))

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

            if only_parity:
                s.add((su != sv) == Xor(c1, Xor(c2, c3)))
                continue

            if use_side:
                s.add(Implies(And(Not(c1), Not(c2), Not(c3)), su == sv))
                if not adj[h][e1]: s.add(Implies(And(c1, Not(c2), Not(c3)), And(su == Not(sg1), sv == sg1)))
                if not adj[h][e2]: s.add(Implies(And(c2, Not(c1), Not(c3)), And(su == Not(sg2), sv == sg2)))
                if not adj[h][e3]: s.add(Implies(And(c3, Not(c1), Not(c2)), And(su == Not(sg3), sv == sg3)))
            if use_alt:
                if not adj[h][e1] and not adj[h][e2]:
                    s.add(Implies(And(c1, c2, Not(c3)), And(sg1 != sg2, (su == sv) if use_side else BoolVal(True),
                                                            If(bef(h, e1, e2), su == Not(sg1), su == Not(sg2)) if use_side else BoolVal(True))))
                if not adj[h][e1] and not adj[h][e3]:
                    s.add(Implies(And(c1, c3, Not(c2)), And(sg1 != sg3, (su == sv) if use_side else BoolVal(True),
                                                            If(bef(h, e1, e3), su == Not(sg1), su == Not(sg3)) if use_side else BoolVal(True))))
                if not adj[h][e2] and not adj[h][e3]:
                    s.add(Implies(And(c2, c3, Not(c1)), And(sg2 != sg3, (su == sv) if use_side else BoolVal(True),
                                                            If(bef(h, e2, e3), su == Not(sg2), su == Not(sg3)) if use_side else BoolVal(True))))
                if not adj[h][e1] and not adj[h][e2] and not adj[h][e3]:
                    b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
                    all3 = And(c1, c2, c3)
                    mid1 = (b12 != b13); mid2 = (b12 == b23); mid3 = (b13 != b23)
                    s.add(Implies(And(all3, mid1), And(sg1 != sg2, sg1 != sg3)))
                    s.add(Implies(And(all3, mid2), And(sg2 != sg1, sg2 != sg3)))
                    s.add(Implies(And(all3, mid3), And(sg3 != sg1, sg3 != sg2)))
                    if use_side:
                        first1 = And(b12, b13); first2 = And(Not(b12), b23); first3 = And(Not(b13), Not(b23))
                        s.add(Implies(And(all3, first1), And(su == Not(sg1), sv == sg1)))
                        s.add(Implies(And(all3, first2), And(su == Not(sg2), sv == sg2)))
                        s.add(Implies(And(all3, first3), And(su == Not(sg3), sv == sg3)))

    if use_A:
        for e1, e2, e3 in combinations(range(m), 3):
            if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
                d1 = bef(e1, e3, e2); d2 = bef(e2, e1, e3); d3 = bef(e3, e2, e1)
                add_jordan_curve(set(),
                    [(e1, d1, lambda h, e1=e1, e2=e2, e3=e3: between(e1, h, e3, e2)),
                     (e2, d2, lambda h, e1=e1, e2=e2, e3=e3: between(e2, h, e1, e3)),
                     (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e2, e1))],
                    [(e1, d1, e2, d2), (e2, d2, e3, d3), (e3, d3, e1, d1)])
    if use_B:
        for e1, e2 in combinations(range(m), 2):
            common = set(edges[e1]) & set(edges[e2])
            if len(common) != 1: continue
            v = next(iter(common))
            away1 = (edges[e1][0] == v); away2 = (edges[e2][0] == v)
            for e3 in range(m):
                if adj[e3][e1] or adj[e3][e2]: continue
                d1 = BoolVal(away1); d3 = bef(e3, e1, e2); d2 = BoolVal(not away2)
                cf1 = (lambda h, e1=e1, e3=e3, a1=away1: bef(e1, h, e3) if a1 else bef(e1, e3, h))
                cf2 = (lambda h, e2=e2, e3=e3, a2=away2: bef(e2, h, e3) if a2 else bef(e2, e3, h))
                cf3 = (lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e1, e2))
                add_jordan_curve({v}, [(e1, d1, cf1), (e3, d3, cf3), (e2, d2, cf2)],
                                 [(e1, d1, e3, d3), (e3, d3, e2, d2)])
    if use_C:
        for e2 in range(m):
            v1, v2 = edges[e2]
            inc1 = [e for e in range(m) if e != e2 and v1 in edges[e]]
            inc2 = [e for e in range(m) if e != e2 and v2 in edges[e]]
            for e1 in inc1:
                for e3 in inc2:
                    if adj[e1][e3]: continue
                    to_v1 = (edges[e1][1] == v1); from_v2 = (edges[e3][0] == v2)
                    d1 = BoolVal(to_v1); d2 = BoolVal(True); d3 = BoolVal(from_v2)
                    cf1 = (lambda h, e1=e1, e3=e3, tv1=to_v1: bef(e1, e3, h) if tv1 else bef(e1, h, e3))
                    cf2 = (lambda h: BoolVal(True))
                    cf3 = (lambda h, e1=e1, e3=e3, fv2=from_v2: bef(e3, h, e1) if fv2 else bef(e3, e1, h))
                    add_jordan_curve({v1, v2}, [(e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3)],
                                     [(e3, d3, e1, d1)])

    if S: s.add(S[next(iter(S))] == True)
    res = s.check()
    print(f"{name:34s}: J={j_id:3d} -> {str(res):7s} in {time.time()-t0:.2f}s", flush=True)

nv, ed = fig8(6, 6)
test_ablation("C6·C6 ONLY Case C (P_4)", nv, ed, use_A=False, use_B=False, use_C=True)
test_ablation("C6·C6 ONLY Case B (2adj+1cr)", nv, ed, use_A=False, use_B=True, use_C=False)
test_ablation("C6·C6 ONLY Case A (3 mutual cr)", nv, ed, use_A=True, use_B=False, use_C=False)
test_ablation("C6·C6 Case B + C (NO Case A!)", nv, ed, use_A=False, use_B=True, use_C=True)
test_ablation("C6·C6 Case A + C", nv, ed, use_A=True, use_B=False, use_C=True)
test_ablation("C6·C6 Case A + B", nv, ed, use_A=True, use_B=True, use_C=False)
test_ablation("C6·C6 A+B+C ONLY PARITY+CORNERS", nv, ed, use_A=True, use_B=True, use_C=True, only_parity=True)
test_ablation("C6·C6 B+C ONLY PARITY+CORNERS", nv, ed, use_A=False, use_B=True, use_C=True, only_parity=True)
