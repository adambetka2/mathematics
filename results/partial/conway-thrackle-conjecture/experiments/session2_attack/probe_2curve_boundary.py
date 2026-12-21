import time
from itertools import combinations
from z3 import *

def fig8(a, b):
    edges = [(i, (i+1)%a) for i in range(a)]
    verts2 = [0] + list(range(a, a+b-1))
    edges += [(verts2[i], verts2[(i+1)%b]) for i in range(b)]
    return a+b-1, edges

def run_boundary(fix_c6_idx=0):
    a, b = 6, 6
    n_verts, edges = fig8(a, b)
    m = len(edges)
    adj = [[i == j or bool(set(edges[i]) & set(edges[j])) for j in range(m)] for i in range(m)]
    non_adj = [[j for j in range(m) if not adj[i][j]] for i in range(m)]

    s = Solver()
    S = {(i, j): Bool(f"s_{i}_{j}") for i in range(m) for j in range(i+1, m) if not adj[i][j]}
    def sign_bool(x, y): return S[(x, y)] if x < y else Not(S[(y, x)])
    B = {}
    for e in range(m):
        na = non_adj[e]
        for idx1 in range(len(na)):
            for idx2 in range(idx1+1, len(na)):
                B[(e, na[idx1], na[idx2])] = Bool(f"b_{e}_{na[idx1]}_{na[idx2]}")
    def bef(e, f, g): return B[(e, f, g)] if f < g else Not(B[(e, g, f)])

    for e in range(m):
        for f, g, h in combinations(non_adj[e], 3):
            bfg, bgh, bfh = bef(e, f, g), bef(e, g, h), bef(e, f, h)
            s.add(Or(Not(bfg), Not(bgh), bfh))
            s.add(Or(bfg, bgh, Not(bfh)))

    lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
    ps = lines[fix_c6_idx][:6]; full_s = lines[fix_c6_idx][6]
    cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
    edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
    perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
    for c, (i, j) in enumerate(cross_pairs):
        s.add(S[(i, j)] == bool((full_s >> c) & 1))
    for e in range(6):
        order = [cross_pairs[edge_cids[e][perms3[ps[e]][k]]][1] if cross_pairs[edge_cids[e][perms3[ps[e]][k]]][0] == e
                 else cross_pairs[edge_cids[e][perms3[ps[e]][k]]][0] for k in range(3)]
        s.add(bef(e, order[0], order[1]), bef(e, order[1], order[2]))

    def between(e, x, u, v): return bef(e, u, x) == bef(e, x, v)
    def corner_cont_side(x, d_x, y, d_y): return Not(d_x == (d_y == sign_bool(x, y)))

    named = {}
    j_id = 0
    def add_jordan(label, verts_on_J, arcs, corners, direct=True):
        nonlocal j_id
        jid = j_id; j_id += 1
        (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
        side = {v: Bool(f"sd_{jid}_{v}") for v in range(n_verts) if v not in verts_on_J}
        clauses = []
        for (x, d_x, y, d_y) in corners:
            cs = corner_cont_side(x, d_x, y, d_y)
            ux0, ux1 = edges[x]
            if ux1 not in verts_on_J: clauses.append(Implies(d_x, side[ux1] == cs))
            if ux0 not in verts_on_J: clauses.append(Implies(Not(d_x), side[ux0] == cs))
            uy0, uy1 = edges[y]
            if uy0 not in verts_on_J: clauses.append(Implies(d_y, side[uy0] == cs))
            if uy1 not in verts_on_J: clauses.append(Implies(Not(d_y), side[uy1] == cs))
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
            clauses.append(Implies(And(Not(c1), Not(c2), Not(c3)), su == sv))
            if not adj[h][e1]: clauses.append(Implies(And(c1, Not(c2), Not(c3)), And(su == Not(sg1), sv == sg1)))
            if not adj[h][e2]: clauses.append(Implies(And(c2, Not(c1), Not(c3)), And(su == Not(sg2), sv == sg2)))
            if not adj[h][e3]: clauses.append(Implies(And(c3, Not(c1), Not(c2)), And(su == Not(sg3), sv == sg3)))
            if not adj[h][e1] and not adj[h][e2]:
                clauses.append(Implies(And(c1, c2, Not(c3)), And(sg1 != sg2, su == sv, If(bef(h, e1, e2), su == Not(sg1), su == Not(sg2)))))
            if not adj[h][e1] and not adj[h][e3]:
                clauses.append(Implies(And(c1, c3, Not(c2)), And(sg1 != sg3, su == sv, If(bef(h, e1, e3), su == Not(sg1), su == Not(sg3)))))
            if not adj[h][e2] and not adj[h][e3]:
                clauses.append(Implies(And(c2, c3, Not(c1)), And(sg2 != sg3, su == sv, If(bef(h, e2, e3), su == Not(sg2), su == Not(sg3)))))
            if not adj[h][e1] and not adj[h][e2] and not adj[h][e3]:
                b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
                all3 = And(c1, c2, c3)
                mid1 = (b12 != b13); mid2 = (b12 == b23); mid3 = (b13 != b23)
                clauses.append(Implies(And(all3, mid1), And(sg1 != sg2, sg1 != sg3)))
                clauses.append(Implies(And(all3, mid2), And(sg2 != sg1, sg2 != sg3)))
                clauses.append(Implies(And(all3, mid3), And(sg3 != sg1, sg3 != sg2)))
                first1 = And(b12, b13); first2 = And(Not(b12), b23); first3 = And(Not(b13), Not(b23))
                clauses.append(Implies(And(all3, first1), And(su == Not(sg1), sv == sg1)))
                clauses.append(Implies(And(all3, first2), And(su == Not(sg2), sv == sg2)))
                clauses.append(Implies(And(all3, first3), And(su == Not(sg3), sv == sg3)))
        if direct:
            s.add(And(*clauses))
        else:
            p = Bool(f"G_{label}")
            named[label] = p
            s.add(Implies(p, And(*clauses)))

    # Base: A_2_1 + A_1_2 + C2
    for e1, e2, e3 in combinations(range(m), 3):
        if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
            c1 = (e1 < 6) + (e2 < 6) + (e3 < 6)
            d1 = bef(e1, e3, e2); d2 = bef(e2, e1, e3); d3 = bef(e3, e2, e1)
            add_jordan(f"A_{e1}_{e2}_{e3}", set(),
                [(e1, d1, lambda h, e1=e1, e2=e2, e3=e3: between(e1, h, e3, e2)),
                 (e2, d2, lambda h, e1=e1, e2=e2, e3=e3: between(e2, h, e1, e3)),
                 (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e2, e1))],
                [(e1, d1, e2, d2), (e2, d2, e3, d3), (e3, d3, e1, d1)],
                direct=(c1 in (1, 2)))

    for i in range(6):
        e1 = 6 + i; e2 = 6 + (i+1)%6; e3 = 6 + (i+2)%6
        v1, v2 = edges[e2]
        to_v1 = (edges[e1][1] == v1); from_v2 = (edges[e3][0] == v2)
        d1 = BoolVal(to_v1); d2 = BoolVal(True); d3 = BoolVal(from_v2)
        cf1 = (lambda h, e1=e1, e3=e3, tv1=to_v1: bef(e1, e3, h) if tv1 else bef(e1, h, e3))
        cf2 = (lambda h: BoolVal(True))
        cf3 = (lambda h, e1=e1, e3=e3, fv2=from_v2: bef(e3, h, e1) if fv2 else bef(e3, e1, h))
        add_jordan(f"C2_{i}", {v1, v2}, [(e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3)], [(e3, d3, e1, d1)], direct=True)

    print("Gated curves:", list(named.keys()))
    for subset in [
        [],
        ["A_0_2_4"],
        ["A_1_3_5"],
        ["A_0_2_4", "A_1_3_5"],
        ["A_6_8_10"],
        ["A_7_9_11"],
        ["A_6_8_10", "A_7_9_11"],
        ["A_0_2_4", "A_6_8_10"],
        ["A_0_2_4", "A_7_9_11"],
        ["A_1_3_5", "A_6_8_10"],
        ["A_1_3_5", "A_7_9_11"],
    ]:
        t0 = time.time()
        r = s.check(*[named[k] for k in subset])
        print(f"  + {str(subset):28s} -> {str(r):6s} in {time.time()-t0:.2f}s", flush=True)

    # Also print a model of Base (empty subset) and see its S matrix and C_2 crossings!
    if s.check() == sat:
        M = s.model()
        print("\n=== SAT MODEL OF BASE (A_2_1 + A_1_2 + C2) ===")
        for j in range(6):
            f = 6 + j
            row = []
            tot = 0
            for i in range(6):
                if adj[i][f]: row.append(" .")
                else:
                    v = 1 if is_true(M[S[(i, f)]]) else -1
                    row.append(f"{v:+d}")
                    tot += v
            print(f"  f_{j} {edges[f]}: {' '.join(row)} | Delta_w = {tot:+d}")
        print("C2 internal signs:")
        for i in range(6):
            for j in range(i+2, 6):
                if not adj[6+i][6+j]:
                    v = 1 if is_true(M[S[(6+i, 6+j)]]) else -1
                    print(f"  S(f_{i},f_{j})={v:+d}", end="")
            print()

run_boundary(0)
