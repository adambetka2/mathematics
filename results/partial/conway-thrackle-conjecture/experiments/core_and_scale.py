import time
from itertools import combinations
from z3 import *

def fig8(a, b):
    edges = [(i, (i+1)%a) for i in range(a)]
    verts2 = [0] + list(range(a, a+b-1))
    edges += [(verts2[i], verts2[(i+1)%b]) for i in range(b)]
    return a+b-1, edges

def build_solver_AC(n_verts, edges, track=False, timeout_ms=60000):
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

    tags = []
    j_id = 0
    def add_jordan(tag_name, verts_on_J, arcs, corners):
        nonlocal j_id
        jid = j_id; j_id += 1
        (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
        side = {v: Bool(f"sd_{jid}_{v}") for v in range(n_verts) if v not in verts_on_J}
        clauses = []
        for (a, d_a, b, d_b) in corners:
            cs = corner_cont_side(a, d_a, b, d_b)
            ua0, ua1 = edges[a]
            if ua1 not in verts_on_J: clauses.append(Implies(d_a, side[ua1] == cs))
            if ua0 not in verts_on_J: clauses.append(Implies(Not(d_a), side[ua0] == cs))
            ub0, ub1 = edges[b]
            if ub0 not in verts_on_J: clauses.append(Implies(d_b, side[ub0] == cs))
            if ub1 not in verts_on_J: clauses.append(Implies(Not(d_b), side[ub1] == cs))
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
        if track:
            p = Bool(tag_name)
            tags.append((p, tag_name))
            s.add(Implies(p, And(clauses)))
        else:
            s.add(clauses)

    # Case A
    for e1, e2, e3 in combinations(range(m), 3):
        if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
            d1 = bef(e1, e3, e2); d2 = bef(e2, e1, e3); d3 = bef(e3, e2, e1)
            add_jordan(f"A_{e1}_{e2}_{e3}", set(),
                [(e1, d1, lambda h, e1=e1, e2=e2, e3=e3: between(e1, h, e3, e2)),
                 (e2, d2, lambda h, e1=e1, e2=e2, e3=e3: between(e2, h, e1, e3)),
                 (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e2, e1))],
                [(e1, d1, e2, d2), (e2, d2, e3, d3), (e3, d3, e1, d1)])

    # Case C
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
                add_jordan(f"C_{e1}_{e2}_{e3}", {v1, v2}, [(e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3)],
                           [(e3, d3, e1, d1)])

    if S: s.add(S[next(iter(S))] == True)
    return s, tags

# 1. Extract minimal UNSAT core of Case A + C on C_6 · C_6!
t0 = time.time()
nv, ed = fig8(6, 6)
s, tags = build_solver_AC(nv, ed, track=True)
assumps = [p for p, _ in tags]
res = s.check(assumps)
core = s.unsat_core()
print(f"C6·C6 initial UNSAT core size: {len(core)} / {len(tags)} ({res}, {time.time()-t0:.2f}s)", flush=True)
# Greedy minimize core!
cur = list(core)
for item in list(core):
    trial = [x for x in cur if x is not item]
    if s.check(trial) == unsat:
        cur = trial
print(f"C6·C6 MINIMAL UNSAT core size: {len(cur)} (elapsed {time.time()-t0:.2f}s):", flush=True)
names = sorted([str(x) for x in cur])
c_tags = [x for x in names if x.startswith("C_")]
a_tags = [x for x in names if x.startswith("A_")]
print(f"  Case C ({len(c_tags)}): {c_tags}")
print(f"  Case A ({len(a_tags)}): {a_tags}")
