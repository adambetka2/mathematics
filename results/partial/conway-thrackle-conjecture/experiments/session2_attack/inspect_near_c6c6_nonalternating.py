# Check C_6 + P_3 + P_3 with NON-ALTERNATING v0 cyclic order AND exact chi = 2:
# What is the minimum number of crossings AFTER f2 cap f3 (edges 8 and 11)?
# And print the EXACT planar map, face locations of vertices, and Seifert smoothing!
from itertools import combinations, permutations
from z3 import *

edges = [(i, (i+1)%6) for i in range(6)] + [(0,6),(6,7),(7,8),(0,9),(9,10),(10,11)]
colors = [0,1,0,1,0,1, 1,0,1, 1,0,1] # v0=A(0), 6=B(1), 7=A(0), 8=B(1), 9=B(1), 10=A(0), 11=B(1)
nv = 12; m = 12
adj = [[i == j or bool(set(edges[i]) & set(edges[j])) for j in range(m)] for i in range(m)]
non_adj = [[j for j in range(m) if not adj[i][j]] for i in range(m)]

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
ps = lines[0][:6]; full_s = lines[0][6]
cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

s = Solver()
S = {(i, j): Bool(f"s_{i}_{j}") for i in range(m) for j in range(i+1, m) if not adj[i][j]}
def sb(x, y): return S[(x, y)] if x < y else Not(S[(y, x)])
B = {(e, na[i], na[j]): Bool(f"b_{e}_{na[i]}_{na[j]}") for e, na in enumerate(non_adj) for i in range(len(na)) for j in range(i+1, len(na))}
def bef(e, f, g): return B[(e, f, g)] if f < g else Not(B[(e, g, f)])
for e in range(m):
    for f, g, h in combinations(non_adj[e], 3):
        bfg, bgh, bfh = bef(e, f, g), bef(e, g, h), bef(e, f, h)
        s.add(Or(Not(bfg), Not(bgh), bfh), Or(bfg, bgh, Not(bfh)))
for c, (i, j) in enumerate(cross_pairs): s.add(S[(i, j)] == bool((full_s >> c) & 1))
for e in range(6):
    order = [cross_pairs[edge_cids[e][perms3[ps[e]][k]]][1] if cross_pairs[edge_cids[e][perms3[ps[e]][k]]][0] == e
             else cross_pairs[edge_cids[e][perms3[ps[e]][k]]][0] for k in range(3)]
    s.add(bef(e, order[0], order[1]), bef(e, order[1], order[2]))

def between(e, x, u, v): return bef(e, u, x) == bef(e, x, v)
def ccs(x, dx, y, dy): return Not(dx == (dy == sb(x, y)))
jid = 0
def add_j(voJ, arcs, corners):
    global jid; j = jid; jid += 1
    (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
    side = {v: Bool(f"sd_{j}_{v}") for v in range(nv) if v not in voJ}
    for (x, dx, y, dy) in corners:
        cs = ccs(x, dx, y, dy)
        ux0, ux1 = edges[x]; uy0, uy1 = edges[y]
        if ux1 not in voJ: s.add(Implies(dx, side[ux1] == cs))
        if ux0 not in voJ: s.add(Implies(Not(dx), side[ux0] == cs))
        if uy0 not in voJ: s.add(Implies(dy, side[uy0] == cs))
        if uy1 not in voJ: s.add(Implies(Not(dy), side[uy1] == cs))
    for h in range(m):
        if h in (e1, e2, e3): continue
        u, v = edges[h]
        if u in voJ or v in voJ: continue
        c1 = BoolVal(False) if adj[h][e1] else cf1(h)
        c2 = BoolVal(False) if adj[h][e2] else cf2(h)
        c3 = BoolVal(False) if adj[h][e3] else cf3(h)
        sg1 = BoolVal(False) if adj[h][e1] else (d1 == sb(e1, h))
        sg2 = BoolVal(False) if adj[h][e2] else (d2 == sb(e2, h))
        sg3 = BoolVal(False) if adj[h][e3] else (d3 == sb(e3, h))
        su, sv = side[u], side[v]
        s.add(Implies(And(Not(c1), Not(c2), Not(c3)), su == sv))
        if not adj[h][e1]: s.add(Implies(And(c1, Not(c2), Not(c3)), And(su == Not(sg1), sv == sg1)))
        if not adj[h][e2]: s.add(Implies(And(c2, Not(c1), Not(c3)), And(su == Not(sg2), sv == sg2)))
        if not adj[h][e3]: s.add(Implies(And(c3, Not(c1), Not(c2)), And(su == Not(sg3), sv == sg3)))
        if not adj[h][e1] and not adj[h][e2]:
            s.add(Implies(And(c1, c2, Not(c3)), And(sg1 != sg2, su == sv, If(bef(h, e1, e2), su == Not(sg1), su == Not(sg2)))))
        if not adj[h][e1] and not adj[h][e3]:
            s.add(Implies(And(c1, c3, Not(c2)), And(sg1 != sg3, su == sv, If(bef(h, e1, e3), su == Not(sg1), su == Not(sg3)))))
        if not adj[h][e2] and not adj[h][e3]:
            s.add(Implies(And(c2, c3, Not(c1)), And(sg2 != sg3, su == sv, If(bef(h, e2, e3), su == Not(sg2), su == Not(sg3)))))
        if not adj[h][e1] and not adj[h][e2] and not adj[h][e3]:
            b12, b23, b13 = bef(h, e1, e2), bef(h, e2, e3), bef(h, e1, e3)
            all3 = And(c1, c2, c3)
            s.add(Implies(And(all3, b12 != b13), And(sg1 != sg2, sg1 != sg3)))
            s.add(Implies(And(all3, b12 == b23), And(sg2 != sg1, sg2 != sg3)))
            s.add(Implies(And(all3, b13 != b23), And(sg3 != sg1, sg3 != sg2)))
            s.add(Implies(And(all3, And(b12, b13)), And(su == Not(sg1), sv == sg1)))
            s.add(Implies(And(all3, And(Not(b12), b23)), And(su == Not(sg2), sv == sg2)))
            s.add(Implies(And(all3, And(Not(b13), Not(b23))), And(su == Not(sg3), sv == sg3)))

for e1, e2, e3 in combinations(range(m), 3):
    if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
        d1, d2, d3 = bef(e1, e3, e2), bef(e2, e1, e3), bef(e3, e2, e1)
        add_j(set(), [(e1, d1, lambda h, a=e1, b=e2, c=e3: between(a, h, c, b)),
                      (e2, d2, lambda h, a=e1, b=e2, c=e3: between(b, h, a, c)),
                      (e3, d3, lambda h, a=e1, b=e2, c=e3: between(c, h, b, a))],
              [(e1, d1, e2, d2), (e2, d2, e3, d3), (e3, d3, e1, d1)])
for e1, e2 in combinations(range(m), 2):
    common = set(edges[e1]) & set(edges[e2])
    if len(common) != 1: continue
    v = next(iter(common))
    a1, a2 = (edges[e1][0] == v), (edges[e2][0] == v)
    for e3 in range(m):
        if adj[e3][e1] or adj[e3][e2]: continue
        d1, d3, d2 = BoolVal(a1), bef(e3, e1, e2), BoolVal(not a2)
        cf1 = (lambda h, e1=e1, e3=e3, a1=a1: bef(e1, h, e3) if a1 else bef(e1, e3, h))
        cf2 = (lambda h, e2=e2, e3=e3, a2=a2: bef(e2, h, e3) if a2 else bef(e2, e3, h))
        add_j({v}, [(e1, d1, cf1), (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e1, e2)), (e2, d2, cf2)],
              [(e1, d1, e3, d3), (e3, d3, e2, d2)])
for e2 in range(m):
    v1, v2 = edges[e2]
    inc1 = [e for e in range(m) if e != e2 and v1 in edges[e]]
    inc2 = [e for e in range(m) if e != e2 and v2 in edges[e]]
    for e1 in inc1:
        for e3 in inc2:
            if adj[e1][e3]: continue
            tv1 = (edges[e1][1] == v1); fv2 = (edges[e3][0] == v2)
            d1, d2, d3 = BoolVal(tv1), BoolVal(True), BoolVal(fv2)
            cf1 = (lambda h, e1=e1, e3=e3, tv1=tv1: bef(e1, e3, h) if tv1 else bef(e1, h, e3))
            cf3 = (lambda h, e1=e1, e3=e3, fv2=fv2: bef(e3, h, e1) if fv2 else bef(e3, e1, h))
            add_j({v1, v2}, [(e1, d1, cf1), (e2, d2, lambda h: BoolVal(True)), (e3, d3, cf3)], [(e3, d3, e1, d1)])

# Require ONLY edges in C_2 (not C_1) can be after 8 cap 11? No, check ALL after <= 1, and ONLY accept chi=2 with NON-ALTERNATING v0!
after1 = [bef(8, 11, h) for h in non_adj[8] if h != 11]
after2 = [bef(11, 8, h) for h in non_adj[11] if h != 8]

# Non-alternating cyclic orders of (e0, e5, e6, e9) at v0:
# e0 and e5 must be ADJACENT in cyclic order!
# Starting at e0, the 4 non-alternating orders are: (0,5,6,9), (0,5,9,6), (0,6,9,5), (0,9,6,5)
# Alternating orders are: (0,6,5,9), (0,9,5,6)
nonalts = [(0,5,6,9), (0,5,9,6), (0,6,9,5), (0,9,6,5)]

for k in [1, 2]:
    s.push()
    s.add(AtMost(*(after1 + after2), k))
    # Also forbid after1/after2 from having an ODD number of C1 edges! (Forced by non-alternating v0!)
    # Check: if k == 1, then NO C1 edge can be after!
    if k == 1:
        for h in range(6):
            if not adj[8][h]: s.add(Not(bef(8, 11, h)))
            if not adj[11][h]: s.add(Not(bef(11, 8, h)))
    found = False
    for trial in range(15):
        if s.check() != sat:
            print(f"k={k}: UNSAT (after {trial} trials)!"); break
        M = s.model()
        ords = [sorted(non_adj[e], key=lambda x: sum(1 for y in non_adj[e] if y != x and is_true(M.evaluate(bef(e, y, x), model_completion=True)))) for e in range(m)]
        pos = {(e, f): idx for e in range(m) for idx, f in enumerate(ords[e])}
        seg_id = {}; idx = 0
        for e in range(m):
            for kk in range(len(ords[e]) + 1): seg_id[(e, kk)] = idx; idx += 1
        nd = 2*idx
        dmap = {0: 2*seg_id[(0, 0)], 5: 2*seg_id[(5, len(ords[5]))]+1, 6: 2*seg_id[(6, 0)], 9: 2*seg_id[(9, 0)]}
        best_nonalt_chi = -999; best_ord = None
        for cyc_e in nonalts:
            cyc0 = [dmap[e] for e in cyc_e]
            rho = [0]*nd
            for r in range(4): rho[cyc0[r]] = cyc0[(r+1)%4]
            for v in range(1, nv):
                inc = []
                for e in range(m):
                    if edges[e][0] == v: inc.append(2*seg_id[(e, 0)])
                    elif edges[e][1] == v: inc.append(2*seg_id[(e, len(ords[e]))] + 1)
                if len(inc) == 1: rho[inc[0]] = inc[0]
                elif len(inc) == 2: rho[inc[0]] = inc[1]; rho[inc[1]] = inc[0]
            K = 0
            for i in range(m):
                for j in range(i+1, m):
                    if adj[i][j]: continue
                    K += 1
                    ki, kj = pos[(i, j)], pos[(j, i)]
                    di_in, di_out = 2*seg_id[(i, ki)]+1, 2*seg_id[(i, ki+1)]
                    dj_in, dj_out = 2*seg_id[(j, kj)]+1, 2*seg_id[(j, kj+1)]
                    cyc = [di_out, dj_out, di_in, dj_in] if is_true(M[S[(i, j)]]) else [di_out, dj_in, di_in, dj_out]
                    for r in range(4): rho[cyc[r]] = cyc[(r+1)%4]
            seen = [False]*nd; nf = 0
            for d0 in range(nd):
                if seen[d0]: continue
                nf += 1; d = d0
                while not seen[d]: seen[d] = True; d = rho[d^1]
            chi = (nv + K) - idx + nf
            if chi > best_nonalt_chi: best_nonalt_chi = chi; best_ord = cyc_e
        a1 = [h for h in non_adj[8] if h != 11 and is_true(M.evaluate(bef(8, 11, h), model_completion=True))]
        a2 = [h for h in non_adj[11] if h != 8 and is_true(M.evaluate(bef(11, 8, h), model_completion=True))]
        print(f"k={k} trial {trial}: best NON-ALT chi={best_nonalt_chi} (v0={best_ord}), after_8={a1}, after_11={a2}", flush=True)
        if best_nonalt_chi == 2:
            print("  *** EXACT SPHERICAL NON-ALT NEAR-C6.C6 FOUND! ***")
            for e in range(6, m):
                print(f"    edge {e:2d} {edges[e]}: {ords[e]}")
            found = True
            break
        s.add(Or([S[key] != M[S[key]] for key in S]))
    s.pop()
    if found: break
