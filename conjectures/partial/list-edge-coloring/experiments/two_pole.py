import time
import networkx as nx
from z3 import *

def test_2pole_exact(name, G_base, edge_to_cut, k=3, C=4, target_forbid=None, max_iters=300):
    t0 = time.time()
    G = G_base.copy()
    G.remove_edge(*edge_to_cut)
    u0, u1 = edge_to_cut
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(edges)
    l_adj = [(i, j) for i in range(m) for j in range(i+1, m) if set(edges[i]) & set(edges[j])]
    touch0 = [i for i in range(m) if u0 in edges[i]]
    touch1 = [i for i in range(m) if u1 in edges[i]]

    if target_forbid is None:
        target_forbid = [(a, b) for a in range(k) for b in range(k) if a != b] + [(0, 0)]

    outer = Solver()
    outer.set("timeout", 20000)
    L = [[Bool(f"L_{e}_{c}") for c in range(C)] for e in range(m)]
    for e in range(m):
        outer.add(PbEq([(L[e][c], 1) for c in range(C)], k))

    inner = Solver()
    col = [Int(f"c_{e}") for e in range(m)]
    for e in range(m): inner.add(col[e] >= 0, col[e] < C)
    for i, j in l_adj: inner.add(col[i] != col[j])

    for it in range(max_iters):
        r = outer.check()
        if r == unsat:
            print(f"  {name:26s} (C={C}): PROVED IMPOSSIBLE (outer UNSAT in {it:3d} iters, {time.time()-t0:.2f}s)", flush=True)
            return False
        if r != sat:
            print(f"  {name:26s} (C={C}): outer {r} at iter {it} ({time.time()-t0:.2f}s)", flush=True)
            return None
        mod = outer.model()
        L_val = [[is_true(mod.evaluate(L[e][c], model_completion=True)) for c in range(C)] for e in range(m)]
        found_escape = False
        for (a, b) in target_forbid:
            inner.push()
            for e in range(m):
                allowed = [c for c in range(C) if L_val[e][c] and not (e in touch0 and c == a) and not (e in touch1 and c == b)]
                if not allowed:
                    inner.add(False); break
                inner.add(Or([col[e] == c for c in allowed]))
            if inner.check() == sat:
                cm = inner.model()
                c_val = [cm.evaluate(col[e]).as_long() for e in range(m)]
                inner.pop()
                outer.add(Or([Not(L[e][c_val[e]]) for e in range(m)]))
                found_escape = True
                break
            inner.pop()
        if not found_escape:
            print(f"  !!! BREAKTHROUGH 7/9 FORCING 2-POLE FOUND: {name} (C={C}) in {it} iters !!!", flush=True)
            for e in range(m):
                print(f"    edge {edges[e]}: {[c for c in range(C) if L_val[e][c]]}")
            return True
    print(f"  {name:26s} (C={C}): reached max_iters={max_iters} ({time.time()-t0:.2f}s)", flush=True)
    return None

P = nx.petersen_graph()
pe = list(P.edges())[0]
test_2pole_exact("CTRL Petersen - e (Class2)", P, pe, C=3, target_forbid=[(0,0),(1,1),(2,2)])

K4 = nx.complete_graph(4)
test_2pole_exact("CTRL K_4 - e (planar)", K4, (0,1), C=4)

V8 = nx.circulant_graph(8, [1, 4])
test_2pole_exact("Wagner V_8 - rim", V8, (0, 1), C=4)
test_2pole_exact("Wagner V_8 - spoke", V8, (0, 4), C=4)

G8 = nx.random_regular_graph(3, 8, seed=3)
for idx, e in enumerate(list(G8.edges())[:4]):
    test_2pole_exact(f"nb_cub(8)#3 [AT=0] - e{idx}", G8, e, C=4)

G10 = nx.random_regular_graph(3, 10, seed=3)
for idx, e in enumerate(list(G10.edges())[:3]):
    test_2pole_exact(f"nb_cub(10)#3 [AT=0] - e{idx}", G10, e, C=4)

print("\n=== Testing if AT=0 Class-1 2-poles can forbid {(0,0),(1,1),(2,2)} (DIRECT #343 DISPROOF!) ===")
for name, G in [("nb_cub(8)#3", G8), ("nb_cub(10)#3", G10), ("Wagner V_8", V8)]:
    e = list(G.edges())[0]
    test_2pole_exact(f"{name} forbid diag", G, e, C=4, target_forbid=[(0,0),(1,1),(2,2)])
    test_2pole_exact(f"{name} forbid diag", G, e, C=5, target_forbid=[(0,0),(1,1),(2,2)])
