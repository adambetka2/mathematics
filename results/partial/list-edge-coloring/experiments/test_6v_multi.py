import random, time
import networkx as nx
from z3 import *

# Test #343 List Edge-Coloring on 6-vertex 4-regular non-bipartite multigraphs (m=12, chi'=4 > Ohba bound 2*4+1=9!)
# First build several non-bipartite 6-vertex 4-regular graphs/multigraphs with chi'=4:
# 1. Octahedron K_{2,2,2} (simple, 6v, 12e, 4-reg, non-bipartite!)
# 2. Doubled K_3 + matching: 2 triangles with double edges? Wait: triangle with double edges is 4-reg on 3v -> chi'=6.
# 3. 6v 4-reg multigraphs with 1, 2, or 3 parallel edges (e.g. K_6 minus a 1-factor + swaps, or random 4-reg multigraphs!)

def check_chi_prime(n, edges, k):
    m = len(edges)
    s = Solver()
    c = [Int(f"c_{i}") for i in range(m)]
    for i in range(m): s.add(c[i] >= 0, c[i] < k)
    for i in range(m):
        for j in range(i+1, m):
            if set(edges[i]) & set(edges[j]):
                s.add(c[i] != c[j])
    return s.check() == sat

def cegis_multi(name, n, edges, k=4, C=5, max_iters=150):
    t0 = time.time()
    m = len(edges)
    l_adj = [(i, j) for i in range(m) for j in range(i+1, m) if set(edges[i]) & set(edges[j])]
    outer = Solver(); outer.set("timeout", 10000)
    L = [[Bool(f"L_{e}_{c}") for c in range(C)] for e in range(m)]
    for e in range(m): outer.add(PbEq([(L[e][c], 1) for c in range(C)], k))
    for c in range(C): outer.add(L[0][c] == (c < k))
    inner = Solver()
    col = [Int(f"c_{e}") for e in range(m)]
    for e in range(m): inner.add(col[e] >= 0, col[e] < C)
    for i, j in l_adj: inner.add(col[i] != col[j])
    for it in range(max_iters):
        r = outer.check()
        if r == unsat:
            print(f"  {name:24s} (C={C}): outer UNSAT in {it} iters ({time.time()-t0:.2f}s)")
            return False
        if r != sat: break
        mod = outer.model()
        L_val = [[is_true(mod.evaluate(L[e][c], model_completion=True)) for c in range(C)] for e in range(m)]
        inner.push()
        for e in range(m):
            inner.add(Or([col[e] == c for c in range(C) if L_val[e][c]]))
        if inner.check() == unsat:
            inner.pop()
            print(f"  !!! BREAKTHROUGH #343 MULTIGRAPH COUNTEREXAMPLE: {name} !!!")
            for e in range(m): print(f"    {edges[e]}: {[c for c in range(C) if L_val[e][c]]}")
            return True
        cm = inner.model()
        c_val = [cm.evaluate(col[e]).as_long() for e in range(m)]
        inner.pop()
        outer.add(Or([Not(L[e][c_val[e]]) for e in range(m)]))
    print(f"  {name:24s} (C={C}): survived {max_iters} iters ({time.time()-t0:.2f}s)")
    return None

# Octahedron
oct_e = [(i, j) for i in range(6) for j in range(i+1, 6) if (i//2 != j//2)]
print("Octahedron chi'=4:", check_chi_prime(6, oct_e, 4))
cegis_multi("Octahedron K_{2,2,2}", 6, oct_e, k=4, C=5, max_iters=150)

# Non-bipartite 6v 4-reg multigraphs (built as union of 4 perfect matchings of K_6!)
rng = random.Random(7)
pms = [
    [(0,1),(2,3),(4,5)], [(0,1),(2,4),(3,5)], [(0,1),(2,5),(3,4)],
    [(0,2),(1,3),(4,5)], [(0,2),(1,4),(3,5)], [(0,2),(1,5),(3,4)],
    [(0,3),(1,2),(4,5)], [(0,3),(1,4),(2,5)], [(0,3),(1,5),(2,4)],
    [(0,4),(1,2),(3,5)], [(0,4),(1,3),(2,5)], [(0,4),(1,5),(2,3)],
    [(0,5),(1,2),(3,4)], [(0,5),(1,3),(2,4)], [(0,5),(1,4),(2,3)],
]
for trial in range(6):
    chosen = [rng.choice(pms) for _ in range(4)]
    edges = [e for pm in chosen for e in pm]
    G = nx.Graph(edges)
    if nx.is_bipartite(G): continue
    cegis_multi(f"6v_4reg_multi#{trial}", 6, edges, k=4, C=5, max_iters=150)
