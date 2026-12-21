import time
import networkx as nx
from z3 import *

def is_nonbip_nonplanar_AT0_cubic(G):
    if nx.is_bipartite(G) or nx.is_planar(G): return False, 0
    nodes = sorted(G.nodes())
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    e_idx = {e: i for i, e in enumerate(edges)}
    m = len(edges)
    e_ends = [(nodes.index(u), nodes.index(v)) for u, v in edges]
    v_inc = [[e_idx[tuple(sorted((v, u)))] for u in sorted(G.neighbors(v))] for v in nodes]
    col = [-1]*m; used_v = [0]*len(nodes)
    for k, ei in enumerate(v_inc[0]):
        col[ei] = k; u, v = e_ends[ei]
        used_v[u] |= 1<<k; used_v[v] |= 1<<k
    uncol = [i for i in range(m) if col[i] == -1]
    tot = 0; sgn_sum = 0
    def dfs(idx):
        nonlocal tot, sgn_sum
        if idx == len(uncol):
            tot += 1
            prod = 1
            for vi in range(len(nodes)):
                c0, c1, c2 = col[v_inc[vi][0]], col[v_inc[vi][1]], col[v_inc[vi][2]]
                s = 1
                if c0 < c1: s = -s
                if c0 < c2: s = -s
                if c1 < c2: s = -s
                prod *= s
            sgn_sum += prod
            return
        ei = uncol[idx]; u, v = e_ends[ei]
        forb = used_v[u] | used_v[v]
        for c in range(3):
            if not (forb & (1<<c)):
                col[ei] = c; used_v[u] |= 1<<c; used_v[v] |= 1<<c
                dfs(idx + 1)
                used_v[u] ^= 1<<c; used_v[v] ^= 1<<c; col[ei] = -1
    dfs(0)
    return (tot > 0 and sgn_sum == 0), tot

# 1. Find smallest NON-BIPARTITE, NON-PLANAR, CLASS-1, AT=0 cubic graphs!
print("=== Hunting non-bipartite, non-planar, Class-1, AT=0 cubic graphs ===")
found = []
for n in [8, 10, 12]:
    seen_hashes = set()
    for seed in range(200):
        G = nx.random_regular_graph(3, n, seed=seed)
        if not nx.is_connected(G): continue
        ok, tot = is_nonbip_nonplanar_AT0_cubic(G)
        if ok:
            h = nx.weisfeiler_lehman_graph_hash(G)
            if h not in seen_hashes:
                seen_hashes.add(h)
                found.append((f"nb_cub({n})#{seed}", G, tot))
                print(f"  FOUND: nb_cub({n})#{seed} (n={n}, m={G.number_of_edges()}, #3col/6={tot}, AT=0!)")
                if len(seen_hashes) >= 4: break

# 2. Run EXACT Z3 CEGIS (exists 3-list assignment L over C colors with NO proper L-edge-coloring!)
def cegis_list_edge_color(name, G, k=3, C=4, max_iters=150):
    t0 = time.time()
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(edges)
    # Build line graph adjacencies
    l_adj = []
    for i in range(m):
        for j in range(i+1, m):
            if set(edges[i]) & set(edges[j]):
                l_adj.append((i, j))

    # Outer solver: choose L[e][c] in Bool such that sum_c L[e][c] == k
    outer = Solver()
    outer.set("timeout", 15000)
    L = [[Bool(f"L_{e}_{c}") for c in range(C)] for e in range(m)]
    for e in range(m):
        outer.add(PbEq([(L[e][c], 1) for c in range(C)], k))
    # Symmetry break: fix edge 0's list to {0, ..., k-1}
    for c in range(C):
        outer.add(L[0][c] == (c < k))

    # Inner solver template: proper edge coloring c_e in {0..C-1}
    inner_base = Solver()
    col = [Int(f"c_{e}") for e in range(m)]
    for e in range(m): inner_base.add(col[e] >= 0, col[e] < C)
    for i, j in l_adj: inner_base.add(col[i] != col[j])

    for it in range(max_iters):
        r_out = outer.check()
        if r_out == unsat:
            print(f"  CEGIS {name} (k={k}, C={C}): PROVED NO BAD LIST (outer UNSAT in {it} iters, {time.time()-t0:.2f}s)")
            return False
        if r_out != sat:
            print(f"  CEGIS {name} (k={k}, C={C}): outer {r_out} at iter {it} ({time.time()-t0:.2f}s)")
            return None
        mod = outer.model()
        L_val = [[is_true(mod.evaluate(L[e][c], model_completion=True)) for c in range(C)] for e in range(m)]
        # Inner check: does L_val admit a proper edge coloring?
        inner_base.push()
        for e in range(m):
            allowed = [c for c in range(C) if L_val[e][c]]
            inner_base.add(Or([col[e] == c for c in allowed]))
        r_in = inner_base.check()
        if r_in == unsat:
            inner_base.pop()
            print(f"  !!! BREAKTHROUGH COUNTEREXAMPLE TO #343: {name} (k={k}, C={C}) in {it} iters !!!")
            for e in range(m):
                print(f"    edge {edges[e]}: list = {[c for c in range(C) if L_val[e][c]]}")
            return True
        c_mod = inner_base.model()
        c_val = [c_mod.evaluate(col[e]).as_long() for e in range(m)]
        inner_base.pop()
        # Block this coloring: at least one edge e must EXCLUDE c_val[e] from L[e]
        outer.add(Or([Not(L[e][c_val[e]]) for e in range(m)]))
    print(f"  CEGIS {name} (k={k}, C={C}): reached max_iters={max_iters} ({time.time()-t0:.2f}s)")
    return None

print("\n=== Running Z3 CEGIS on non-bipartite AT=0 cubic graphs (C=4, 5) ===")
for name, G, tot in found[:6]:
    cegis_list_edge_color(name, G, k=3, C=4, max_iters=120)
    cegis_list_edge_color(name, G, k=3, C=5, max_iters=120)
