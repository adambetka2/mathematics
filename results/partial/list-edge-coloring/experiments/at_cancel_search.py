import networkx as nx
from itertools import combinations
from z3 import *

# === EXACT ALON-TARSI SIGN SUM FOR CLASS-1 CUBIC GRAPHS ===
# Recall Ellingham-Goddyn (1996) / Alon-Tarsi (1992):
# For a 3-regular graph G = (V, E), fix an arbitrary orientation of its line graph L(G)
# (or equivalently, fix a cyclic order of the 3 incident edges at every vertex v in V).
# In fact, for a cubic graph G, a proper 3-edge-coloring c: E -> {0, 1, 2} defines
# at each vertex v a permutation of {0, 1, 2} on the 3 incident edges (e_1, e_2, e_3),
# which has a sign sgn_c(v) in {+1, -1}!
# Theorem (Alon-Tarsi / Vigneron / Ellingham-Goddyn):
# The coefficient of prod_{e in E} x_e^2 in the graph polynomial P_{L(G)}(x)
# (whose non-vanishing GUARANTEES chi'_l(G) = 3!) is UP TO A NONZERO CONSTANT:
#   AT(G) = sum_{c: proper 3-edge-coloring of G} prod_{v in V} sgn_c(v) !!
# (Wait: DOUBLE CHECK THIS IDENTITY ON POSITIVE CONTROLS:
#   - K_4 (planar, 6 distinct 3-edge-colorings): ALL 6 have the SAME sign? Check!
#   - K_{3,3} (bipartite, non-planar): AT(K_{3,3}) != 0 or == 0? Check!
#   - Wagner graph V_8 (non-planar, non-bipartite, Class 1): CHECK AT(V_8)!!)

def compute_AT_cubic(name, G):
    assert all(d == 3 for _, d in G.degree()), "Not cubic!"
    nodes = sorted(G.nodes())
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    e_idx = {e: i for i, e in enumerate(edges)}
    m = len(edges)
    inc = {v: [e_idx[tuple(sorted((v, u)))] for u in sorted(G.neighbors(v))] for v in nodes}
    # Verify exact graph polynomial sign vs vertex-permutation sign!
    # In L(G), orient every edge (e, f) of L(G) from min(e,f) to max(e,f).
    # For a proper 3-edge-coloring c: E -> {0,1,2}, the product over all edges (e < f) of L(G) of
    # (c[e] - c[f]) has sign:
    #   Notice at each vertex v with incident edges e0 < e1 < e2, the 3 edges of the triangle K_3 in L(G)
    #   contribute (c[e0]-c[e1])*(c[e0]-c[e2])*(c[e1]-c[e2]) = +/- 2, whose SIGN is literally sgn(perm(c[e0],c[e1],c[e2]))!
    #   AND L(G) is the EDGE-DISJOINT union of these n triangles (one per vertex v in V)!
    #   THEREFORE prod_{(e<f) in E(L(G))} sgn(c[e] - c[f]) == prod_{v in V} sgn_c(v) EXACTLY!!
    #   (And by Alon-Tarsi 1992 / Alon 1993: the coefficient of prod x_e^2 in P_{L(G)} equals
    #    (1 / 6? actually by Cauchy/Vandermonde/Combinatorial Nullstellensatz evaluated on {0,1,2}^m):
    #    WAIT: sum_{c in {0,1,2}^m} (-1)^{sum c} P_{L(G)}(c) = 2^{|E(L(G))|/3?} * sum_{proper c} prod_v sgn_c(v)!!
    #    NO! Evaluate coeff of prod x_e^2 via finite differences on {0, 1, 2}^m:
    #    For a single variable x of degree <= 2, f(0) - 2 f(1) + f(2) = 2 * coeff(x^2)!
    #    Wait: for EVERY proper 3-coloring c of a cubic graph, EVERY color 0, 1, 2 appears on EXACTLY n/2 edges!
    #    So (-2)^{# of 1's} = (-2)^{n/2} is CONSTANT across all proper 3-colorings!!
    #    THEREFORE: coeff(prod x_e^2 in P_{L(G)}) = (-1)^{n/2} * 2^{n/2 - m + n} * sum_{proper c} prod_v sgn_c(v)!!
    #    IT IS 100% EXACTLY PROPORTIONAL TO sum_{proper c} prod_v sgn_c(v)!!)

    # Backtracking to enumerate all proper 3-edge-colorings (fix incident edges of node 0 to 0,1,2 -> divides by 6!)
    col = [-1]*m
    used_v = [0]*len(nodes)
    e_ends = [(nodes.index(u), nodes.index(v)) for u, v in edges]
    v_inc = [[e_idx[tuple(sorted((v, u)))] for u in sorted(G.neighbors(v))] for v in nodes]

    # Fix node 0's edges to 0, 1, 2 (multiplying sum by 6, wait: permuting colors {0,1,2} by odd perm
    # flips sgn_c(v) at EVERY vertex v -> multiplies prod_v by (-1)^n = +1 since n is even for cubic graphs!)
    for k, ei in enumerate(v_inc[0]):
        col[ei] = k
        u, v = e_ends[ei]
        used_v[u] |= 1 << k; used_v[v] |= 1 << k

    uncolored = [i for i in range(m) if col[i] == -1]
    # Order uncolored edges by BFS for speed
    tot = 0; sgn_sum = 0

    def dfs(idx):
        nonlocal tot, sgn_sum
        if idx == len(uncolored):
            tot += 1
            prod = 1
            for vi in range(len(nodes)):
                c0, c1, c2 = col[v_inc[vi][0]], col[v_inc[vi][1]], col[v_inc[vi][2]]
                # sign of (c0 - c1)*(c0 - c2)*(c1 - c2)
                s = 1
                if c0 < c1: s = -s
                if c0 < c2: s = -s
                if c1 < c2: s = -s
                prod *= s
            sgn_sum += prod
            return
        ei = uncolored[idx]
        u, v = e_ends[ei]
        forb = used_v[u] | used_v[v]
        for c in range(3):
            if not (forb & (1 << c)):
                col[ei] = c
                used_v[u] |= 1 << c; used_v[v] |= 1 << c
                dfs(idx + 1)
                used_v[u] ^= 1 << c; used_v[v] ^= 1 << c
                col[ei] = -1

    dfs(0)
    print(f"{name:24s} (n={len(nodes):2d}, planar={str(nx.is_planar(G)):5s}): #col/6={tot:6d}, AT_sum/6={sgn_sum:+7d}")
    return tot, sgn_sum

# Test known cubic graphs!
compute_AT_cubic("K_4", nx.complete_graph(4))
compute_AT_cubic("K_3,3", nx.complete_bipartite_graph(3, 3))
compute_AT_cubic("Cube Q_3", nx.cubical_graph())
compute_AT_cubic("Wagner V_8", nx.circulant_graph(8, [1, 4]))
compute_AT_cubic("Petersen (Class 2)", nx.petersen_graph())
compute_AT_cubic("Prism C_5 x K_2", nx.circular_ladder_graph(5))
compute_AT_cubic("Mobius ladder M_10", nx.circulant_graph(10, [1, 5]))
compute_AT_cubic("Mobius ladder M_12", nx.circulant_graph(12, [1, 6]))
compute_AT_cubic("Mobius ladder M_14", nx.circulant_graph(14, [1, 7]))
# Generalized Petersen GP(n, k)
def gen_pet(n, k):
    G = nx.Graph()
    for i in range(n):
        G.add_edge(i, (i+1)%n)
        G.add_edge(i, n+i)
        G.add_edge(n+i, n+(i+k)%n)
    return G
for n, k in [(5,2),(6,2),(7,2),(7,3),(8,3),(9,2),(9,3)]:
    compute_AT_cubic(f"GP({n},{k})", gen_pet(n, k))
# Random non-planar cubic graphs n=8,10,12!
for n in [8, 10, 12]:
    zeros = 0
    for seed in range(20):
        G = nx.random_regular_graph(3, n, seed=seed)
        if not nx.is_planar(G):
            t, a = compute_AT_cubic(f"rand_cub({n})#{seed}", G)
            if t > 0 and a == 0:
                zeros += 1
                print(f"  >>> FOUND ALON-TARSI ZERO CANCELLATION: rand_cub({n})#{seed} (t={t})!! <<<")
