import networkx as nx
from itertools import combinations
from z3 import *


def compute_AT_cubic(name, G):
    assert all(d == 3 for _, d in G.degree()), "Not cubic!"
    nodes = sorted(G.nodes())
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    e_idx = {e: i for i, e in enumerate(edges)}
    m = len(edges)
    inc = {v: [e_idx[tuple(sorted((v, u)))] for u in sorted(G.neighbors(v))] for v in nodes}

    col = [-1]*m
    used_v = [0]*len(nodes)
    e_ends = [(nodes.index(u), nodes.index(v)) for u, v in edges]
    v_inc = [[e_idx[tuple(sorted((v, u)))] for u in sorted(G.neighbors(v))] for v in nodes]

    for k, ei in enumerate(v_inc[0]):
        col[ei] = k
        u, v = e_ends[ei]
        used_v[u] |= 1 << k; used_v[v] |= 1 << k

    uncolored = [i for i in range(m) if col[i] == -1]
    tot = 0; sgn_sum = 0

    def dfs(idx):
        nonlocal tot, sgn_sum
        if idx == len(uncolored):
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

compute_AT_cubic("K_4", nx.complete_graph(4))
compute_AT_cubic("K_3,3", nx.complete_bipartite_graph(3, 3))
compute_AT_cubic("Cube Q_3", nx.cubical_graph())
compute_AT_cubic("Wagner V_8", nx.circulant_graph(8, [1, 4]))
compute_AT_cubic("Petersen (Class 2)", nx.petersen_graph())
compute_AT_cubic("Prism C_5 x K_2", nx.circular_ladder_graph(5))
compute_AT_cubic("Mobius ladder M_10", nx.circulant_graph(10, [1, 5]))
compute_AT_cubic("Mobius ladder M_12", nx.circulant_graph(12, [1, 6]))
compute_AT_cubic("Mobius ladder M_14", nx.circulant_graph(14, [1, 7]))
def gen_pet(n, k):
    G = nx.Graph()
    for i in range(n):
        G.add_edge(i, (i+1)%n)
        G.add_edge(i, n+i)
        G.add_edge(n+i, n+(i+k)%n)
    return G
for n, k in [(5,2),(6,2),(7,2),(7,3),(8,3),(9,2),(9,3)]:
    compute_AT_cubic(f"GP({n},{k})", gen_pet(n, k))
for n in [8, 10, 12]:
    zeros = 0
    for seed in range(20):
        G = nx.random_regular_graph(3, n, seed=seed)
        if not nx.is_planar(G):
            t, a = compute_AT_cubic(f"rand_cub({n})#{seed}", G)
            if t > 0 and a == 0:
                zeros += 1
                print(f"  >>> FOUND ALON-TARSI ZERO CANCELLATION: rand_cub({n})#{seed} (t={t})!! <<<")
