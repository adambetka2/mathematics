import itertools
import networkx as nx
from z3 import *


def test_3pole_forbid(name, internal_edges, attach_verts, k=3, C=5):
    m = len(internal_edges)
    adj_int = []
    for i in range(m):
        for j in range(i+1, m):
            if set(internal_edges[i]) & set(internal_edges[j]):
                adj_int.append((i, j))
    touch = [[i for i in range(m) if attach_verts[r] in internal_edges[i]] for r in range(len(attach_verts))]

    def forbidden_set(L_lists):
        forb = []
        for tup in itertools.product(range(k), repeat=len(attach_verts)):
            avail = [set(L_lists[i]) for i in range(m)]
            for r, cr in enumerate(tup):
                for i in touch[r]:
                    avail[i].discard(cr)
            if any(len(a) == 0 for a in avail):
                forb.append(tup); continue
            col = [-1]*m
            nbrs = [[] for _ in range(m)]
            for i, j in adj_int: nbrs[i].append(j); nbrs[j].append(i)
            avail_l = [list(a) for a in avail]
            def dfs(idx):
                if idx == m: return True
                for c in avail_l[idx]:
                    if all(col[j] != c for j in nbrs[idx]):
                        col[idx] = c
                        if dfs(idx + 1): return True
                        col[idx] = -1
                return False
            if not dfs(0):
                forb.append(tup)
        return forb

    if name == "Triangle (K4-v)":
        f = forbidden_set([[0,1,3],[1,2,3],[0,2,3]])
        print(f"  {name} with {{013,123,023}}: forbids {len(f)}/27 tuples: {f}")
        f2 = forbidden_set([[0,1,2],[0,1,2],[0,1,2]])
        print(f"  {name} with {{012,012,012}}: forbids {len(f2)}/27 tuples (ordinary 3-col = {27-len(f2)} allowed = {len(f2)} forbidden!)")
        perms = [t for t in itertools.permutations(range(k))]
        print(f"    Permutations forbidden by {{013,123,023}}: {[t for t in f if t in perms]}")
        return

    import random
    rng = random.Random(42)
    all_lists = list(itertools.combinations(range(C), k))
    best_all = 0; best_perms = 0; best_L = None; best_L_p = None
    perms = set(itertools.permutations(range(k))) if len(attach_verts) == k else set()
    for trial in range(40):
        L = [list(rng.choice(all_lists)) for _ in range(m)]
        cur_f = forbidden_set(L)
        cur_score = len(cur_f)
        cur_p = sum(1 for t in cur_f if t in perms)
        for step in range(80):
            i = rng.randrange(m)
            old = L[i]
            L[i] = list(rng.choice(all_lists))
            nf = forbidden_set(L)
            ns = len(nf)
            np = sum(1 for t in nf if t in perms)
            if (ns > cur_score) or (ns == cur_score and np >= cur_p):
                cur_score = ns; cur_p = np; cur_f = nf
            else:
                L[i] = old
        if cur_score > best_all:
            best_all = cur_score; best_L = [list(x) for x in L]
        if cur_p > best_perms:
            best_perms = cur_p; best_L_p = [list(x) for x in L]
    ord_f = forbidden_set([[0,1,2]]*m)
    tot_t = k ** len(attach_verts)
    print(f"  {name:24s} (m={m:2d}, poles={len(attach_verts)}): ord_forb={len(ord_f):2d}/{tot_t}, max_forb={best_all:2d}/{tot_t}, max_forb_perms={best_perms}/6")
    if best_all > len(ord_f):
        print(f"    >>> EXCEEDS ORDINARY FORBIDDEN COUNT!! L={best_L} <<<")
    if best_perms > 0 and best_L_p:
        fp = forbidden_set(best_L_p)
        print(f"    (forbids perms {[t for t in fp if t in perms]}, total {len(fp)}/{tot_t}, L={best_L_p})")

test_3pole_forbid("Triangle (K4-v)", [(0,1),(1,2),(2,0)], [0,1,2])
test_3pole_forbid("Triangle (SA)", [(0,1),(1,2),(2,0)], [0,1,2], C=4)
test_3pole_forbid("K_{3,3} - v", [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4)], [0,1,2], C=5)
Q3 = nx.cubical_graph()
Q3.remove_node(0)
q_edges = list(Q3.edges()); q_poles = [v for v, d in Q3.degree() if d == 2]
test_3pole_forbid("Cube Q_3 - v", q_edges, q_poles, C=5)
V8 = nx.circulant_graph(8, [1, 4])
V8.remove_node(0)
v_edges = list(V8.edges()); v_poles = [v for v, d in V8.degree() if d == 2]
test_3pole_forbid("Wagner V_8 - v", v_edges, v_poles, C=5)
G8 = nx.random_regular_graph(3, 8, seed=3)
G8.remove_node(0)
g8_edges = list(G8.edges()); g8_poles = [v for v, d in G8.degree() if d == 2]
test_3pole_forbid("nb_cub(8)#3 - v (AT=0!)", g8_edges, g8_poles, C=5)
test_3pole_forbid("5v nonbip 3-pole", [(0,1),(0,3),(1,4),(2,3),(2,4),(3,4)], [0,1,2], C=5)
test_3pole_forbid("Multigraph 5v double-e", [(0,3),(1,4),(0,2),(1,2),(3,4),(3,4)], [0,1,2], C=5)
