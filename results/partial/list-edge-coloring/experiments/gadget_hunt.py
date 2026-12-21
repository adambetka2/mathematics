import itertools
import networkx as nx
from z3 import *

# Test how many boundary colorings in {0,1,2}^3 a Class-1 cubic 3-pole H can FORBID
# via a 3-list assignment L on its internal edges!
# Wait: ALSO check if a 3-pole with dangling lists L(d_0), L(d_1), L(d_2) (size 3 each!)
# can forbid MORE than standard!

def test_3pole_forbid(name, internal_edges, attach_verts, k=3, C=5):
    """
    internal_edges: list of (u, v) pairs (can include parallel edges!)
    attach_verts: [v0, v1, v2] where dangling half-edges d0, d1, d2 attach!
    Goal: find 3-list assignment L on internal_edges (using colors 0..C-1)
    maximizing # of forbidden tuples (c0, c1, c2) in {0, 1, 2}^3!
    """
    m = len(internal_edges)
    # Build line graph of internal edges
    adj_int = []
    for i in range(m):
        for j in range(i+1, m):
            if set(internal_edges[i]) & set(internal_edges[j]):
                adj_int.append((i, j))
    # Which internal edges touch dangling edge r (at attach_verts[r])?
    touch = [[i for i in range(m) if attach_verts[r] in internal_edges[i]] for r in range(len(attach_verts))]

    def forbidden_set(L_lists):
        # Returns list of tuples in {0,1,2}^len(attach_verts) that have NO proper L-coloring!
        forb = []
        for tup in itertools.product(range(k), repeat=len(attach_verts)):
            # Check if internal edges can be colored avoiding tup[r] on touch[r]
            avail = [set(L_lists[i]) for i in range(m)]
            for r, cr in enumerate(tup):
                for i in touch[r]:
                    avail[i].discard(cr)
            # Fast backtracking
            if any(len(a) == 0 for a in avail):
                forb.append(tup); continue
            col = [-1]*m
            # Build neighbor list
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

    # Wait: test a single triangle K_4 - v with {0,1,3},{1,2,3},{0,2,3} first!
    if name == "Triangle (K4-v)":
        f = forbidden_set([[0,1,3],[1,2,3],[0,2,3]])
        print(f"  {name} with {{013,123,023}}: forbids {len(f)}/27 tuples: {f}")
        f2 = forbidden_set([[0,1,2],[0,1,2],[0,1,2]])
        print(f"  {name} with {{012,012,012}}: forbids {len(f2)}/27 tuples (ordinary 3-col = {27-len(f2)} allowed = {len(f2)} forbidden!)")
        # Wait!! Look at f2: in ordinary 3-edge coloring, a triangle ONLY allows the 6 permutations of (0,1,2)!
        # So ordinary {012,012,012} ALREADY forbids 21/27 tuples (all non-permutations!!)!
        # Wait: what about with {013,123,023} — WHICH of the 6 PERMUTATIONS of (0,1,2) does it forbid?!
        perms = [t for t in itertools.permutations(range(k))]
        print(f"    Permutations forbidden by {{013,123,023}}: {[t for t in f if t in perms]}")
        return

    # Random + greedy hill-climbing over 3-list assignments to maximize # of forbidden PERMUTATIONS
    # (or total forbidden tuples in {0,1,2}^len(attach_verts)!)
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
    # Also check ordinary {0,1,2} baseline
    ord_f = forbidden_set([[0,1,2]]*m)
    tot_t = k ** len(attach_verts)
    print(f"  {name:24s} (m={m:2d}, poles={len(attach_verts)}): ord_forb={len(ord_f):2d}/{tot_t}, max_forb={best_all:2d}/{tot_t}, max_forb_perms={best_perms}/6")
    if best_all > len(ord_f):
        print(f"    >>> EXCEEDS ORDINARY FORBIDDEN COUNT!! L={best_L} <<<")
    if best_perms > 0 and best_L_p:
        fp = forbidden_set(best_L_p)
        print(f"    (forbids perms {[t for t in fp if t in perms]}, total {len(fp)}/{tot_t}, L={best_L_p})")

# 1. Triangle K_4 - v
test_3pole_forbid("Triangle (K4-v)", [(0,1),(1,2),(2,0)], [0,1,2])
# 2. Triangle with SA (check max forbidden out of 27!)
test_3pole_forbid("Triangle (SA)", [(0,1),(1,2),(2,0)], [0,1,2], C=4)
# 3. K_{3,3} - v (5 vertices, 6 internal edges, 3 poles!)
test_3pole_forbid("K_{3,3} - v", [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4)], [0,1,2], C=5)
# 4. Cube Q_3 - v (7 vertices, 9 internal edges, 3 poles)
Q3 = nx.cubical_graph()
Q3.remove_node(0)
q_edges = list(Q3.edges()); q_poles = [v for v, d in Q3.degree() if d == 2]
test_3pole_forbid("Cube Q_3 - v", q_edges, q_poles, C=5)
# 5. Wagner V_8 - v (7 vertices, 9 internal edges, 3 poles — NON-PLANAR, NON-BIPARTITE!)
V8 = nx.circulant_graph(8, [1, 4])
V8.remove_node(0)
v_edges = list(V8.edges()); v_poles = [v for v, d in V8.degree() if d == 2]
test_3pole_forbid("Wagner V_8 - v", v_edges, v_poles, C=5)
# 6. nb_cub(8)#3 - v (AT=0 non-bipartite non-planar cubic!)
G8 = nx.random_regular_graph(3, 8, seed=3)
G8.remove_node(0)
g8_edges = list(G8.edges()); g8_poles = [v for v, d in G8.degree() if d == 2]
test_3pole_forbid("nb_cub(8)#3 - v (AT=0!)", g8_edges, g8_poles, C=5)
# 7. Multigraph 3-pole: K_3 with double edges / K_4 minus v with doubled edge!
#Wait: cubic 3-pole with parallel edges: e.g. 5 vertices with a double edge!
# v0,v1,v2 have deg 2 (poles), v3,v4 have deg 3:
# (0,3),(1,3),(3,4),(3,4)? That leaves 0,1 deg 1. Try: (0,1),(0,3),(1,4),(2,3),(2,4),(3,4) -> 0,1,2 deg 2, 3,4 deg 3!
# That's K_5 minus a triangle? Wait: 0-1, 0-3, 1-4, 2-3, 2-4, 3-4! Check degrees: 0:2, 1:2, 2:2, 3:3, 4:3!
test_3pole_forbid("5v nonbip 3-pole", [(0,1),(0,3),(1,4),(2,3),(2,4),(3,4)], [0,1,2], C=5)
# 8. Multigraph 3-pole: double edge between 3 and 4: (0,3),(0,1),(1,4),(2,3),(2,4)? No, 3 has deg 3 with (3,4),(0,3),(2,3)...
# With double edge (3,4),(3,4): 3 needs 1 more, 4 needs 1 more -> (0,3),(1,4),(0,2),(1,2) -> 0:2,1:2,2:2,3:3,4:3!
test_3pole_forbid("Multigraph 5v double-e", [(0,3),(1,4),(0,2),(1,2),(3,4),(3,4)], [0,1,2], C=5)
