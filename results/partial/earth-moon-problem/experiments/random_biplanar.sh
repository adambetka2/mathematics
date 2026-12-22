uv run --with networkx --with numpy python3 - <<'EOF'
import networkx as nx
import numpy as np
import random

def make_join(G1, G2):
    G = nx.disjoint_union(G1, G2)
    n1 = G1.number_of_nodes()
    for u in range(n1):
        for v in range(n1, G.number_of_nodes()):
            G.add_edge(u, v)
    return G

def greedy_thickness2_search(G, trials=2000, seed=42):
    rng = random.Random(seed)
    edges = list(G.edges())
    n = G.number_of_nodes()
    m = len(edges)
    if m > 6 * n - 12:
        return False, None, f"Too many edges: {m} > {6*n-12}"
    best_leftover = m
    for tr in range(trials):
        rng.shuffle(edges)
        G1 = nx.Graph(); G1.add_nodes_from(G.nodes())
        G2 = nx.Graph(); G2.add_nodes_from(G.nodes())
        leftover = []
        for u, v in edges:
            first, second = (G1, G2) if G1.number_of_edges() <= G2.number_of_edges() else (G2, G1)
            first.add_edge(u, v)
            if nx.check_planarity(first)[0]:
                continue
            first.remove_edge(u, v)
            second.add_edge(u, v)
            if nx.check_planarity(second)[0]:
                continue
            second.remove_edge(u, v)
            leftover.append((u, v))
        if len(leftover) < best_leftover:
            best_leftover = len(leftover)
        if len(leftover) == 0:
            return True, (G1, G2), f"FOUND THICKNESS-2 PARTITION on trial {tr}!"
    return False, None, f"best_leftover={best_leftover} (out of {m} edges, n={n}, budget={6*n-12})"

G_sulanke = make_join(nx.complete_graph(6), nx.cycle_graph(5))
ok, parts, msg = greedy_thickness2_search(G_sulanke, trials=300)
print("Positive control K_6 v C_5 (n=11, chi=9):", ok, msg)

def blowup_complement(base_edges, sizes):
    G_bar = nx.Graph()
    blocks = []
    cur = 0
    for s in sizes:
        blocks.append(list(range(cur, cur + s)))
        cur += s
    G_bar.add_nodes_from(range(cur))
    for i, j in base_edges:
        for u in blocks[i]:
            for v in blocks[j]:
                G_bar.add_edge(u, v)
    return nx.complement(G_bar)

c5_edges = [(0,1),(1,2),(2,3),(3,4),(4,0)]
G19_c5 = blowup_complement(c5_edges, [4,4,4,4,3])
print(f"G19_c5: n={G19_c5.number_of_nodes()}, m={G19_c5.number_of_edges()} (budget {6*19-12}), alpha<=2 => chi>=10")
ok, parts, msg = greedy_thickness2_search(G19_c5, trials=200)
print("  G19_c5 result:", ok, msg)


def random_maximal_planar(n, rng):
    G = nx.Graph()
    G.add_edges_from([(0,1),(1,2),(2,0)])
    faces = [(0,1,2), (0,2,1)]
    for v in range(3, n):
        fi = rng.randrange(len(faces))
        a, b, c = faces.pop(fi)
        G.add_edges_from([(v,a),(v,b),(v,c)])
        faces.extend([(v,a,b),(v,b,c),(v,c,a)])
    for _ in range(10 * n):
        fi = rng.randrange(len(faces))
        a, b, c = faces[fi]
        for fj, (x, y, z) in enumerate(faces):
            if fj == fi: continue
            cyc = [(x,y,z),(y,z,x),(z,x,y)]
            found = None
            for u, w, d in cyc:
                if u == b and w == a:
                    found = d; break
            if found is not None:
                d = found
                if c != d and not G.has_edge(c, d):
                    G.remove_edge(a, b)
                    G.add_edge(c, d)
                    faces[fi] = (a, d, c)
                    faces[fj] = (b, c, d)
                break
    assert nx.check_planarity(G)[0]
    return G

def exact_chi(G):
    n = G.number_of_nodes()
    adj = [0] * n
    for u, v in G.edges():
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    colors = [-1] * n
    for _ in range(n):
        best_u, best_sat, best_deg = -1, -1, -1
        for u in range(n):
            if colors[u] != -1: continue
            used = set()
            m = adj[u]
            while m:
                lb = m & -m
                w = lb.bit_length() - 1
                if colors[w] != -1: used.add(colors[w])
                m ^= lb
            sat = len(used)
            deg = adj[u].bit_count()
            if sat > best_sat or (sat == best_sat and deg > best_deg):
                best_u, best_sat, best_deg = u, sat, deg
        used = {colors[w] for w in range(n) if (adj[best_u] >> w) & 1 and colors[w] != -1}
        c = 0
        while c in used: c += 1
        colors[best_u] = c
    best = [max(colors) + 1]
    col = [-1] * n
    def bt(placed, max_c):
        if max_c >= best[0]: return
        if placed == n:
            best[0] = max_c
            return
        bu, bsat, bmask = -1, -1, 0
        for u in range(n):
            if col[u] != -1: continue
            cmask = 0
            m = adj[u]
            while m:
                lb = m & -m
                w = lb.bit_length() - 1
                if col[w] != -1: cmask |= (1 << col[w])
                m ^= lb
            sat = cmask.bit_count()
            if sat > bsat:
                bu, bsat, bmask = u, sat, cmask
        for c in range(max_c + 1):
            if c >= best[0]: break
            if not ((bmask >> c) & 1):
                col[bu] = c
                bt(placed + 1, max(max_c, c + 1))
                col[bu] = -1
    bt(0, 0)
    return best[0]

rng = random.Random(7)
for n in [11, 12, 13, 14, 15, 16]:
    max_c = 0
    for _ in range(40):
        G1 = random_maximal_planar(n, rng)
        G2 = random_maximal_planar(n, rng)
        perm = list(range(n)); rng.shuffle(perm)
        U = G1.copy()
        for u, v in G2.edges():
            U.add_edge(perm[u], perm[v])
        c = exact_chi(U)
        if c > max_c: max_c = c
    print(f"Random 2-planar union n={n:2d}: max exact chi = {max_c}")
EOF
