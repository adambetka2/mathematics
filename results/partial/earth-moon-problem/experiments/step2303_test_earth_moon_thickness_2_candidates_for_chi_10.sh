# Step 2303: Test Earth-Moon thickness-2 candidates for chi >= 10
uv run --with networkx --with numpy python3 - <<'EOF'
import networkx as nx
import numpy as np
import random

# === EARTH-MOON PROBLEM (FAMOUS #81): TEST IF A 10-, 11-, OR 12-CHROMATIC GRAPH HAS THICKNESS 2 ===
# Positive control first: Sulanke's 11-vertex 9-chromatic graph G_11 = K_6 join C_5 (50 edges <= 54)!
def make_join(G1, G2):
    G = nx.disjoint_union(G1, G2)
    n1 = G1.number_of_nodes()
    for u in range(n1):
        for v in range(n1, G.number_of_nodes()):
            G.add_edge(u, v)
    return G

def greedy_thickness2_search(G, trials=2000, seed=42):
    """Try to partition E(G) into two planar graphs G1, G2 via randomized greedy + SA."""
    rng = random.Random(seed)
    edges = list(G.edges())
    n = G.number_of_nodes()
    m = len(edges)
    if m > 6 * n - 12:
        return False, None, f"Too many edges: {m} > {6*n-12}"
    # Fast randomized greedy + local repair
    best_leftover = m
    for tr in range(trials):
        rng.shuffle(edges)
        G1 = nx.Graph(); G1.add_nodes_from(G.nodes())
        G2 = nx.Graph(); G2.add_nodes_from(G.nodes())
        leftover = []
        for u, v in edges:
            # Try adding to whichever graph has fewer edges first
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

# 1. Positive control: Sulanke's G_11 = K_6 join C_5 (chi = 9)
G_sulanke = make_join(nx.complete_graph(6), nx.cycle_graph(5))
ok, parts, msg = greedy_thickness2_search(G_sulanke, trials=300)
print("Positive control K_6 v C_5 (n=11, chi=9):", ok, msg)

# 2. Test complement of C_5 blowup (4,4,4,4,3) -> n=19, alpha=2 => chi >= 10, m=99 <= 102!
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

# WAIT: G19_c5 has K_8 subgraphs (4+4)! Remember K_9 has thickness 3, K_8 has thickness 2 (28 edges, max planar 18 -> 28 <= 36).
# What about smaller clique number?! E.g. C_5 blowup (3,3,3,3,3) is n=15, chi=8!
# What about **Andrasfai(3)** (8-vertex circulant, triangle-free, alpha=3), **Clebsch** (16 vertices, triangle-free, 40 edges, alpha=5 -> complement has 80 edges <= 84, chi >= 4? no),
# **Mycielski(C_5)** = Grötzsch graph (11 vertices, triangle-free, 20 edges, alpha=5)!
# WAIT A SECOND!! For a 10-chromatic graph with SMALLEST possible edge density and SMALLEST clique number:
# What about **circulant graphs C(n, S)** with alpha = 2 (complement is triangle-free circulant!)
# Wait: on n = 19, what triangle-free circulant has MAXIMUM degree?!
# Check ALL triangle-free circulants on n = 19 (chi >= 10), n = 20 (chi >= 10), n = 21 (chi >= 11), n = 23 (chi >= 12)!
for n in [19, 20, 21]:
    # Wait: by Mantel, any triangle-free graph on n with > n^2/4? No, max is floor(n^2/4).
    # For a circulant to be triangle-free, S subset {1..n//2} has no a, b, c in +-S with a+b+c = 0 mod n.
    # For n = 19, max odd-only subset S = {1,3,5,7,9} has 1+1+17? No, 1+9+9=19! Wait: {1,3,5,7,9} has 1+9+9=19 (triangle!).
    # Try finding largest triangle-free symmetric S in Z/nZ!
    best_S = []
    half = list(range(1, n//2 + 1))
    # Backtrack max triangle-free S
    def bt(idx, cur):
        nonlocal best_S
        if len(cur) + (len(half) - idx) <= len(best_S):
            return
        if idx == len(half):
            if len(cur) > len(best_S): best_S = cur[:]
            return
        x = half[idx]
        # Check if adding +-x creates a triangle with cur
        full = set()
        for a in cur: full.add(a); full.add(n - a)
        ok_x = True
        for a in full:
            if ((x + a) % n in full) or ((a - x) % n in full):
                ok_x = False; break
        if ok_x and (2 * x) % n not in full and (n - 2*x) % n not in full:
            bt(idx + 1, cur + [x])
        bt(idx + 1, cur)
    bt(0, [])
    # Build complement of circulant(n, best_S)
    G = nx.complete_graph(n)
    for u in range(n):
        for s in best_S:
            if G.has_edge(u, (u + s) % n):
                G.remove_edge(u, (u + s) % n)
    print(f"Circulant complement n={n}: best tri-free |S|={len(best_S)} ({best_S}), m(G)={G.number_of_edges()} (budget {6*n-12}), chi>={(n+1)//2}")
    if G.number_of_edges() <= 6*n - 12:
        ok, parts, msg = greedy_thickness2_search(G, trials=150)
        print("  result:", ok, msg)
EOF
