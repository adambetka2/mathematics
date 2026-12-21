# Step 2467: Screen #414 Total Coloring and #436 BEC Packing in Z3
python3 - <<'EOF'
import time, random
from z3 import *
import networkx as nx

# === QUICK SCREEN 1: #414 Total Coloring Conjecture (Delta=6,7 on n=9..14, complements of small regular graphs!) ===
# Note: chi''(G) <= Delta + 2.
def check_total_coloring(name, G):
    Delta = max(dict(G.degree()).values())
    k = Delta + 2
    s = Solver()
    s.set("timeout", 5000)
    V = list(G.nodes()); E = list(G.edges())
    cv = {v: Int(f"v_{v}") for v in V}
    ce = {i: Int(f"e_{i}") for i in range(len(E))}
    for v in V: s.add(cv[v] >= 0, cv[v] < k)
    for i in range(len(E)): s.add(ce[i] >= 0, ce[i] < k)
    for i, (u, v) in enumerate(E):
        s.add(cv[u] != cv[v], ce[i] != cv[u], ce[i] != cv[v])
    inc = {v: [] for v in V}
    for i, (u, v) in enumerate(E):
        inc[u].append(ce[i]); inc[v].append(ce[i])
    for v in V:
        if len(inc[v]) > 1: s.add(Distinct(inc[v]))
    # Symmetry break on vertex 0 and its incident edges
    s.add(cv[V[0]] == 0)
    for idx, var in enumerate(inc[V[0]]):
        s.add(var == idx + 1)
    r = s.check()
    if r != sat:
        print(f"!!! TOTAL COLORING ALERT {name}: Delta={Delta}, k={k} -> {r} !!!")
    return r

print("=== Testing #414 Total Coloring on complements of 3-reg (n=10), 4-reg (n=11,12), random 6/7-reg ===")
# Complements of all cubic graphs on 10 vertices (Delta = 6!)
n_ok = 0
for g_name, G in [
    ("comp(Petersen)", nx.complement(nx.petersen_graph())),
    ("comp(C10_prism)", nx.complement(nx.circular_ladder_graph(5))),
    ("comp(K5,5-M)", nx.complement(nx.circulant_graph(10, [1, 5]))),
]:
    r = check_total_coloring(g_name, G)
    if r == sat: n_ok += 1
# Random 6-regular on n=9,11,13, 7-regular on n=10,12,14 (odd/even conformal-critical candidates!)
for n, d in [(9,6),(11,6),(13,6),(10,7),(12,7),(14,7),(11,8),(13,8)]:
    for seed in range(10):
        G = nx.random_regular_graph(d, n, seed=seed)
        if check_total_coloring(f"reg({n},{d})#{seed}", G) == sat: n_ok += 1
print(f"Total Coloring #414 screen: {n_ok}/83 SAT (all <= Delta+2)")

# === QUICK SCREEN 2: #436 BEC Graph Packing (Delta1=3, Delta2=3, n=16!) ===
# Does EVERY pair of 3-regular graphs on 16 vertices pack into K_16?
# (i.e. is there a bijection pi: [16]->[16] mapping edges of G2 to non-edges of G1?)
def check_pack(G1, G2):
    n = G1.number_of_nodes()
    s = Solver()
    s.set("timeout", 5000)
    # x[i][j] = True iff vertex i of G2 is mapped to vertex j of G1
    x = [[Bool(f"x_{i}_{j}") for j in range(n)] for i in range(n)]
    for i in range(n):
        s.add(AtLeast(*x[i], 1), AtMost(*x[i], 1))
    for j in range(n):
        col = [x[i][j] for i in range(n)]
        s.add(AtLeast(*col, 1), AtMost(*col, 1))
    e1 = set(G1.edges()) | {(v, u) for u, v in G1.edges()}
    for u2, v2 in G2.edges():
        for u1, v1 in e1:
            s.add(Or(Not(x[u2][u1]), Not(x[v2][v1])))
    return s.check()

print("\n=== Testing #436 BEC Packing (Delta1=3, Delta2=3, n=16) ===")
# Structured 3-regular graphs on 16 vertices:
cands16 = [
    ("4K4", nx.disjoint_union_all([nx.complete_graph(4)]*4)),
    ("MobiusKantor", nx.moebius_kantor_graph()),
    ("Petersen+K33", nx.disjoint_union(nx.petersen_graph(), nx.complete_bipartite_graph(3,3))),
    ("2K4+Q3", nx.disjoint_union_all([nx.complete_graph(4), nx.complete_graph(4), nx.cubical_graph()])),
    ("K4+2K33", nx.disjoint_union_all([nx.complete_graph(4), nx.complete_bipartite_graph(3,3), nx.complete_bipartite_graph(3,3)])),
    ("Circ16(1,8)", nx.circulant_graph(16, [1, 8])),
    ("Circ16(3,8)", nx.circulant_graph(16, [3, 8])),
    ("Rand3_0", nx.random_regular_graph(3, 16, seed=0)),
    ("Rand3_1", nx.random_regular_graph(3, 16, seed=1)),
]
# Also try dense-triangle / K4-minus-e 3-regular graphs on 16 vertices!
# Two diamonds + ...
p_ok = 0; p_tot = 0
for i in range(len(cands16)):
    for j in range(i, len(cands16)):
        p_tot += 1
        r = check_pack(cands16[i][1], cands16[j][1])
        if r == sat: p_ok += 1
        else: print(f"!!! BEC PACKING ALERT: {cands16[i][0]} vs {cands16[j][0]} -> {r} !!!")
print(f"BEC #436 (n=16, Delta=3,3): {p_ok}/{p_tot} packed!")
EOF
