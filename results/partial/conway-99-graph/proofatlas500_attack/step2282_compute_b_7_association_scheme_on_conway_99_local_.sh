# Step 2282: Compute B_7 association scheme on Conway-99 local graph
python3 - <<'EOF'
import numpy as np

# === 1. EXACT 6-CLASS B_7 ASSOCIATION SCHEME ON THE 84 VERTICES OF M(u) ===
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
assert len(pairs) == 84

rels = [(2,2), (1,2), (1,1), (0,2), (0,1), (0,0)]
D = {r: np.zeros((84, 84), dtype=float) for r in rels}
for x, (a, b) in enumerate(pairs):
    sx, ex = {a, b}, {a//2, b//2}
    for y, (c, d) in enumerate(pairs):
        sy, ey = {c, d}, {c//2, d//2}
        r = (len(sx & sy), len(ex & ey))
        D[r][x, y] = 1.0

# Verify they form a COMMUTATIVE association scheme (all D[r] commute!)
comm_err = max(np.max(np.abs(D[r1] @ D[r2] - D[r2] @ D[r1])) for r1 in rels for r2 in rels)
print("B_7 6-class scheme commutativity error:", comm_err)
for r in rels:
    print(f"  valency k_{r} = {int(D[r][0].sum())}")

# Simultaneously diagonalize the 6-class scheme using a random linear combination
rng = np.random.default_rng(123)
M_rand = sum(rng.normal() * D[r] for r in rels)
evals, evecs = np.linalg.eigh(M_rand)

# Cluster into exact common eigenspaces
clusters = []
used = np.zeros(84, dtype=bool)
for i in range(84):
    if used[i]: continue
    idx = np.where(np.abs(evals - evals[i]) < 1e-7)[0]
    used[idx] = True
    clusters.append(idx)

print(f"\nNumber of common eigenspaces: {len(clusters)} (dimensions: {[len(c) for c in clusters]})")
# Compute the P-matrix (eigenvalue of each D[r] on each eigenspace)!
P = np.zeros((len(clusters), len(rels)))
for ci, c in enumerate(clusters):
    v = evecs[:, c[0]]
    for ri, r in enumerate(rels):
        P[ci, ri] = float(v @ (D[r] @ v))

print("P-matrix (rows = eigenspaces [dim], cols = (2,2), (1,2), (1,1), (0,2), (0,1), (0,0)):")
for ci, c in enumerate(clusters):
    print(f"  V_{ci} (dim {len(c):2d}): " + "  ".join(f"{P[ci, ri]:6.1f}" for ri in range(len(rels))))

# Identify which eigenspaces are inside col(B^T) (dim 14 = 1 + 7 + 6) vs ker(B) (dim 70)!
# Notice B^T B = 2 D_{22} + D_{12} + D_{11}!!
B = np.zeros((14, 84))
for idx, (a, b) in enumerate(pairs):
    B[a, idx] = B[b, idx] = 1.0
BtB = B.T @ B
print("Check B^T B = 2 I + D_{12} + D_{11}:", np.allclose(BtB, 2*D[(2,2)] + D[(1,2)] + D[(1,1)]))

for ci, c in enumerate(clusters):
    v = evecs[:, c[0]]
    eig_BtB = float(v @ (BtB @ v))
    print(f"  V_{ci} (dim {len(c):2d}): eig(B^T B) = {eig_BtB:6.1f}  ({'col(B^T)' if eig_BtB > 0.5 else 'ker(B)'})")

# === 2. CHECK THE EXACT FEASIBLE POLYTOPE FOR (p12, p11, p02, p01, p00) ===
# Recall:
#   p12 + 10 p11 = 1           => p11 = (1 - p12)/10
#   p12 + p02 + 10 p01 = 1     => p01 = (1 - p12 - p02)/10
#   20 p11 + 20 p01 + 80 p00 = 20
#     => 2(1 - p12) + 2(1 - p12 - p02) + 80 p00 = 20
#     => 80 p00 = 16 + 4 p12 + 2 p02
#     => p00 = (8 + 2 p12 + p02) / 40
# SO THE ENTIRE REYNOLDS AVERAGE bar(A_M) HAS ONLY **TWO** FREE PARAMETERS:
#   x = p12 in [0, 1]  (fraction of {a,b}~{a,bar b} edges, out of 84)
#   y = p02 in [0, 1]  (fraction of {a,b}~{bar a,bar b} edges, out of 42)
#   with x + y <= 1 (since p01 = (1 - x - y)/10 >= 0)!
#
# NOW COMPUTE THE EXACT EIGENVALUE OF bar(A_M) ON EACH OF THE 3 EIGENSPACES OF ker(B)!!
print("\n=== EIGENVALUES OF bar(A_M)(x=p12, y=p02) ON EVERY EIGENSPACE ===")
for ci, c in enumerate(clusters):
    # eig(bar A_M) = x P[ci,1] + ((1-x)/10) P[ci,2] + y P[ci,3] + ((1-x-y)/10) P[ci,4] + ((8+2x+y)/40) P[ci,5]
    c0 = P[ci,2]/10 + P[ci,4]/10 + 8*P[ci,5]/40
    cx = P[ci,1] - P[ci,2]/10 - P[ci,4]/10 + 2*P[ci,5]/40
    cy = P[ci,3] - P[ci,4]/10 + P[ci,5]/40
    print(f"  V_{ci} (dim {len(c):2d}): eig(bar A_M) = {c0:7.4f} + ({cx:7.4f})*p12 + ({cy:7.4f})*p02")

# WAIT A SECOND!! CHECK THE GLOBAL AVERAGE OF p12 AND p02 OVER ALL 99 VERTICES u!!
# WHAT IS AN EDGE OF TYPE (1, 2) IN M(u)?!
# Look at u, a, b, bar b, x={a,b}, y={a,bar b}:
#   u ~ b ~ bar b ~ u (triangle 1)
#   a ~ x ~ y ~ a     (triangle 2)
#   u ~ a, b ~ x, bar b ~ y!
#   THAT'S A **TRIANGULAR PRISM** K_3 □ K_2 (6 vertices, 9 edges: two disjoint triangles joined by a 3-matching)!!
#   HOLD EVERYTHING!! STOP!! FREEZE!!
#   CHECK EVERY SINGLE EDGE OF THAT 6-VERTEX SUBGRAPH {u, b, bar b, a, x, y}!!
#   - Triangle 1: {u, b, bar b} (3 edges)
#   - Triangle 2: {a, x, y}     (3 edges)
#   - 3 matching edges between them: u~a, b~x, bar b~y (3 edges)
#   - Can there be ANY OTHER edges between Triangle 1 and Triangle 2?!
#     - u not~ x, u not~ y (since x, y in M(u))
#     - a not~ b, a not~ bar b (since a in different edge e_i of N(u)!)
#     - b not~ y (since y = {a, bar b}!), bar b not~ x (since x = {a, b}!)
#   SO EVERY SINGLE (1, 2) EDGE IN M(u) IS **EXACTLY** AN INDUCED TRIANGULAR PRISM (K_3 □ K_2) CONTAINING u!!
#   AND WHAT IS AN EDGE OF TYPE (0, 2) IN M(u)?!
#   Look at u, a, bar a, b, bar b, x={a,b}, y={bar a, bar b}:
#     - Triangles {u, a, bar a} and {u, b, bar b}
#     - x ~ a, x ~ b, y ~ bar a, y ~ bar b, x ~ y!
#     - Plus the unique triangle partner z of (x, y)!
#   Notice EVERY induced triangular prism K_3 □ K_2 has 6 vertices, and for EACH of its 6 vertices u,
#   the opposite edge in the prism is a (1, 2) edge in M(u)!!
#   So sum_{u in V} (# of (1,2) edges in M(u)) = 6 * (# of triangular prisms K_3 □ K_2 in G)!!

# === 3. ALSO CHECK: WHAT ABOUT THE 4-VERTEX BLOCKS Q_{ij} = {{a,b},{a,bar b},{bar a,b},{bar a,bar b}}?! ===
# Look at ANY pair of edges {e_i, e_j} in N(u) (21 pairs of edges!).
# On the 4 vertices of Q_{ij}, the 4 edges of type (1,2) form a 4-cycle C_4, and the 2 edges of type (0,2) are its 2 diagonals!
# Can Q_{ij} contain:
#   - Two adjacent (1,2) edges, e.g., {a,b}~{a,bar b} AND {a,b}~{bar a,b}?
#     YES! Because {a,b} has 1 star edge in S(a) (which is {a,bar b}) and 1 star edge in S(b) (which is {bar a,b})!
#   - A triangle inside Q_{ij}?
#     NO!! Because every star edge (1,2) ALREADY lies in a triangle with a or b in N(u), so NO triangle in H contains any (1,2) edge!!
#     THEREFORE Q_{ij} IS **TRIANGLE-FREE** (contains NO K_3)!
#     Wait: EVEN STRONGER! If {a,b}~{a,bar b} (a (1,2) edge) AND {a,bar b}~{bar a, b} (a (0,2) edge):
#     Can {a,b} ALSO be adjacent to {bar a, b}? NO, that would make a triangle with {a,bar b}!
#     What about {a,b}~{a,bar b}, {a,bar b}~{bar a,bar b}, {bar a,bar b}~{bar a,b}, {bar a,b}~{a,b} (all four (1,2) edges = C_4)?
#     CHECK! If Q_{ij} is a C_4 of four (1,2) edges:
#     Then {a,b} and {bar a, bar b} are NON-ADJACENT and have TWO common neighbors {a, bar b} and {bar a, b} -> ok (mu=2)!
#     AND look at {a, b} and bar a: {a,b} not~ bar a, common neighbors are {bar a, b} and a (since a ~ bar a and a ~ {a,b}!) -> size 2 -> ok!
#     Wait: THAT'S ACTUALLY A **K_3 □ K_3** (9-vertex srg(9,4,1,2)!!) ON {u, a, bar a, b, bar b} U Q_{ij}!!
#     CHECK IT!!
#       Vertices: {u, a, bar a, b, bar b, {a,b}, {a,bar b}, {bar a,b}, {bar a,bar b}} (9 vertices!)
#       If Q_{ij} is a C_4 of four (1,2) edges, then EVERY vertex in those 9 has degree 4 inside those 9,
#       forming an INDUCED srg(9, 4, 1, 2) = K_3 □ K_3!!
print("\nKey insight: Every C_4 of (1,2)-edges inside Q_{ij} is an induced K_3 □ K_3 = srg(9,4,1,2)!")
print("Wait: Can srg(99,14,1,2) contain an induced srg(9,4,1,2)?!")
# Check Cauchy interlacing / Hoffman bound on an induced 4-regular 9-vertex subgraph!!
# In srg(99, 14, 1, 2), average degree of a 9-vertex induced subgraph S is constrained by:
#   Hoffman-Haemers eigenvalue interlacing:
#   Let d_S = average degree of S (size m = 9).
#   Since A has eigenvalues 14^1, 3^54, (-4)^44:
#   By Haemers's quotient matrix bound:
#     d_S <= (m/v)*k + (1 - m/v)*r = (9/99)*14 + (90/99)*3 = 14/11 + 30/11 = 44/11 = **4.000000 EXACTLY**!!
# WHOA!! STOP EVERYTHING!!
#   (9/99)*14 + (90/99)*3 = (126 + 270)/99 = 396/99 = **4**!!
#   EQUALITY IN HAEMERS'S QUOTIENT BOUND MEANS:
#   ANY 9-vertex induced srg(9,4,1,2) INSIDE srg(99,14,1,2) IS AN **EXACT EQUITABLE PARTITION**
#   (every vertex outside S has EXACTLY (9 * 10)/90 = **1** neighbor in S!!)!!
print("Haemers bound on ANY 9-vertex induced subgraph S of srg(99,14,1,2): avg_deg(S) <= (9*14 + 90*3)/99 = 4.0000 EXACTLY!")
print("Wait: EVERY vertex in S=srg(9,4,1,2) has 10 edges to V\\S (90 vertices), so EVERY vertex outside S has EXACTLY 1 neighbor in S!")
EOF
