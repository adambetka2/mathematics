# Step 2269: Analyze Conway-99 84-vertex local spectrum and equations
mkdir -p .scratch/conway99_attack && python3 - <<'EOF'
import numpy as np

# === CONWAY 99-GRAPH (srg(99, 14, 1, 2)): DEEP STRUCTURAL, SPECTRAL & TERWILLIGER ANALYSIS ===
v, k, lam, mu = 99, 14, 1, 2
# Eigenvalues of A: k=14 (mult 1), r=3 (mult 54), s=-4 (mult 44)
# Let's analyze the 3-point / Terwilliger local algebra around a fixed vertex u!
# Subconstituents relative to u:
#   {u}: size 1
#   N(u): size 14 = 7 disjoint edges e_1,...,e_7 (matching 7*K_2)
#   M(u): size 84 = exact bijection with the 84 non-adjacent pairs {a,b} in N(u)!
#
# Wait: let's check EVERY exact local identity of the 84-vertex induced subgraph H = G[M(u)]!
# For each vertex x = {a, b} in M(u) (a in e_i, b in e_j, i != j):
#   1. Neighbors of x in N(u) are {a, b} (size 2).
#   2. Neighbors of x in M(u): 12 vertices!
#      Specifically:
#      - Since x ~ a and lam = 1, x and a have a UNIQUE common neighbor in G.
#        It cannot be u (x not ~ u) and cannot be partner(a) (since x not ~ partner(a),
#        otherwise partner(a) and a would have two common neighbors u and x!).
#        Wait: so the unique common neighbor of x={a,b} and a lies in M(u) and MUST be
#        of the form {a, c} for a unique c in N(u)\{a, partner(a), b}!
#        Wait: CAN c = partner(b)? Let's check!
#        If {a, b} ~ {a, partner(b)}:
#          - Common neighbors of a and {a,b}: {a, partner(b)} (1 common neighbor, ok!)
#          - Common neighbors of b and {a, partner(b)}: {a,b} AND partner(b) (size 2, ok since b not ~ {a, partner(b)}, mu=2!)
#          - Common neighbors of {a,b} and {a, partner(b)}: a (size 1, so NO other common neighbor!)
#        So for EACH of the 14 vertices a in N(u), the 12 vertices {a, y} (y in N(u)\{a, bar(a)})
#        form a PERFECT MATCHING (6 edges) in H = G[M(u)]!
#        Let's call these "star edges" (sharing one label in N(u)).
#        Total star edges in H: 14 * 6 = 84 edges!
#        Every vertex x = {a, b} is incident to EXACTLY 2 star edges (one at a, one at b),
#        and 10 "disjoint edges" to vertices {c, d} with {c, d} disjoint from {a, b}!
#      - Wait: what about triangles in H?
#        Every edge in G lies in a UNIQUE triangle!
#        - The 84 star edges ({a,b}, {a,c}) ALREADY lie in the triangle with a in N(u)!
#          THEREFORE NO STAR EDGE LIES IN ANY TRIANGLE INSIDE H!
#        - Every disjoint edge ({a,b}, {c,d}) in H has NO common neighbor in N(u) (since {a,b} cap {c,d} = empty)!
#          THEREFORE EVERY DISJOINT EDGE IN H LIES IN A UNIQUE TRIANGLE INSIDE H!
#          AND in that triangle ({a,b}, {c,d}, {e,f}), NONE of the three edges can be a star edge!
#          SO ALL THREE LABELS {a,b}, {c,d}, {e,f} ARE PAIRWISE DISJOINT 2-SETS IN N(u)!!
#        WAIT A SECOND!! CHECK THAT!!
#        Let T = ({a,b}, {c,d}, {e,f}) be a triangle in H!
#        Since no edge of T is a star edge, {a,b}, {c,d}, {e,f} are PAIRWISE DISJOINT!
#        AND HOW MANY DISJOINT EDGES ARE INCIDENT TO x = {a,b}? 10!
#        Since every disjoint edge lies in a unique disjoint triangle, the 10 disjoint neighbors
#        of x = {a,b} form 5 DISJOINT EDGES (5*K_2) in H!
#        Total disjoint edges in H: 84 * 10 / 2 = 420.
#        Total triangles in H: 420 / 3 = 140!
#        Check total triangles in G: 7 (containing u) + 84 (1 vertex in N(u), 2 in M(u)) + 140 (all 3 in M(u)) = 231! EXACT!!
#
# NOW CHECK THE EIGENVALUES OF H = G[M(u)] (84 x 84) AND THE 14 x 84 INCIDENCE MATRIX B!!
# Let N(u) = {0,1, ..., 13} with edges (0,1), (2,3), ..., (12,13).
# Build the EXACT 14 x 84 bipartite adjacency matrix B between N(u) and M(u)!
pairs = []
for i in range(14):
    for j in range(i+1, 14):
        if (i // 2) != (j // 2):
            pairs.append((i, j))
assert len(pairs) == 84

B = np.zeros((14, 84), dtype=float)
for idx, (i, j) in enumerate(pairs):
    B[i, idx] = 1.0
    B[j, idx] = 1.0

A_N = np.zeros((14, 14), dtype=float)
for m in range(7):
    A_N[2*m, 2*m+1] = 1.0
    A_N[2*m+1, 2*m] = 1.0

# Check B B^T:
BBt = B @ B.T
# Should equal 12 I + 0*A_N + 1*(J - I - A_N) = 11 I + J - A_N!
expected_BBt = 11 * np.eye(14) + np.ones((14, 14)) - A_N
print("B B^T exact match:", np.allclose(BBt, expected_BBt))
print("Eigenvalues of B B^T:", np.round(np.linalg.eigvalsh(BBt), 4))

# NOW LOOK AT THE MATRIX EQUATION FOR A_M = A[M(u), M(u)] (84 x 84)!!
# From A^2 + A - 12 I = 2 J:
# Block (u, M): 1_N^T B = 2 1_M^T -> checked (each col of B has sum 2)
# Block (N, N): 1_N 1_N^T + A_N^2 + B B^T + A_N - 12 I = 2 J_14
#   -> J_14 + I + (11 I + J_14 - A_N) + A_N - 12 I = 2 J_14 -> AUTOMATIC!
# Block (N, M): A_N B + B A_M + B = 2 J_{14,84}
#   ==> B A_M = 2 J_{14,84} - (A_N + I) B !!
# Block (M, M): B^T B + A_M^2 + A_M - 12 I = 2 J_{84}
#   ==> A_M^2 + A_M = 12 I + 2 J_{84} - B^T B !!
#
# WHOA!! STOP EVERYTHING!! LOOK AT THOSE TWO EQUATIONS FOR A_M (84 x 84)!!
# (1) B A_M = 2 J_{14,84} - (A_N + I) B
# (2) A_M^2 + A_M = 12 I + 2 J_{84} - B^T B
#
# Wait: COMPUTE THE EXACT EIGENVALUES OF THE RHS OF (2): R = 12 I + 2 J_{84} - B^T B !!
R = 12 * np.eye(84) + 2 * np.ones((84, 84)) - B.T @ B
eigR = np.linalg.eigvalsh(R)
vals, counts = np.unique(np.round(eigR, 6), return_counts=True)
print("Eigenvalues of A_M^2 + A_M = 12 I + 2 J - B^T B:")
for val, cnt in zip(vals, counts):
    # Solve x^2 + x = val -> x = (-1 +- sqrt(1 + 4 val))/2
    disc = 1 + 4 * val
    roots = ((-1 + np.sqrt(disc))/2, (-1 - np.sqrt(disc))/2) if disc >= -1e-9 else None
    print(f"  val = {val:8.4f} (mult {cnt:2d}) -> roots of x^2+x=val: {roots}")

# WAIT A SECOND!! LOOK AT B A_M = 2 J - (A_N + I) B!!
# What is the action of A_M on the 14-dimensional column space of B^T?!
# Let's compute (B A_M) B^T = (2 J_{14,84} - (A_N + I) B) B^T!!
RHS_N = (2 * np.ones((14, 84)) - (A_N + np.eye(14)) @ B) @ B.T
# Wait: since B B^T is invertible (eigenvalues 24, 12, 10!),
# A_M restricted to col(B^T) is COMPLETELY DETERMINED!
# Let P_B = B^T (B B^T)^{-1} B be the orthogonal projection onto col(B^T) (dim 14).
# Wait: does A_M leave col(B^T) INVARIANT?!
# Check if B A_M lies in row(B), i.e., if (2 J_{14,84} - (A_N + I) B) is a linear combination of rows of B!
M_target = 2 * np.ones((14, 84)) - (A_N + np.eye(14)) @ B
# Note 1_14^T B = 2 1_84^T, so 2 J_{14,84} = J_{14,14} B!
# Therefore B A_M = (J_{14} - A_N - I) B !!
C_14 = np.ones((14, 14)) - A_N - np.eye(14)
print("Exact B A_M = C_14 B?:", np.allclose(M_target, C_14 @ B))
print("Eigenvalues of C_14 (forced eigenvalues of A_M on 14-dim col(B^T)):", np.round(np.linalg.eigvalsh(C_14), 4))
# Since A_M is symmetric and B A_M = C_14 B, col(B^T) IS AN INVARIANT 14-DIM SUBSPACE OF A_M!!
# AND THEREFORE A_M = A_M|_{col(B^T)} (+) A_M|_{ker(B)} !!
# CHECK THE EXACT ACTION ON col(B^T)!!
# On col(B^T): A_M (B^T v) = (B A_M)^T v = B^T C_14 v!!
# So the 14 eigenvalues of A_M on col(B^T) are IDENTICAL to the eigenvalues of C_14:
#   12 (mult 1), -2 (mult 6), 0 (mult 7)!!
# AND on the 70-dim ker(B):
#   B^T B = 0 and J_{84} = 0 (since 1_84 in col(B^T)!),
#   SO ON ker(B) (dim 70), A_M^2 + A_M = 12 I_70 !!
#   MEANING EVERY EIGENVALUE OF A_M ON ker(B) IS EITHER +3 OR -4!!
# Let's check trace(A_M) = 0!!
# Trace on col(B^T) = 12*1 + (-2)*6 + 0*7 = 0!
# So trace on ker(B) MUST BE 0!!
# Let f_M = mult(+3) and g_M = mult(-4) on ker(B):
#   f_M + g_M = 70,  3 f_M - 4 g_M = 0  ==>  7 f_M = 280 ==> f_M = 40, g_M = 30!!
print("FORCED EXACT SPECTRUM OF 84-vertex induced subgraph H = G[M(u)]:")
print("  On col(B^T) (dim 14): 12^1, 0^7, (-2)^6")
print("  On ker(B)   (dim 70): 3^40, (-4)^30")
print("  Check trace:", 12*1 + 0*7 + (-2)*6 + 3*40 + (-4)*30)
print("  Check trace(A_M^2):", 144 + 24 + 360 + 480, "vs 84*12 =", 84*12)

# WAIT A SECOND!! COMPUTE THE EXACT 84 x 84 PROJECTION OF A_M ONTO col(B^T)!!
A_M_on_B = B.T @ np.linalg.solve(BBt, C_14 @ B)
vals_B = np.unique(np.round(A_M_on_B, 8))
print("Exact entries of A_M_on_B (projection of A_M onto col(B^T)):", vals_B)
# Check: on pairs (x, y) in M(u):
#   x = y: diag entry
#   |x cap y| = 1 (share 1 vertex in N(u)):
#   share an edge partner?
for (i1, j1) in [(0, 2)]:
    idx1 = pairs.index((i1, j1))
    by_rel = {}
    for idx2, (i2, j2) in enumerate(pairs):
        s1, s2 = {i1, j1}, {i2, j2}
        e1, e2 = {i1//2, j1//2}, {i2//2, j2//2}
        rel = (len(s1 & s2), len(e1 & e2))
        by_rel.setdefault(rel, set()).add(round(A_M_on_B[idx1, idx2], 6))
    print("A_M_on_B entries by (|vertex overlap|, |edge overlap|):", by_rel)
EOF
