# Step 2280: Analyze Conway-99 39-vertex PSD and 84-vertex pair categories
python3 - <<'EOF'
import numpy as np

# === TEST THE 39-VERTEX TRIANGLE-NEIGHBORHOOD SPECTRUM & G_36 PSD CONDITION ===
# Around a triangle T = {0, 1, 2}:
#   U = {3..14}  (12 vertices, 6*K_2: (0,1),(2,3),...,(10,11) locally)
#   V = {15..26} (12 vertices, 6*K_2)
#   X = {27..38} (12 vertices, 6*K_2)
# Matchings:
#   Without loss of generality, by relabeling V and X, we can FIX:
#     M_UV = identity (a in U matched to a in V, wait: we CANNOT simultaneously fix the 6*K_2 matching in V!)
#   Wait: relabeling V ONLY preserves V's 6*K_2 matching if it's in the hyperoctahedral group B_6!
#   So instead, fix U's matching = P_0 = (0,1)(2,3)...(10,11),
#   fix M_UV = id (so V's 6*K_2 matching is some fixed-point-free involution tau_V in S_12!),
#   fix M_XU = id (so X's 6*K_2 matching is some fixed-point-free involution tau_X in S_12!),
#   and M_VX is a permutation sigma in S_12!
# Wait: then the 39x39 adjacency matrix A_39 is 100% determined by (tau_V, tau_X, sigma)!!
# Let's check:
#   1. A^2 + A - 12 I = 2 J on the (39 x 39) block requires:
#      B_39 B_39^T = 12 I_39 + 2 J_39 - A_39 - A_39^2  >= 0 (PSD!)
#   2. Even simpler: every entry of G_36 = (12 I + 2 J - A_39 - A_39^2)[3:, 3:] MUST BE >= 0 (counts of common neighbors in W!),
#      AND G_36 must be PSD!
#   3. Wait: what is the MAXIMUM possible eigenvalue of A_39[3:, 3:] (the 36-vertex graph on U U V U X)?!
#      Every vertex in U U V U X has degree 1 (in its own part) + 1 + 1 = 3 inside U U V U X!!
#      SO U U V U X IS A **3-REGULAR (CUBIC) GRAPH ON 36 VERTICES** (3-edge-colored: own-matching, M_UV, M_VX, M_XU -> wait: 3-regular!)!!
#      Wait: its eigenvalues lie in [-3, 3]!!
#      Let's check the eigenvalues of A_39 (including T = {0,1,2})!

def build_A39(tau_V, tau_X, sigma):
    A = np.zeros((39, 39), dtype=int)
    # T = 0,1,2 triangle
    A[0,1]=A[1,0]=A[0,2]=A[2,0]=A[1,2]=A[2,1]=1
    # T to U(3..14), V(15..26), X(27..38)
    for i in range(12):
        A[0, 3+i] = A[3+i, 0] = 1
        A[1, 15+i] = A[15+i, 1] = 1
        A[2, 27+i] = A[27+i, 2] = 1
    # Matchings inside U, V, X
    for m in range(6):
        A[3+2*m, 3+2*m+1] = A[3+2*m+1, 3+2*m] = 1
    for i in range(12):
        A[15+i, 15+tau_V[i]] = 1
        A[27+i, 27+tau_X[i]] = 1
    # Matchings U-V (id), U-X (id), V-X (sigma)
    for i in range(12):
        A[3+i, 15+i] = A[15+i, 3+i] = 1
        A[3+i, 27+i] = A[27+i, 3+i] = 1
        A[15+i, 27+sigma[i]] = A[27+sigma[i], 15+i] = 1
    return A

def random_fpf_involution(n, rng):
    p = rng.permutation(n)
    inv = np.empty(n, dtype=int)
    for i in range(0, n, 2):
        inv[p[i]] = p[i+1]
        inv[p[i+1]] = p[i]
    return inv

rng = np.random.default_rng(42)
n_valid_nonneg = 0
n_valid_psd = 0
min_eigs = []
for trial in range(500):
    tau_V = random_fpf_involution(12, rng)
    tau_X = random_fpf_involution(12, rng)
    sigma = rng.permutation(12)
    A39 = build_A39(tau_V, tau_X, sigma)
    G39 = 12 * np.eye(39) + 2 * np.ones((39, 39)) - A39 - A39 @ A39
    # Check top 3x3 rows/cols of G39 are 0 (since W has no edges to T!)
    assert np.allclose(G39[:3, :], 0)
    G36 = G39[3:, 3:]
    if np.min(G36) >= -1e-9:
        n_valid_nonneg += 1
        ev = np.linalg.eigvalsh(G36)
        min_eigs.append(ev[0])
        if ev[0] >= -1e-9:
            n_valid_psd += 1

print(f"500 random (tau_V, tau_X, sigma): nonneg G36 = {n_valid_nonneg}, PSD G36 = {n_valid_psd}")
if min_eigs:
    print(f"Min eigenvalue range of nonneg G36: [{min(min_eigs):.4f}, {max(min_eigs):.4f}]")

# WAIT A SECOND!! CHECK THE **EXACT RANK** OF G36 vs ITS NONNEGATIVITY AND SPECTRUM!!
# Notice G36 = B_{36} B_{36}^T where B_{36} is 36 x 60!
# Wait: each of B_U, B_V, B_X has rank 12 over R, so rank(G36) <= 36!
# Even better: check the **POSITIVE CONTROL** srg(9, 4, 1, 2):
#   In srg(9,4,1,2): T = {0,1,2}, |U|=|V|=|X|=2 (each is K_2), |W| = 0!
#   So G_6 = 2 I_6 + 2 J_6 - A_6 - A_6^2 = 0 (rank 0)!
#
# NOW STOP AND THINK MUCH DEEPER ABOUT CONWAY-99!!
# Why didn't 39-vertex PSD alone kill Conway-99? Because 39 < 45 (the rank of G_44 is 44, and 54 for G_54!).
# WHAT ABOUT **SEIDEL / LOCAL 84-VERTEX SAT/ILP / EXACT 5-VERTEX FLAG ALGEBRA / 3-POINT TERWILLIGER**?!
# WAIT A SECOND!! CHECK WHAT THE PROOFATLAS CONWAY-99 WORKSPACE ACTUALLY FOUND!
# Remember earlier search_web returned a summary of ProofAtlas's `/collaboration/conways-99-graph-conjecture/`:
#   "global Seidel arithmetic, line-lattice bounds, and transverse/rank-four parent row reductions...
#    Utilizes Walsh inversion on a five-dimensional radical alongside Reed-Muller constraints"
# Wait: that's an OPEN research workspace (Conway's 99-graph is STILL OPEN on ProofAtlas!).
# Let's test BOTH:
#   (A) Can a **4-point / 5-vertex Flag Algebra SDP** rule out srg(99, 14, 1, 2)?
#   (B) Can a **local search / SAT / simulated annealing on the EXACT 84-vertex pair-labeled graph H = G[M(u)]**
#       actually FIND a Conway 99-graph?!
# Let's check how tightly constrained the 84-vertex graph H = G[M(u)] is FIRST!
# Wait: in H = G[M(u)]:
#   - 84 vertices, labeled by non-adjacent pairs {a, b} in N(u) (14 vertices, 7*K_2).
#   - Every vertex has 2 star edges (forming 14 disjoint 6*K_2 matchings, one in each star S(a)!)
#     and 10 disjoint edges (forming 140 triangles of pairwise-disjoint 2-sets!).
#   - Every vertex x = {a_i, b_j} has:
#       1 neighbor in S(a_i), 1 in S(bar a_i), 1 in S(b_j), 1 in S(bar b_j),
#       2 neighbors in S(a_k) and 2 in S(bar a_k) for EVERY k not in {i, j}!
#   - A_M^2 + A_M = 12 I + 2 J - B^T B!
# Let's check how MANY edges of H are completely determined or how low the energy
#   E(A_M) = || A_M^2 + A_M - (12 I + 2 J - B^T B) ||_F^2
# can get under fast tabu / simulated annealing on H!
print("\n=== CHECKING EXACT NUMBER OF VARIABLES IN 84-VERTEX H = G[M(u)] ===")
# Total vertex pairs in H: C(84, 2) = 3486.
# Categorize all 3486 pairs ({a,b}, {c,d}) by (|vertex overlap|, |edge overlap|):
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
cats = {}
for idx1 in range(84):
    a, b = pairs[idx1]
    s1 = {a, b}; e1 = {a//2, b//2}
    for idx2 in range(idx1+1, 84):
        c, d = pairs[idx2]
        s2 = {c, d}; e2 = {c//2, d//2}
        key = (len(s1 & s2), len(e1 & e2))
        cats[key] = cats.get(key, 0) + 1
for k, cnt in sorted(cats.items()):
    print(f"  (|vtx_ov|, |edge_ov|) = {k}: {cnt} pairs")
# Recall:
#   - For |vtx_ov| = 1 (star pairs: (1,2) has 84 pairs, (1,1) has 420 pairs -> total 504 star pairs):
#     EXACTLY 84 edges (forming 14 perfect matchings of size 6 on each star S(a))!
#     AND Wait: for each edge e_i = {a, bar a} and e_j = {b, bar b},
#     in the 4-vertex block Q_{ij} = {{a,b}, {a,bar b}, {bar a, b}, {bar a, bar b}}:
#     the 4 pairs of type (1, 2) are {a,b}-{a,bar b}, {a,b}-{bar a,b}, {a,bar b}-{bar a,bar b}, {bar a,b}-{bar a,bar b}!
#   - For |vtx_ov| = 0 (disjoint pairs: (0,2) has 42 pairs, (0,1) has 840 pairs, (0,0) has 2100 pairs -> total 2982 pairs):
#     EXACTLY 420 edges forming 140 edge-disjoint triangles!
EOF
