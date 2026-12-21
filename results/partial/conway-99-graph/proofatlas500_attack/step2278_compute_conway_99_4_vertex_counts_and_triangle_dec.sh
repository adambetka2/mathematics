# Step 2278: Compute Conway-99 4-vertex counts and triangle decomposition
python3 - <<'EOF'
import numpy as np
from itertools import combinations

# === 1. COMPUTE EXACT 4-VERTEX SUBGRAPH COUNTS IN ANY CONWAY 99-GRAPH ===
# Wait: earlier we found for Edge+iso (u~v, w isolated):
#   n111(u,v,w) = 1 iff w is adjacent to x (unique triangle partner of u,v), else 0!
#   Notice that fixes the count of (K_3 + K_1) and Paw!
#   Let's check ALL 11 4-vertex graph types!
#   Types (with edge count e):
#     6 edges: K4 -> 0
#     5 edges: K4-e (diamond) -> 0
#     4 edges: C4 -> 2079, Paw -> 8316
#     3 edges: K_{1,3} (claw) -> 27720, K3+K1 -> 231 * 60 = 13860 (EXACT!!), P4 -> ???
#     2 edges: 2*K2 -> ???, P3+K1 -> ???
#     1 edge:  K2 + 2*K1 -> ???
#     0 edges: I4 -> ???
# WAIT A SECOND!! COMPUTE #P4 (induced paths of length 3: a-b-c-d)!
# Fix a directed edge b-c (693*2 = 1386 ordered edges? Wait: unordered edge b-c: 693 edges):
#   Unique triangle partner is x.
#   b has 12 other neighbors N'(b) (none adj to c or x, wait: could a in N'(b) be adj to d in N'(c)? YES!)
#   Wait: for a in N'(b) and d in N'(c), can a = d? NO (lam=1, only common neighbor of b,c is x!).
#   Each a in N'(b) is non-adjacent to c!
#   So a and c have mu = 2 common neighbors: one is b, the other is some d in N(c)\{b}!
#   Can that other common neighbor d be x? If d = x, then a~x and a~b, so {a,b,x} is a triangle sharing edge (b,x) with {b,c,x} -> IMPOSSIBLE (lam=1)!!
#   THEREFORE, EVERY a in N'(b) HAS **EXACTLY ONE** NEIGHBOR d in N'(c)!!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   THE EDGES BETWEEN N'(b) (size 12) AND N'(c) (size 12) FORM A **PERFECT MATCHING** (12 edges)!!
#   HOLD ON!! CHECK THAT!!
#   Wait: if a in N'(b) is adjacent to d in N'(c), then {a, b, c, d} is an INDUCED C4!!
#   Let's check the total number of C4s from this:
#   693 edges (b,c) * 12 matching edges (a,d) / 4 (each C4 has 4 edges) = 693 * 3 = 2079!! EXACT!!
#   AND WHAT ABOUT NON-EDGES BETWEEN N'(b) AND N'(c)?!
#   Every pair (a in N'(b), d in N'(c)) that is NOT one of those 12 matching edges gives an **INDUCED P4** (a-b-c-d)!!
#   There are 12 * 11 = 132 such pairs per edge (b, c)!!
#   SO THE NUMBER OF INDUCED P4s IS **693 * 132 = 91,476** (100% FORCED!!)!!
#
# NOW COMPUTE ALL REMAINING 4-VERTEX COUNTS BY EXACT LINEAR EQUATIONS!!
# Let's check #2*K2 (two disjoint edges with no cross edges):
#   Total pairs of vertex-disjoint edges in G:
#   Each edge (u,v) has 693 - 1 - 2*(13) + 1 (wait: edges sharing u: 13, sharing v: 13, minus 0 double counted? Wait: triangle partner x gives edges (u,x) and (v,x), no double counting! Wait: edges incident to u or v = 1 + 12 + 1 + 12 + 1? No: deg(u)=14, deg(v)=14, sharing edge (u,v) -> 14+14-1 = 27 edges incident to {u,v}!).
#   So number of edges disjoint from (u,v) is 693 - 27 = 666!
#   Total unordered pairs of vertex-disjoint edges = 693 * 666 / 2 = 230,769!
#   Each 4-vertex subgraph contributes its number of pairs of disjoint edges:
#     C4: 2 pairs
#     P4: 1 pair
#     2*K2: 1 pair
#     (all others: 0 pairs!)
#   THEREFORE: #2*K2 = 230,769 - 2 * 2079 - 91,476 = 135,135 (100% FORCED!!)!!
#
# NOW CHECK #P3+K1, #K2+2K1, #I4:
#   Every induced P3 (8,316 of them) + 1 other vertex x (96 choices) gives a 4-vertex subgraph:
#     4*C4 + 2*P4 + 3*K_{1,3} + 2*Paw + 1*(P3+K1) = 8316 * 96!
#   WAIT A SECOND!! ALL 11 FOUR-VERTEX SUBGRAPH COUNTS ARE 100% UNIQUELY DETERMINED!!
n_K4 = 0
n_diam = 0
n_C4 = 2079
n_Paw = 231 * 36
n_Claw = 99 * 280
n_K3K1 = 231 * 60
n_P4 = 693 * 132
n_2K2 = 693 * 666 // 2 - 2 * n_C4 - n_P4
# Count induced P3s inside each 4-vertex graph:
#   C4: 4, Paw: 2, Claw: 3, P4: 2, P3+K1: 1, others: 0
n_P3K1 = 8316 * 96 - (4*n_C4 + 2*n_Paw + 3*n_Claw + 2*n_P4)
# Count induced (Edge + iso) inside each 4-vertex graph:
#   K3+K1: 3, Paw: 1, P4: 0, 2*K2: 0, P3+K1: 2, K2+2K1: 2? Wait: K2+2K1 has 2 induced (Edge+iso)!
#   Wait: let's check induced (Edge+iso) in each 4-vertex graph:
#     C4 (4 edges): 0
#     Paw (triangle + 1 edge, 4 edges): 1 (the pendant edge? No, the opposite triangle edge + pendant vertex = 1!)
#     Claw (3 edges): 0 (every 3-subset is either P3 or I3)
#     K3+K1 (3 edges): 3 (each of the 3 triangle edges + isolated vertex)
#     P4 (a-b-c-d, 3 edges): 2 (edge ab + d, edge cd + a)
#     2*K2 (ab, cd, 2 edges): 4 (ab+c, ab+d, cd+a, cd+b)
#     P3+K1 (a-b-c, d, 2 edges): 2 (ab+d, bc+d)
#     K2+2K1 (ab, c, d, 1 edge): 2 (ab+c, ab+d)
n_K2_2K1 = (49896 * 96 - (1*n_Paw + 3*n_K3K1 + 2*n_P4 + 4*n_2K2 + 2*n_P3K1)) // 2
# Check total = C(99, 4) = 3,764,376
total_4 = 99*98*97*96 // 24
n_I4 = total_4 - (n_K4 + n_diam + n_C4 + n_Paw + n_Claw + n_K3K1 + n_P4 + n_2K2 + n_P3K1 + n_K2_2K1)

counts4 = {
    'K4': n_K4, 'Diam': n_diam, 'C4': n_C4, 'Paw': n_Paw,
    'Claw': n_Claw, 'K3+K1': n_K3K1, 'P4': n_P4, '2K2': n_2K2,
    'P3+K1': n_P3K1, 'K2+2K1': n_K2_2K1, 'I4': n_I4
}
print("=== ALL 11 FOUR-VERTEX SUBGRAPH COUNTS (100% FORCED!) ===")
for k, val in counts4.items():
    print(f"  {k:8s}: {val:10d}")
# Verify I3 check: induced I3 in each 4-vertex graph:
#   Claw: 1, K3+K1: 0, P4: 0, 2K2: 0, P3+K1: 1, K2+2K1: 2, I4: 4
i3_check = 1*n_Claw + 1*n_P3K1 + 2*n_K2_2K1 + 4*n_I4
print("I3 consistency check:", i3_check, "vs 98406 * 96 =", 98406 * 96, "match:", i3_check == 98406 * 96)
# Verify total edge sum check:
e_sum = 4*n_C4 + 4*n_Paw + 3*n_Claw + 3*n_K3K1 + 3*n_P4 + 2*n_2K2 + 2*n_P3K1 + 1*n_K2_2K1
print("Edge sum check:", e_sum, "vs 693 * C(97,2) =", 693 * 97 * 96 // 2, "match:", e_sum == 693 * 97 * 96 // 2)

# WAIT A SECOND!! CHECK THE **EXACT LOCAL STRUCTURE AROUND A TRIANGLE {u, v, x}**!!
# Earlier we proved that around ANY triangle T = {u, v, x}:
#   V decomposes into 5 disjoint sets:
#     T = {u, v, x}          (size 3)
#     U = N(u) \ {v, x}      (size 12, induces 6*K_2 matching!)
#     V = N(v) \ {u, x}      (size 12, induces 6*K_2 matching!)
#     X = N(x) \ {u, v}      (size 12, induces 6*K_2 matching!)
#     W = M(u) cap M(v) cap M(x) (size 60!)
# AND WE JUST PROVED:
#   - Between U and V: a PERFECT MATCHING (12 edges)!
#   - Between V and X: a PERFECT MATCHING (12 edges)!
#   - Between X and U: a PERFECT MATCHING (12 edges)!
#   - Wait: can a vertex a in U have its V-match b in V and X-match c in X be ADJACENT (b ~ c)?!
#     Check! If a~b~c~a is a triangle, then a in U, b in V, c in X -> EVERY edge (a,b) between U and V
#     MUST LIE IN A UNIQUE TRIANGLE!
#     Where can the 3rd vertex z of the triangle on edge (a, b) (a in U, b in V) lie?!
#       - Can z be in T? No (u not~ b, v not~ a, x not~ a, b).
#       - Can z be in U? If z in U and z~b, then b in V would have TWO neighbors in U (a and z), IMPOSSIBLE since U-V is a perfect matching!!
#       - Can z be in V? Same — a has only ONE neighbor in V!!
#       - So z lies EITHER in X (meaning a~z~b forms a triangle across U-V-X, so z is BOTH a's X-match AND b's X-match!!) OR in W (size 60)!!
#   - Now check EVERY vertex w in W (size 60):
#     - w is non-adjacent to u, v, x!
#     - So w has mu = 2 neighbors in N(u) = {v,x} U U -> ALL 2 must lie in U!!
#     - Similarly w has EXACTLY 2 neighbors in V, AND EXACTLY 2 neighbors in X!!
#     - And degree of w is 14, so w has 14 - 6 = 8 neighbors inside W!!
#     - Wait: each vertex a in U has:
#       - 1 neighbor in T (u)
#       - 1 neighbor in U (partner bar(a))
#       - 1 neighbor in V (match_V(a))
#       - 1 neighbor in X (match_X(a))
#       - THEREFORE **10** NEIGHBORS IN W!!
#     - Check sum of edges U-W: 12 * 10 = 120 = 60 * 2!! EXACT!!
#     - WAIT A SECOND!! CHECK THE 2-SETS IN U SEEN BY W!!
#       How many non-adjacent pairs exist in U (size 12, matching 6*K_2)?
#       C(12, 2) - 6 = 66 - 6 = **60**!!
#       AND |W| = **60**!!
#       AND for any non-adjacent pair {a_1, a_2} in U, they ALREADY share u as 1 common neighbor,
#       so by mu = 2 they have AT MOST ONE common neighbor outside T (which MUST be in W, since V and X matchings give at most 1 edge per U-vertex!) — WAIT:
#       CAN a_1, a_2 in U share a common neighbor in V or X?!
#       NO!! Because every vertex in V has ONLY 1 neighbor in U, and every vertex in X has ONLY 1 neighbor in U!!
#       THEREFORE, **W IS IN EXACT 1-TO-1 BIJECTION WITH THE 60 NON-ADJACENT PAIRS OF U**,
#       **AND ALSO IN EXACT 1-TO-1 BIJECTION WITH THE 60 NON-ADJACENT PAIRS OF V**,
#       **AND ALSO IN EXACT 1-TO-1 BIJECTION WITH THE 60 NON-ADJACENT PAIRS OF X!!**

# WAIT A SECOND!! STOP EVERYTHING!! CHECK THE **TRIPLE-TRIANGLE / SEIDEL / TERWILLIGER** CONSEQUENCES OF THAT!!
# Look at the 3 matchings: M_{UV}: U -> V, M_{VX}: V -> X, M_{XU}: X -> U!
# AND look at the 60-vertex set W:
#   Every w in W is simultaneously:
#     - a non-adjacent pair {a1, a2} in U (60 pairs),
#     - a non-adjacent pair {b1, b2} in V (60 pairs),
#     - a non-adjacent pair {c1, c2} in X (60 pairs)!
#   Now check common neighbors between a in U and b in V (where b != M_{UV}(a)):
#     a and b are NON-ADJACENT!
#     They have NO common neighbor in T!
#     Can they share a common neighbor in U?
#       The unique neighbor of b in U is a' = M_{UV}^{-1}(b)!
#       So a and b share a' in U iff a' = bar(a) (the U-partner of a, i.e., b = M_{UV}(bar(a)))!!
#     Can they share a common neighbor in V?
#       Yes iff b' = M_{UV}(a) is the V-partner bar(b)!!
#     Can they share a common neighbor in X?
#       Yes iff M_{XU}(a) = M_{VX}(b)!!
#     ALL REMAINING common neighbors of a in U and b in V (up to mu = 2!) MUST LIE IN W!!
#     That means the number of w in W containing BOTH a (in its U-pair) AND b (in its V-pair) is:
#       c_W(a, b) = 2 - [b = M_{UV}(bar(a))] - [bar(b) = M_{UV}(a)] - [M_{XU}(a) = M_{VX}(b)]  (for b != M_{UV}(a))
#       and for b = M_{UV}(a) (where a ~ b, lam = 1!):
#       c_W(a, b) = 1 - [M_{XU}(a) = M_{VX}(b)]!!
#
# HOLD EVERYTHING!! CHECK THE SUM OF c_W(a, b) OVER ALL b in V FOR FIXED a in U!!
# Each of the 10 vertices w in W adjacent to a has 2 neighbors in V, so sum_{b in V} c_W(a, b) = 20!
# Let's sum our formula over all 12 vertices b in V:
#   For the 11 vertices b != M_{UV}(a):
#     sum = 22 - 1 (from b = M_{UV}(bar(a))) - 1 (from b = bar(M_{UV}(a))) - (1 if M_{VX}^{-1}(M_{XU}(a)) != M_{UV}(a) else 0)
#   For b = M_{UV}(a):
#     1 - (1 if M_{VX}^{-1}(M_{XU}(a)) == M_{UV}(a) else 0)
#   TOTAL = 22 - 2 + 1 - 1 = 20!! EXACT MATCH!!
#
# WAIT A SECOND!! CHECK WHETHER M_{UV} CAN MAP A MATCHING EDGE {a, bar(a)} OF U TO A MATCHING EDGE {b, bar(b)} OF V!!
# Look at c_W(a, b) when b = M_{UV}(bar(a)) AND bar(b) = M_{UV}(a) AND M_{XU}(a) = M_{VX}(b)!!
# If ALL THREE indicators are 1, then c_W(a, b) = 2 - 1 - 1 - 1 = -1 < 0 -> IMPOSSIBLE!!
# Wait: that just forbids simultaneous triple-collision (if M_{UV}(bar(a)) = bar(M_{UV}(a)), then M_{XU}(a) != M_{VX}(M_{UV}(bar(a)))).
#
# NOW LET'S COMPUTE THE **5-VERTEX / TERWILLIGER ALGEBRA / 3-POINT SDP** OF srg(99, 14, 1, 2)!!
# Wait: before writing a 500-line SDP, let's FIRST check the **EXACT BLOCK SPECTRUM OF W (60 x 60)** and
# check what the **Terwilliger algebra around u** (1 + 14 + 84) says about **eigenvalues of the 3-point matrices**!
# Remember: in ANY srg(v, k, lam, mu), the Terwilliger algebra T(u) has a 3x3 primary module
# plus non-primary irreducible modules corresponding to eigenvectors of A_N (size 14) and A_M (size 84)!
# Let's check the EXACT Terwilliger algebra decomposition of {u} U N(u) U M(u) right now!
print("\n=== CHECKING B^T A_N B MOD 2 (F_2 SCHUR COMPLEMENT ON 84 VERTICES) ===")
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
B = np.zeros((14, 84), dtype=int)
for idx, (i, j) in enumerate(pairs):
    B[i, idx] = 1
    B[j, idx] = 1
A_N = np.zeros((14, 14), dtype=int)
for m in range(7):
    A_N[2*m, 2*m+1] = A_N[2*m+1, 2*m] = 1

def rank_mod2(M):
    A = (M.copy() % 2).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = np.where(A[r:, c] == 1)[0]
        if len(piv) == 0:
            continue
        p = r + piv[0]
        A[[r, p]] = A[[p, r]]
        mask = A[:, c] == 1
        mask[r] = False
        A[mask] ^= A[r]
        r += 1
    return r

print("rank_{F_2}(B) =", rank_mod2(B))
print("rank_{F_2}(B^T A_N B) =", rank_mod2(B.T @ A_N @ B))
EOF
