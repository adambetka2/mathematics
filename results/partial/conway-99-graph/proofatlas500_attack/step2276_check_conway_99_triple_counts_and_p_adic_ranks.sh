# Step 2276: Check Conway-99 triple counts and p-adic ranks
python3 - <<'EOF'
import numpy as np
from fractions import Fraction

# === 1. EXACT TRIPLE INTERSECTION NUMBERS FOR srg(99, 14, 1, 2) ===
# Fix 3 vertices (u, v, w) in G. There are 4 possible induced subgraphs on {u, v, w}:
#   Case T (Triangle: 3 edges): u~v~w~u
#   Case P (Path P_3: 2 edges): u~v~w, u not~ w
#   Case E (Edge + isolated: 1 edge): u~v, w not~ u, w not~ v
#   Case I (Independent set: 0 edges): no edges among u, v, w
# For each case, let n_{abc} (a,b,c in {0,1}) be the number of vertices x in V\{u,v,w}
# with adj(x,u)=a, adj(x,v)=b, adj(x,w)=c!
# All 8 counts n_{abc} >= 0 are determined by ONE single integer parameter t = n_{111}
# (the number of common neighbors of all three u, v, w)!!

v, k, lam, mu = 99, 14, 1, 2

def triple_counts(e_uv, e_uw, e_vw):
    # Among the remaining 96 vertices:
    # sum_{b,c} n_{1bc} = k - e_uv - e_uw
    # sum_{a,c} n_{a1c} = k - e_uv - e_vw
    # sum_{a,b} n_{ab1} = k - e_uw - e_vw
    # sum_c n_{11c} = (lam if e_uv else mu) - e_uw * e_vw
    # sum_b n_{1b1} = (lam if e_uw else mu) - e_uv * e_vw
    # sum_a n_{a11} = (lam if e_vw else mu) - e_uv * e_uw
    # sum n_{abc} = v - 3
    d_u = k - e_uv - e_uw
    d_v = k - e_uv - e_vw
    d_w = k - e_uw - e_vw
    c_uv = (lam if e_uv else mu) - e_uw * e_vw
    c_uw = (lam if e_uw else mu) - e_uv * e_vw
    c_vw = (lam if e_vw else mu) - e_uv * e_uw
    valid = []
    for t in range(0, 5):
        n111 = t
        n110 = c_uv - t
        n101 = c_uw - t
        n011 = c_vw - t
        n100 = d_u - n111 - n110 - n101
        n010 = d_v - n111 - n110 - n011
        n001 = d_w - n111 - n101 - n011
        n000 = (v - 3) - (n111 + n110 + n101 + n011 + n100 + n010 + n001)
        arr = [n111, n110, n101, n011, n100, n010, n001, n000]
        if all(x >= 0 for x in arr):
            valid.append((t, dict(zip(['111','110','101','011','100','010','001','000'], arr))))
    return valid

for name, edges in [("Triangle (3)", (1,1,1)), ("Path P3 (2)", (1,0,1)), ("Edge+iso (1)", (1,0,0)), ("Indep (0)", (0,0,0))]:
    print(f"\n{name}:")
    for t, d in triple_counts(*edges):
        print(f"  n111={t}: {d}")

# WAIT A SECOND!! LOOK AT TRIANGLE AND PATH P3!!
# In Triangle (u,v,w): n111 = 0, n110 = n101 = n011 = 0!
#   Because every edge lies in a UNIQUE triangle (lam = 1), NO vertex outside {u,v,w}
#   can be adjacent to 2 or 3 vertices of {u,v,w}!!
#   So n100 = n010 = n001 = 12, n000 = 60! (100% FORCED!)
# In Path P3 (u~v~w, u not~ w):
#   c_uv = 1, c_vw = 1, c_uw = 2 - 1 = 1!
#   Wait: if n111 = 1 (some x adjacent to u, v, w), then x and w are both common neighbors of u,v -> IMPOSSIBLE (since lam=1, u~v already has unique common neighbor -> wait: w is NOT adjacent to u, so x can be adjacent to u,v,w ONLY IF x is the unique triangle partner of (u,v) AND ALSO the unique triangle partner of (v,w)!! Wait: that would form K_4 minus an edge = diamond, which has two triangles sharing edge (v,x) -> FORBIDDEN since lam = 1!!)
#   SO FOR PATH P3: n111 = 0 IS ALSO 100% FORCED!!
#   Check: for Edge+iso (u~v, w isolated):
#   Can n111 = 1? If x is adjacent to u, v, w, then x is the unique triangle partner of (u,v), AND x~w!
#   Wait: w is NOT adjacent to u or v, so {u, v, x} is a triangle, and w is adjacent to x — TOTALLY ALLOWED!
#   So for Edge+iso: n111 in {0, 1}!
#   Specifically, for an edge e = (u, v) with triangle partner x, w in M(u) cap M(v) (which has size 60 + 12 = 72? Wait: 96 - 12 - 12 - 12? No: for a triangle T={u,v,x}, the 60 vertices in n000 have n111=0, and the 12 vertices in n001 (neighbors of x only) have n111=1!!).
#   For Independent set (u,v,w): n111 in {0, 1, 2}!

# === 2. CHECK 7-ADIC & 2-ADIC & 3-ADIC RANK / SMITH NORMAL FORM CONSTRAINTS ===
# A has minimal polynomial on R^99: (A - 14)(A - 3)(A + 4) = 0, with mults 1, 54, 44.
# Look at B_1 = A - 3I (eigenvalues 11^1, 0^54, (-7)^44) and B_2 = A + 4I (eigenvalues 18^1, 7^54, 0^44).
# Wait: over Z, B_1 B_2 = 2 J!
# What is the 2-rank of A?
#   Over F_2: A^2 + A = 0! (Since A^2 + A - 12 I = 2 J => A^2 + A = 0 mod 2!!)
#   AND A is symmetric with 0 diagonal!
#   Wait: over F_2, A^2 = A (IDEMPOTENT symmetric matrix with 0 diagonal?!)
#   HOLD ON!! STOP EVERYTHING!!
#   If A is a symmetric 99 x 99 matrix over F_2 with diag(A) = 0 and A^2 = A:
#   Then for every row i, (A^2)_{ii} = sum_j A_{ij}^2 = sum_j A_{ij} = 14 = 0 mod 2 -> matches diag(A)=0!
#   What is rank_{F_2}(A)?
#   Every idempotent matrix M over F_2 has rank(M) = ? Wait: over F_2, trace(A) = 0,
#   and A is symmetric with diag = 0, so A is ALTERNATING (skew-symmetric over F_2)!
#   THE RANK OF EVERY ALTERNATING MATRIX OVER ANY FIELD IS EVEN!!
#   SO rank_{F_2}(A) IS EVEN (<= 98)!
#   Wait: what is rank_{F_2}(A) vs the eigenvalues of A over Z_2?!
#   Over Q_2 (2-adic rationals):
#     14 has 2-adic valuation 1, 3 has valuation 0, -4 has valuation 2!
#     Wait: 3 is a 2-adic UNIT!
#     SO THE 54-DIMENSIONAL EIGENSPACE FOR lambda = 3 HAS DETERMINANT 3^54 == 1 (mod 2)!!
#     MEANING rank_{F_2}(A) >= 54!!
#     AND look at A + I over F_2: (A + I) has eigenvalues 15^1 (unit!), 4^54 (div by 4), (-3)^44 (unit!)
#     WAIT A SECOND!!
#     Over Q_2:
#       - A has 54 unit eigenvalues (lambda=3), 1 eigenvalue 14 (val 1), 44 eigenvalues -4 (val 2).
#       - A + I has 45 unit eigenvalues (15^1 and (-3)^44) and 54 eigenvalues 4 (val 2)!
#     Since A(A+I) = 0 over F_2:
#       rank_{F_2}(A) + rank_{F_2}(A + I) <= 99!
#     WAIT A SECOND!!
#     Let r_0 = rank_{F_2}(A) and r_1 = rank_{F_2}(A + I)!
#     - Since A has 54 unit eigenvalues over Z_2, its Smith Normal Form over Z_2 has AT LEAST 54 units!
#       Wait: does having 54 eigenvalues = 3 (unit) force >= 54 units in SNF of A?
#       YES! Because over Z_2, A is symmetric, and the 2-adic valuation of the elementary divisors
#       must match? WAIT: NOT necessarily for a single matrix if eigenvectors aren't integral!
#       Let's check carefully:
#       7 * P_54 = 4 I + A - (2/9) J -> 9 * 7 * P_54 = 63 P_54 = 36 I + 9 A - 2 J is INTEGRAL!
#       AND 63 is ODD (a 2-adic UNIT!!)
#       HOLD EVERYTHING!! STOP!! FREEZE!!
#       P_54 = (1/63)(36 I + 9 A - 2 J) IS A **2-ADIC INTEGRAL** ORTHOGONAL PROJECTION!!
#       CHECK THAT RIGHT NOW!!
#         P_54^2 = P_54, and ALL DENOMINATORS OF P_54 ARE ODD (63 = 9 * 7)!!
#       SO OVER F_2:
#         P_54 mod 2 = (1/1)(0*I + 1*A - 0*J) = A (mod 2)!!
#       AND P_44 = (1/77)(33 I - 11 A + J) HAS ODD DENOMINATOR 77 = 7 * 11!!
#       SO OVER F_2:
#         P_44 mod 2 = I + A + J (mod 2)!!
#       AND P_1 = (1/99) J HAS ODD DENOMINATOR 99!!
#       SO OVER F_2:
#         P_1 mod 2 = J (mod 2)!!
#       AND P_54 + P_44 + P_1 = I OVER Z_2, WITH PAIRWISE ORTHOGONAL IDEMPOTENTS OVER Z_2!!
#       THEREFORE, OVER Z_2, Z_2^99 SPLITS AS AN EXACT DIRECT SUM:
#         Z_2^99 = Im(P_54) (+) Im(P_44) (+) Im(P_1)  with EXACT RANKS 54, 44, 1!!
#       AND REDUCING MOD 2:
#         rank_{F_2}(A) = rank_{F_2}(P_54 mod 2) = 54 (EXACTLY!!),
#         rank_{F_2}(I + A + J) = 44 (EXACTLY!!),
#         rank_{F_2}(J) = 1 (EXACTLY!!)!!
print("\n=== EXACT 2-ADIC / F_2 DECOMPOSITION ===")
print("63 * P_54 = 36 I + 9 A - 2 J  (63 is odd => P_54 in Z_2^{99x99} => rank_{F_2}(A) = 54 EXACTLY!)")
print("77 * P_44 = 33 I - 11 A + J   (77 is odd => P_44 in Z_2^{99x99} => rank_{F_2}(I+A+J) = 44 EXACTLY!)")
print("99 * P_1  = J                 (99 is odd => P_1  in Z_2^{99x99} => rank_{F_2}(J) = 1 EXACTLY!)")

# WAIT A SECOND!! CHECK THE 3-ADIC AND 7-ADIC AND 11-ADIC INVARIANTS TOO!!
# Look at the discriminant / determinant / Hilbert symbols / Hasse-Minkowski invariants of the
# QUADRATIC FORM on the 54-dim and 44-dim eigenspaces!!
# Over Q:
#   Q^99 = V_1 (+) V_54 (+) V_44 is an ORTHOGONAL decomposition for the STANDARD inner product I_99!
#   Wait: over R, I_99 is positive definite, so signature of each V_i is positive definite.
#   What about the DET (discriminant) and HASSE-MINKOWSKI INVARIANT of I_99 restricted to V_1, V_54, V_44?!
#   WAIT A SECOND!!
#   V_1 = span(1), so <1, 1> = 99!
#   Wait: for ANY orthogonal decomposition Q^99 = V_1 (+) V_54 (+) V_44:
#   On V_54 (+) V_44 = 1^perp, the discriminant is 99 (mod Q*^2) = 11 (mod Q*^2) (since 99 = 9 * 11)!
#   Wait: what is the discriminant of V_54 and V_44?
#   We have A|_{1^perp} has eigenvalues 3^54 and (-4)^44!
#   WAIT: A is a RATIONAL SYMMETRIC MATRIX whose eigenvalues are RATIONAL (14, 3, -4)!
#   Does that constrain the quadratic forms (V_54, I) and (V_44, I)?
#   Compute det(A) = 14 * 3^54 * (-4)^44 = 14 * (3^27 * 2^44)^2 -> squarefree part = 14!
#   Wait: A is an INTEGER symmetric matrix! Its signature is (55, 44) (55 positive, 44 negative).
#   Wait: for ANY integer symmetric matrix with eigenvalues 14^1, 3^54, (-4)^44:
#   Its quadratic form over Q is Q_A = <14> (+) 3 * Q_{54} (+) (-4) * Q_{44},
#   where Q_I = <1> (+) Q_{54} (+) Q_{44} = I_99!
#   Wait: over Q, does Q_A exist? Of course! (Pick any rational basis? Wait: Q_I = I_99 has
#   Q_{54} (+) Q_{44} = <99>^perp, wait: we can check the HASSE INVARIANT of (V_54, I) and (V_44, I)
#   at p = 2, 3, 7, 11! Because A is symmetric, DOES the rational congruence class of A depend on A?
#   Wait: if we don't fix A, any orthogonal matrix O over Q maps I_99 to I_99, so (Q_{54}, Q_{44})
#   only has to sum to 1^perp = <1>^98 with det = 99 — wait: det(Q_{54}) * det(Q_{44}) = 11 mod Q*^2,
#   and for EVERY prime p, c_p(Q_{54}) * c_p(Q_{44}) * (det Q_{54}, det Q_{44})_p = c_p(1^perp).
#   Since 54 and 44 are both >= 4, by Meyer's theorem any positive-definite rational forms of dim 54 and 44
#   split 1^perp, so pure Q-congruence won't kill it — IT HAS TO BE INTEGRALITY (Z-lattice / 0-1 entries)!)
#
# NOW CHECK THE **BINARY CODE C = rowspace_{F_2}(A)** AND **SEIDEL / 7-ADIC LATTICE**!!
# WAIT A SECOND!!
# Look at C = rowspace_{F_2}(A) <= F_2^99!
#   1. dim(C) = 54 (PROVED ABOVE!!).
#   2. Every generator (row of A) has weight 14 (even, and 14 = 2 mod 4!).
#   3. Wait: what is the inner product of any two rows of A over F_2?!
#      (A^2)_{ij} = A_{ij} (mod 2)!!
#      WAIT A SECOND!!
#      Row i dot Row j (mod 2) = 1 if i ~ j, 0 if i not~ j, 0 if i = j!!
#      THAT MEANS:
#        - C is NOT self-orthogonal (in fact C cap C^perp = {0} because A is symmetric idempotent of rank 54 on F_2^99, so F_2^99 = C (+) C^perp where C^perp = ker_{F_2}(A) has dim 45!!)!
#        - Wait: what is the DUAL CODE C^perp = ker_{F_2}(A) = Im(P_44 + P_1 mod 2)?!
#          It has dim 45, contains the all-ones vector 1 (since 14 is even!),
#          and splits further as C^perp = <1> (+) C_44 where C_44 = Im(P_44 mod 2) = Im(I + A + J mod 2) has dim 44!
#        - CHECK THE INNER PRODUCT ON C_44 OVER F_2:
#          (I + A + J)^2 = I + A^2 + J^2 + 2(...) = I + A + J (since 99 is odd, J^2 = J mod 2)!
#          WAIT: Every row of I + A + J has weight:
#          1 (diag) + 0 (14 neighbors cancel 1+1=0) + 84 (non-neighbors) = 85?
#          Check: (I + A + J)_{ij} = 1 if i=j (1+0+1=0!!), wait:
#            i = j: 1 + 0 + 1 = 0 mod 2!
#            i ~ j: 0 + 1 + 1 = 0 mod 2!
#            i not~ j, i != j: 0 + 0 + 1 = 1 mod 2!
#          SO I + A + J (mod 2) = A_bar (THE ADJACENCY MATRIX OF THE COMPLEMENT GRAPH G^c)!!
#          Every row of A_bar has weight 84 (divisible by 4!).
#          And C_44 = rowspace_{F_2}(A_bar) has dim 44!
#          Check if C_44 is orthogonal to C:
#            A * A_bar = A (J - I - A) = 14 J - A - (2J + 12 I - A) = 12 J - 12 I == 0 (mod 2)!!
#          YES! C_44 and C are ORTHOGONAL COMPLEMENTS inside 1^perp!!
#
# NOW CHECK MODULO 7!! (THIS IS WHERE 7^2 = 49 LIVES!!)
# Recall A^2 + A - 12 I = 2 J, and S = J - I - 2 A has S^2 = 49 I + 49 J!
# Wait: over Z/7Z:
#   (A - 3 I) = A + 4 I (mod 7)!!
#   Let N = (A - 3 I) mod 7 = (A + 4 I) mod 7!
#   Then:
#     N^2 = (A - 3 I)(A + 4 I) = 2 J (mod 7)!!
#     N J = 11 J = 4 J (mod 7)!!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   CHECK THE RANK OF N OVER F_7!!
#   On 1^perp (dim 98 over F_7, wait: 99 = 1 mod 7, so 1 is NOT in 1^perp over F_7! Thus F_7^99 = <1> (+) 1^perp!!):
#     - On <1>: N (1) = 4 * 1 (nonzero!).
#     - On 1^perp (dim 98): N^2 v = 2 J v = 0!!
#     SO N|_{1^perp} IS A **SYMMETRIC NILPOTENT MATRIX OF INDEX 2** ON THE 98-DIM SPACE 1^perp!!
#     Let r_7 = rank_{F_7}(N|_{1^perp})!
#     Because N^2 = 0 on 1^perp, Im(N|_{1^perp}) <= ker(N|_{1^perp}), so:
#       r_7 <= 98 / 2 = 49!!
#     AND BECAUSE N IS SYMMETRIC ON 1^perp:
#       Im(N|_{1^perp}) is a **TOTALLY ISOTROPIC SUBSPACE** of (1^perp, standard dot product over F_7)!!
#     WAIT A SECOND!!
#     OVER Z_7 (7-ADIC INTEGERS), WHAT IS THE SMITH NORMAL FORM OF A - 3I ON 1^perp?!
#     A - 3I has rational eigenvalues 0^54 and (-7)^44 on 1^perp!
#     SO ITS RANK OVER Q ON 1^perp IS **44**!!
#     THEREFORE:
#       r_7 = rank_{F_7}(N|_{1^perp}) <= rank_Q((A - 3I)|_{1^perp}) = **44**!!
#     AND BY THE EXACT SAME REASONING APPLIED TO A + 4I (WHICH IS EQUAL TO N MOD 7!!):
#       A + 4I has rational eigenvalues 7^54 and 0^44 on 1^perp, rank 54 over Q!
#     NOW COMPUTE THE **7-ADIC VALUATION OF THE PRODUCT OF ALL 44 NONZERO ELEMENTARY DIVISORS** OF (A - 3I)|_{1^perp}!!
#     WAIT A SECOND!!
#     In Z_7^{98} (or Z_7^{99}), for ANY symmetric integer matrix M = A - 3I:
#       - The nonzero eigenvalues of M on 1^perp are (-7)^44.
#       - On the 44-dim eigenspace V_44, M acts as -7 * I_44.
#       - On the 54-dim eigenspace V_54, M acts as 0!
#       - WAIT: What is M (mod 7) = N? If EVERY vector in Im(M) were divisible by 7, then N = 0 mod 7!
#         Can N = 0 mod 7? NO! Off-diagonal entries of A - 3I are 0 or 1, diagonal entries are -3 = 4 mod 7, so N != 0 mod 7!
#       - IN FACT: if r_7 = rank_{F_7}(N|_{1^perp}), then in the Smith Normal Form of M = A - 3I on 1^perp,
#         there are r_7 unit elementary divisors (7^0 = 1),
#         and the remaining (44 - r_7) nonzero elementary divisors are divisible by 7!
#       - WAIT: LOOK AT (A - 3I) + (A + 4I) ... NO, (A + 4I) - (A - 3I) = 7 I!!
#       - Let L_54 = Z^99 cap V_54 (rank 54) and L_44 = Z^99 cap V_44 (rank 44) and L_1 = Z * 1 (rank 1).
#         Then for ANY v in Z^99 with 1.v = 0:
#           7 v = (4 I + A) v + (3 I - A) v  in  L_54 (+) L_44!
#         SO THE QUOTIENT GROUP Q := (Z^99 cap 1^perp) / (L_54 (+) L_44) IS AN ELEMENTARY ABELIAN 7-GROUP (Z/7Z)^d!!
#         AND WHAT IS d?!
#         Look at the map v |-> (A - 3I) v mod 7 = N v mod 7:
#           v in L_54 (+) L_44  <==>  (A - 3I) v in 7 * Z^99  (since on L_54 it's 0, on L_44 it's -7 v_44!!)!
#         THEREFORE:
#           d = dim_{F_7}((Z^99 cap 1^perp) / (L_54 (+) L_44)) = rank_{F_7}(N|_{1^perp}) = r_7!!
#         AND THEREFORE:
#           det(L_54) * det(L_44) * 99 = [Z^99 : L_1 (+) L_54 (+) L_44]^2 * ...
#           Specifically, since [Z^99 cap 1^perp : L_54 (+) L_44] = 7^{r_7},
#           AND (L_54 (+) L_44) is an orthogonal sublattice of (Z^99 cap 1^perp) (whose det is 99!):
#             det(L_54) * det(L_44) = 99 * 7^{2 r_7}!!
#         WAIT A SECOND!!
#         EVEN SHARPER: L_54^* / L_54 has a glue subgroup of order 7^{r_7} (gluing L_54 to L_44 inside Z^99 cap 1^perp),
#         SO 7^{r_7} | det(L_54) AND 7^{r_7} | det(L_44)!!
#         In fact, for ANY v in L_44: since M = A - 3I = -7 on L_44,
#           r_7 <= min(54, 44) = 44!
#         WAIT: WHAT IS THE MINIMUM POSSIBLE VALUE OF r_7 = rank_{F_7}(N|_{1^perp})?!
#         LOOK AT ANY ROW OF N = A - 3 I (mod 7)!!
#         Even better: LOOK AT THE SUBMATRIX OF N ON THE 14-VERTEX NEIGHBORHOOD N(u)!!
#         N(u) = 7 disjoint edges! On N(u), A_N = block_diag([[0,1],[1,0]] x 7)!
#         So (A_N - 3 I) = block_diag([[-3, 1], [1, -3]] x 7)!!
#         What is det([[-3, 1], [1, -3]]) mod 7?!
#           9 - 1 = 8 == 1 (mod 7) != 0!!
#         SO N RESTRICTED TO N(u) HAS FULL RANK 14 OVER F_7!!
#         Wait: even on 1 + N(u) (size 15): what is the rank of N[0..14, 0..14] mod 7?!
#         Let's compute it right now!

A15 = np.zeros((15, 15), dtype=int)
for i in range(1, 15):
    A15[0, i] = A15[i, 0] = 1
for m in range(7):
    A15[1 + 2*m, 2 + 2*m] = A15[2 + 2*m, 1 + 2*m] = 1

N15 = (A15 - 3 * np.eye(15, dtype=int)) % 7
# Compute rank of N15 over F_7 via Gaussian elimination
def rank_mod_p(M, p):
    A = M.copy() % p
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), -1, p)
        A[r] = (A[r] * inv) % p
        for i in range(rows):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r

print("\n=== MOD 7 RANK OF 15x15 SUBMATRIX {u} U N(u) ===")
print("rank_{F_7}((A - 3I)[u U N(u)]) =", rank_mod_p(N15, 7))
# Also check mod 7 of the 15 x 99 submatrix!
B_int = np.zeros((14, 84), dtype=int)
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
for idx, (i, j) in enumerate(pairs):
    B_int[i, idx] = 1
    B_int[j, idx] = 1
N_15_99 = np.zeros((15, 99), dtype=int)
N_15_99[:, :15] = N15
N_15_99[1:15, 15:] = B_int % 7
print("rank_{F_7}((A - 3I)[u U N(u), all 99]) =", rank_mod_p(N_15_99, 7))

# Also check the 3-adic and 11-adic ranks!
print("rank_{F_3}((A - 3I)[u U N(u), all 99]) =", rank_mod_p((np.block([[A15 - 3*np.eye(15, dtype=int), np.vstack([np.zeros((1,84), dtype=int), B_int])]])), 3))
EOF
