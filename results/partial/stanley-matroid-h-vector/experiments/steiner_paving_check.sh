# Step 2323: Test Stanley pure O-sequence bound on Steiner-system paving matroids
python3 - <<'EOF'
import numpy as np
from itertools import combinations, product
from math import comb

# === PROOFATLAS #480: STANLEY'S MATROID PURE O-SEQUENCE CONJECTURE ===
# Quick exact test on:
#   1. Sparse paving matroids of rank r on n elements (ground set size n, circuit-hyperplanes = stable set in Johnson graph J(n, r))
#      Wait: for ANY paving matroid of rank r on n elements with lambda circuit-hyperplanes:
#        f_i = C(n, i) for i < r, and f_r = C(n, r) - lambda!
#      Compute its exact h-vector!
#        h_k = C(n - r + k - 1, k) for k < r, and h_r = C(n - 1, r) - lambda!!
#      WAIT A SECOND!! STOP EVERYTHING!!
#      LOOK AT THAT FORMULA FOR PAVING MATROIDS:
#        h_k = C(m + k - 1, k)  for 0 <= k < r  (where m = n - r = h_1 = corank!)
#        h_r = C(m + r - 1, r) - lambda!
#      Notice h_0, h_1, ..., h_{r-1} is the **FULL** multiset of ALL monomials of degree < r in m variables!
#      Can (1, m, C(m+1,2), ..., C(m+r-2, r-1), h_r) FAIL to be a pure O-sequence when lambda is LARGE (so h_r is SMALL)?!
#      CHECK RIGHT NOW!!
#      For a pure O-sequence with h_r maximal monomials of degree r in m variables:
#      EVERY monomial of degree r-1 must divide at least one of the h_r maximal monomials of degree r!
#      Each degree-r monomial has AT MOST m distinct degree-(r-1) divisors (wait: at most min(m, r)!!)!
#      THEREFORE, FOR ANY PURE O-SEQUENCE OF SOCLE DEGREE r:
#        h_{r-1} <= min(m, r) * h_r  (ACTUALLY: each degree-r monomial has <= min(m, r) divisors of degree r-1,
#        so h_r >= ceil(h_{r-1} / min(m, r))!!)
#      WAIT A SECOND!! CHECK WHETHER ANY SPARSE PAVING MATROID CAN VIOLATE h_{r-1} <= min(m, r) * h_r!!
#      In a sparse paving matroid, lambda = size of an independent set in Johnson graph J(n, r)
#      (i.e. a constant-weight binary code A(n, 4, r) of weight r and min Hamming distance >= 4!).
#      By Graham-Sloane bound, A(n, 4, r) >= C(n, r) / n!!
#      AND what is the UPPER bound on A(n, 4, r)?!
#      By Johnson bound: A(n, 4, r) <= C(n, r) / max(r, n - r) = C(n, r) / max(r, m)!
#      WAIT A SECOND!! CHECK h_r = C(n - 1, r) - lambda!!
#      Plug in n = r + m, so C(n-1, r) = (m / n) * C(n, r)!!
#      WAIT A MINUTE!!
#        If lambda = A(n, 4, r) is close to C(n, r) / n (Graham-Sloane!),
#        what is C(n-1, r) - lambda?!
#        If m = 2: C(n-1, r) = (2/n) C(n, r), while A(n, 4, r) <= C(n, r) / r ~ (1/n) C(n, r) -> h_r >= (1/n) C(n, r).
#        Check h_{r-1} = C(m+r-2, r-1) = C(n-2, r-1) vs min(m, r) * h_r!
#      LET'S COMPUTE THIS EXACT RATIO FOR ALL (n, r) UP TO n = 30!!

print("=== CHECKING SPARSE PAVING MATROIDS: CAN h_{r-1} > min(m, r) * h_r?! ===")
# Using exact Johnson upper bound on A(n, 4, r) (for sparse paving matroids, max # circuit-hyperplanes <= A(n,4,r) <= floor(C(n,r)/max(r, n-r))):
# Wait: EVEN BETTER — what about GENERAL (non-sparse!) PAVING MATROIDS?!
# In a general paving matroid, circuit-hyperplanes can have size >= r (called d-partitions / Steiner systems S(r-1, k, n)!!)!
# For a general paving matroid with hyperplanes H_1, ..., H_t (every (r-1)-subset lies in a UNIQUE hyperplane H_j, and |H_j| >= r-1):
#   The number of dependent r-sets is sum_j C(|H_j|, r),
#   so f_r = C(n, r) - sum_j C(|H_j|, r)  (wait: every r-subset of H_j is dependent, and distinct hyperplanes intersect in <= r-2 elements, so their r-subsets are DISJOINT!!)!
#   AND f_i = C(n, i) for ALL i < r!!
#   HOLD EVERYTHING!! STOP!! FREEZE!!
#   PLUG IN A **STEINER SYSTEM S(r-1, k, n)** (e.g., S(2, 3, 7) = Fano, S(3, 4, 8) = AG(3,2), S(5, 6, 12) = Witt M_12, S(4, 5, 11) = Witt M_11, S(5, 8, 24) = Witt M_24, S(3, 6, 22), PG(2, q), AG(3, q))!!
#   Compute h_r = C(n-1, r) - sum_j C(|H_j|, r) for ALL classical Steiner systems S(t, k, n) (here r = t + 1)!!

steiner_systems = [
    # (name, t=r-1, k=|H_j|, n)
    ("Fano S(2,3,7)", 2, 3, 7),
    ("PG(2,3) S(2,4,13)", 2, 4, 13),
    ("PG(2,4) S(2,5,21)", 2, 5, 21),
    ("AG(2,3) S(2,3,9)", 2, 3, 9),
    ("AG(3,2) S(3,4,8)", 3, 4, 8),
    ("S(3,4,10) inversive", 3, 4, 10),
    ("S(3,4,14)", 3, 4, 14),
    ("S(3,5,17) inversive", 3, 5, 17),
    ("S(3,6,22) Witt", 3, 6, 22),
    ("S(4,5,11) Witt M11", 4, 5, 11),
    ("S(4,7,23) Witt M23", 4, 7, 23),
    ("S(5,6,12) Witt M12", 5, 6, 12),
    ("S(5,8,24) Witt M24", 5, 8, 24),
    ("PG(3,2) planes S(3,7,15)? no, PG(2,q)", 2, 6, 31),
    ("S(3,5,26) inversive", 3, 5, 26),
    ("S(3,6,26)? wait S(3,q+1,q^2+1) q=7", 3, 8, 50),
    ("S(3,q+1,q^2+1) q=5", 3, 6, 26),
    ("S(3,q+1,q^2+1) q=4", 3, 5, 17),
    ("S(2,q,q^2) AG(2,q) q=5", 2, 5, 25),
    ("S(2,q+1,q^2+q+1) PG(2,5)", 2, 6, 31),
]

for name, t, k, n in steiner_systems:
    r = t + 1
    m = n - r  # h_1
    # Number of blocks = C(n, t) / C(k, t)
    if comb(n, t) % comb(k, t) != 0:
        continue
    b = comb(n, t) // comb(k, t)
    dep_r = b * comb(k, r)
    f_r = comb(n, r) - dep_r
    h_prev = comb(n - 2, r - 1)  # h_{r-1}
    h_r = comb(n - 1, r) - dep_r
    # Also check exact upper bound: every degree-r monomial in m variables has at most min(m, r) divisors of degree r-1!
    max_h_prev_from_hr = min(m, r) * h_r
    ratio = h_prev / max_h_prev_from_hr if max_h_prev_from_hr > 0 else float('inf')
    # Also check: h_k = C(m+k-1, k) for k < r.
    # For a pure O-sequence, Macaulay / pure-O bound: h_r * C(r, j) >= ... wait, more accurately:
    # A degree-r monomial has at most C(r, j)?? NO, at most (r+1)... wait, each degree-r monomial has at most
    # min(m, r) divisors of degree r-1, AND at most C(min(m, r) + ... )!
    # Actually: for ANY degree-r monomial x_1^{a_1}...x_m^{a_m} (sum a_i = r),
    # the number of degree-(r-1) divisors is |supp(a)| <= min(m, r)!
    # AND the number of degree-k divisors is <= prod_i (a_i + 1) ...
    print(f"  {name:30s}: r={r}, m={m:2d}, h_{{r-1}}={h_prev:8d}, h_r={h_r:8d}, ratio h_{{r-1}}/(min(m,r)*h_r) = {ratio:.4f}")
EOF
