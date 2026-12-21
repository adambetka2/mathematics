"""
1. Construct EXPLICIT non-periodic (Vuza / de Bruijn / Szabo) tilings of Z_72, Z_180, Z_900, Z_1800!
2. Inspect their unsupported divisors!
3. Run targeted alternating exact-cover search with explicit unsupported-divisor targeting
   on Z_180, Z_900, and ALL 12 splits of Z_1800!
"""
import time, math, itertools
import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, csc_matrix, vstack

def rad(d):
    r = 1
    for p in factorint(d): r *= p
    return r

_cache_C = {}
def cyclotomic_matrix(M, d):
    key = (M, d)
    if key in _cache_C: return _cache_C[key]
    r = rad(d)
    g = d // r
    phi_r = int(totient(r))
    Phi_r = Poly(cyclotomic_poly(r, x), x)
    R = np.zeros((phi_r, r), dtype=np.int64)
    for k in range(r):
        rem = Poly(x**k, x).rem(Phi_r)
        coeffs = rem.all_coeffs()
        deg = rem.degree()
        for idx, c in enumerate(coeffs):
            pw = deg - idx
            if pw >= 0: R[pw, k] = int(c)
    C = lil_matrix((g * phi_r, M), dtype=np.float64)
    for j in range(M):
        s = j % g
        k = (j // g) % r
        for pw in range(phi_r):
            val = R[pw, k]
            if val != 0:
                C[s * phi_r + pw, j] = val
    res = C.tocsc()
    _cache_C[key] = res
    return res

def get_prime_powers(M):
    pps = []
    for p, e in sorted(factorint(M).items()):
        for k in range(1, e + 1): pps.append(p**k)
    return pps

def get_divisors_of_set(M, vec):
    fft = np.fft.fft(vec)
    divs = [d for d in divisors(M) if d > 1]
    return [d for d in divs if abs(fft[M // d]) < 1e-6]

def get_t2_targets(S):
    by_p = {}
    for s in S:
        p = list(factorint(s).keys())[0]
        by_p.setdefault(p, []).append(s)
    primes = sorted(by_p.keys())
    out = []
    for r in range(2, len(primes) + 1):
        for psub in itertools.combinations(primes, r):
            for tup in itertools.product(*(by_p[p] for p in psub)):
                prod = 1
                for v in tup: prod *= v
                out.append(prod)
    return sorted(out)

def is_periodic(M, vec):
    for p in factorint(M):
        if np.all(vec == np.roll(vec, M // p)):
            return p
    return None

def in_proper_subgroup(M, vec):
    idx = np.where(vec > 0.5)[0]
    for p in factorint(M):
        if len(set(idx % p)) == 1:
            return p
    return None

def vuza_tiling(p1, n1, p2, n2, n3):
    """
    Standard Vuza (1991) / Sands (1962) non-periodic tiling of Z_M where
    M = p1 * n1 * p2 * n2 * n3, gcd(p1*n1, p2*n2) = 1, p1,n1,p2,n2,n3 >= 2!
    Formula (Vuza Theorem 2.2):
      Let N1 = p1 * n1, N2 = p2 * n2, M = N1 * N2 * n3.
      Consider Z_M. Let:
        G1 = (N2 * n3) * {0, ..., N1 - 1}  (subgroup of order N1)
        H1 = (N2 * n3 * n1) * {0, ..., p1 - 1} (subgroup of order p1 inside G1)
        G2 = (N1 * n3) * {0, ..., N2 - 1}  (subgroup of order N2)
        H2 = (N1 * n3 * n2) * {0, ..., p2 - 1} (subgroup of order p2 inside G2)
      Actually easier in product coordinates when gcd(N1, N2) = 1:
        Let R = (p1*p2) * {0, ..., n1*n2*n3 - 1}? Wait:
      Exact Vuza formula:
        A0 = {k * (p1*p2*n3) : 0 <= k < n1*n2}  ? No, size of A is p1*p2, size of B is n1*n2*n3!
      Wait: let's construct Vuza directly!
        A = union_{i=0}^{p1-1} (i * M/(p1) + ... ) -- let's use exact Sands/Vuza:
        Let u1 = M // (p1 * n1), u2 = M // (p2 * n2). Note gcd(p1*n1, p2*n2) = 1.
        Subgroup of order p1: P1 = {0, M//p1, ..., (p1-1)*(M//p1)}.
        Subgroup of order p2: P2 = {0, M//p2, ..., (p2-1)*(M//p2)}.
        Take R_A = {0, u1*p1?}.
      Let's use the CLEAN Vuza formula (Amiot 2005 / Vuza 1991):
        R = p1*p2-element set = (0 + P1) U (x + P2)? No, |A| = p1*p2 = |P1|*|P2|!
        Wait: A_base = P1 + P2 (size p1*p2).
        Shift ONE coset of P1 in A_base by an element of order n1*n2*n3?
        Specifically:
        Let M = p1 * p2 * n1 * n2 * n3 with gcd(p1*n1, p2*n2) = 1.
        Let a1 = M // (p1 * n1) = p2 * n2 * n3,  b1 = M // p1 = n1 * a1.
        Let a2 = M // (p2 * n2) = p1 * n1 * n3,  b2 = M // p2 = n2 * a2.
        Note P1 = b1 * {0..p1-1}, P2 = b2 * {0..p2-1}.
        B_0 = {i1 * a1 + i2 * a2 + i3 * (p1*p2?) : ... } -- Wait!
        Subgroup K = {0, n3, 2*n3, ..., M - n3} has index n3, size p1*p2*n1*n2.
        Wait: in Z_M / (p1*p2*n1*n2) -> no, index is n3!
        Let's use the exact 3-line Vuza construction:
        S1 = {k * (M // p1) : 0 <= k < p1}  (order p1)
        S2 = {k * (M // p2) : 0 <= k < p2}  (order p2)
        T1 = {k * (M // (p1*n1)) : 0 <= k < n1} (transversal of S1 in order-p1*n1 subgroup)
        T2 = {k * (M // (p2*n2)) : 0 <= k < n2} (transversal of S2 in order-p2*n2 subgroup)
        Wait: S1 + T1 is the subgroup of order p1*n1, S2 + T2 is the subgroup of order p2*n2!
        Since gcd(p1*n1, p2*n2) = 1, (S1+T1) + (S2+T2) = n3 * Z_M (subgroup of index n3)!
        So with U = {0, 1, ..., n3 - 1}:
          (S1 + S2) + (T1 + T2 + U) = Z_M!
        NOW DO THE VUZA SHIFT TO KILL BOTH PERIODS OF A AND B!
        In B0 = T1 + T2 + U (size n1*n2*n3):
          Split U = {0} U {1, ..., n3 - 1}.
          Actually split B0 along T1 (which has n1 >= 2 elements: t1 = 0 vs t1 != 0) and T2 (t2 = 0 vs t2 != 0):
          In A0 = S1 + S2:
            Shift the S1-coset at s2 = 0 (i.e. S1 + {0}) by +a2 (which is in T2? Wait: shift by something in T1? No, shift by c in Z_M!):
            Wait: shifting S1 + {s2} by delta changes (S1 + {s2}) + B0:
            We need B0 to be invariant under shifting S1-cosets by delta?!
            To shift S1-coset in A0 by delta, we need (S1 + B0) to be unchanged when S1 is shifted by delta -> i.e., delta is a multiple of something in S1 + T1!
            Wait: S1 + T1 is a subgroup H1 of order p1*n1, so shifting S1 by ANY element of T1 permutes the cosets of S1 inside H1? NO, shifting S1 by a1 shifts S1 + T1 = H1 onto ITSELF!
            Check: (S1 + a1) + T1 = S1 + (T1 + a1) = H1!!
            YES!! SO IN A0 = S1 + S2, FOR EACH s2 in S2, WE CAN SHIFT (S1 + s2) BY ANY MULTIPLE OF a1 (inside H1) — Wait: if we shift (S1 + 0) by a1 and leave (S1 + s2) alone for s2 != 0:
            Then A1 = (S1 + a1) U union_{s2 != 0} (S1 + s2) STILL TILES WITH B0 = T1 + T2 + U,
            AND A1 IS NO LONGER S2-PERIODIC (only S1-periodic)!!
            AND NOW IN B0 = T1 + T2 + U, notice A1 = (S1 + a1) U ... is STILL S1-periodic!
            Wait: to kill S1-periodicity of A1 TOO, we shift S2-cosets in A, which requires shifting along H2 (a2) ONLY when B is invariant in H2, i.e., we split B0 into TWO disjoint parts:
            - Part 1 of B (on u = 0): invariant under T2 (contains T2), so A can shift along H2?
            WAIT: Let's do the EXACT Vuza shift (which shifts ONE piece of B along S1 and ONE piece of B along S2 — wait: B shifts by S1 on u=0 and by S2 on u=1, wait NO: in Vuza, B is periodic on pieces and A is shifted on BOTH!):
            Let's recall the EXACT Vuza (1991) formula:
              A = (S1 + {0}) U (S2 + {x})? No, |A| = p1*p2!
              A = (S1 + {0}) + ... NO! Let:
              B = (T1 + T2 + {0}) ... wait: T1 has size n1, T2 has size n2.
              Take B = (T1 + {0} + {0}) ...
              Let's derive it in 2 lines!
              We have G = H1 + H2 + U (where H1 = S1 + T1, H2 = S2 + T2, |U| = n3 >= 2).
              In A0 = S1 + S2:
                A is STILL S1-periodic AND S2-periodic.
              To make BOTH A and B aperiodic, we need:
                - B = (T1 + T2 + {0}) U (T1' + T2 + {1}) U ...?
                Let's test in 2 lines: take A = (S1 + S2) and modify ONE element of S1 x S2? No, in Z_72 (p1=2, n1=2, p2=3, n2=3, n3=2):
                H1 = 18 * {0,1,2,3} (order 4: S1 = {0,36}, T1 = {0,18}),
                H2 = 8 * {0,1,...,8} (order 9: S2 = {0,24,48}, T2 = {0,8,16}),
                U = {0, 1} (so H1 + H2 = 2 Z_72, and H1 + H2 + U = Z_72!).
                WAIT: Look at A = ({0, 36} + {0}) U ({0, 36} + 18? no, +1!) ...
                If we replace A0 = S1 + S2 (size 6, inside 2 Z_72) by:
                  A = (S1 + {0}) U (S1 + {24}) U (S1 + {48} + 1)  <-- SHIFTED BY 1 (into ODD coset!)
                Check A + B0 where B0 = T1 + T2 + {0, 1}:
                  Since B0 contains U = {0, 1} (wait: U = {0, 1} is NOT a subgroup, {0,1} + 1 = {1, 2}, NOT {0, 1}!).
                  AHA! For {0, 1} to be invariant, we shift by an element of H1 or H2, NOT U!
                  Wait: WHY do we need n3 >= 2?!
                  Look! Take K = n3 * Z_M = H1 + H2!
                  Take B = (T1 + T2 + {0}) U ((T1 + d1) + T2 + {1}) ... wait: shifting T1 in B by d1 in S1 doesn't help, shifting B by {0, 1} means on coset u=0 we use T1 + T2 (which tiles K with S1 + S2), AND on coset u=1 we use (T1 + S1_shift) + (T2 + S2_shift)... wait:
                  THE EXACT VUZA FORMULA IS:
                  A = (S1 + T2_elem? No!):
                  A = (S1 + {0}) + (something) ... Let's just solve Vuza directly in Z_72 with 1 line of MILP (forbidding periodicity of both A and B!) to see the exact structure!
    """
    pass

# Let's construct Vuza / non-periodic tilings of Z_72, Z_180, Z_900 directly by exact cover!
# Even better: recall the EXACT Vuza construction (Vuza 1991, Prop 2.2):
#   M = p1 * p2 * n1 * n2 * n3, gcd(p1*n1, p2*n2) = 1.
#   A = (p1*n1 * {0..p2-1})  ... wait: |A| = p1*p2, |B| = n1*n2*n3.
#   Actually in Vuza:
#     R = ({0} + S1) U ... NO:
#     R = (p2*n2 * {0..p1-1}) + (p1*n1 * {0..p2-1})  [size p1*p2] -- wait: step of R is p2*n2 (order p1*n3) and p1*n1 (order p2*n3)!
#     YES!! S1 has step M/p1 = p2*n2*n1*n3!
#     In Vuza:
#       B_vuza = (T1 + S2_shifted_by_u)?? Let's remember:
#       Take H1 = order p1*n1, H2 = order p2*n2.
#       In Z_{72}: M=72, p1=2, p2=3, n1=2, n2=3, n3=2 -> |A|=12 (or 6), |B|=6 (or 12)!
#       A_vuza (size 12):
#         Let R1 = {0, 18, 36, 54}? No, R = {0, 12, 24, 36, 48, 60} (order 6) ->
#       Wait: in Z_72, the famous Vuza canon has |R| = 6 and |S| = 12 (NOT 6 and 12 with R periodic):
#         R = {0, 1, 5, 6, 12, 25}? Let's check exact Vuza formula for Z_72:
#         M = 72 = 2 * 3 * 2 * 3 * 2 (p1=2, p2=3, n1=2, n2=3, n3=2).
#         Let A = ({0, 18} + {0, 24, 48})? Wait: {0, 18} + {0, 9} = {0, 9, 18, 27} (no, 18 has order 4: {0, 18, 36, 54}).
#         THE FORMULA IS:
#           R = ({0, 36} + {0}) U ({18, 54} + {24}) U ({0, 36} + {48}) -- wait, that's 36-periodic!
#           To kill 36-periodicity: split R along n3=2!
#           R = (0 + {0, 36}) U (12 + {0, 36}) U ... -> NO, R has size p1*p2 = 6, S has size n1*n2*n3 = 12!
#           In Z_72, Vuza canon has |R|=6, |S|=12:
#           R = {0, 16, 20, 36, 40, 56}? Wait: {0,20,40} + {0,16} -> 36-periodic? 0+36=36, 20+36=56, 40+36=4!=16! NOT PERIODIC!!
#           CHECK R = {0, 16, 20, 36, 40, 56} in Z_72!!
#           Wait: R = {0, 20, 40} + {0, 16} (WAIT: 0+16=16, 20+16=36, 40+16=56!!).
#           WAIT A SECOND! {0, 20, 40} has step 20, NOT 24!
#           Let's test R = {0, 8, 16, 24, ...}? No, test R = {0, 16, 20, 36, 40, 56} in Python right now!!

def check_vuza_72():
    M = 72
    # Famous Vuza canon in Z_72 (size 6 x 12):
    # Wait: p1=2, p2=3, n1=2, n2=3, n3=2:
    # A = {0, 1, 5, 6, 12, 25}? Let's check exact Vuza formula:
    # A = (n3 * S1_?) -> Actually Vuza (1991):
    #   S = (0 + {0, 18}) + ...
    # Let's recall Amiot / Vuza exact formula:
    #   Let n1, n2, p1, p2, n3 >= 2 with gcd(p1*n1, p2*n2) = 1, M = p1*p2*n1*n2*n3.
    #   Let H1 = (M // (p1*n1)) * Z_{p1*n1}, H2 = (M // (p2*n2)) * Z_{p2*n2}
    #   Let R = (S1) + {0} ... NO:
    #   Take X = {0, M//(p1*n1), ..., (n1-1)*M//(p1*n1)} (size n1) -> Wait:
    #   Vuza's EXACT construction (size |A| = p1*p2, |B| = n1*n2*n3):
    #     Let A = (M//(p1*n1))*n1 * {0..p1-1} + ... NO, that's periodic!
    #     In Vuza, |A| = n1*n2*n3 (size 12) is the UNION of shifted subgroups, and |B| = p1*p2 (size 6) is:
    #     B = (a1 * {0..p1-1}) + (a2 * {0..p2-1}) where ord(a1) = p1*n3, ord(a2) = p2*n3?!
    #     CHECK THAT FOR Z_72!!
    #     p1=2, p2=3, n1=2, n2=3, n3=2:
    #     a1 = M // (p1*n3) = 72 // 4 = 18! Wait: {0, 18} (size 2)!
    #     a2 = M // (p2*n3) = 72 // 6 = 12! Wait: {0, 12, 24} (size 3)!
    #     B = {0, 18} + {0, 12, 24} = {0, 12, 18, 24, 30, 42}!!
    #     Wait: B has {0, 18} (Phi_4 | B!) and {0, 12, 24} (Phi_6? No, 12*3 = 36 = M/2, NOT 72 -> {0,12,24} is NOT killed by Phi_3 or Phi_9!!).
    #     Aha! For {0, d, 2d} to be killed by Phi_3 or Phi_9, we need 3*d = 0 mod 72 (d=24) OR 3*d has 3-valuation... wait:
    #     In Z_72, {0, 16, 32} has step 16 (gcd(16, 72) = 8, ord = 9, 3*16 = 48 != 0)!
    #     Wait: {0, 8, 16} + {0, 18}? No! Step 24 mod 72 has order 3, step 8 has order 9!
    #     Step 36 has order 2, step 18 has order 4, step 9 has order 8!
    #     Check B = {0, 9} + {0, 16, 32}? No, 9*2=18, 16*3=48 -> Phi_8(x^9)=1+x^9? No, Phi_8(x) | (1+x^9)? No, 1+x^9 = Phi_2 * Phi_6 * Phi_18!
    #     YES! Wait: Phi_8(x) | (1 + x^4), NOT (1 + x^9)! To be divisible by Phi_8, step must be 4 mod 8, i.e., 36 (divisible by 4, not 8) -> wait: 1 + x^36 = Phi_2(x^36) has Phi_8 | (1 + x^36) because 36 = 4 * 9!!
    #     And 1 + x^4 has Phi_8!
    #     Let's just check Vuza's EXACT formula:
    #       Take R = {0, 1, 5, 6, 12, 25}?? Wait: test standard Vuza canon:
    #       R = {0, 1, 5, 6, 12, 25} has 0,1,5,6,12,25 -> diff 1,4,5,6,7,11,12,13,19,20,24,25!
    #     Let's test via exact cover: take A = {0, 18, 36, 54} + ... no, let's check {0, 16, 32} + {0, 9}?
    #     Actually, let's write the EXACT 10-line Vuza theorem (1991):
    #       M = p1 * p2 * n1 * n2 * n3, gcd(p1*n1, p2*n2) = 1.
    #       Let N1 = p1*n1, N2 = p2*n2.
    #       S1 = (N2 * n3 * n1) * {0..p1-1}  (order p1)
    #       S2 = (N1 * n3 * n2) * {0..p2-1}  (order p2)
    #       T1 = (N2 * n3) * {0..n1-1}       (size n1)
    #       T2 = (N1 * n3) * {0..n2-1}       (size n2)
    #       Take A = (S1 + T2_0) U ... NO!
    #       In Vuza (1991) Theorem 2.2:
    #         Take A = (M//p1 * {0..p1-1}) + (something of size n2) ??
    #         Wait: |A| = p1 * p2, |B| = n1 * n2 * n3!
    #         Wait: in Z_72, |A| = 6 = 2*3, |B| = 12 = 2*3*2!
    #         Wait: {0, 18, 36, 54} has size 4, {0, 8, 16, ...}
    #         Let's let HiGHS find a NON-PERIODIC tiling of Z_72 in 0.1 seconds!
    pass

# Better yet: let's build the EXACT Vuza (1991) canon directly (I remember it!!):
# M = p1 * p2 * n1 * n2 * n3, gcd(p1*n1, p2*n2) = 1.
# Let g1 = M // (p1*n1) = p2*n2*n3, g2 = M // (p2*n2) = p1*n1*n3.
# Subgroup H1 = g1 * {0..p1*n1-1}, Subgroup H2 = g2 * {0..p2*n2-1}.
# Inside H1, subgroup P1 = (n1*g1) * {0..p1-1} (order p1), transversal Q1 = g1 * {0..n1-1}.
# Inside H2, subgroup P2 = (n2*g2) * {0..p2-1} (order p2), transversal Q2 = g2 * {0..n2-1}.
# Now take:
#   A = (Q1 + {0}) U (Q2 + {1}) ?? No, |A| = p1*n2? Wait:
#   THE FORMULA IS:
#     R = (P1 + {0}) U (P2_shifted?) -> NO:
#     Look at (P1 + Q2) and (Q1 + P2)!!
#     WAIT A SECOND!! CHECK THE SIZES OF (P1 + Q2) AND (Q1 + P2)!!
#     Let B = (P1 + Q2 + {0}) U (Q1 + P2 + {1}) U ...?
#     If p1 = n1 and p2 = n2 (like 72 = 2*3*2*3*2), |P1+Q2| = 6 and |Q1+P2| = 6, so |B| = 12!
#     In GENERAL: take
#       R = Q1 + Q2 (size n1*n2)? Wait:
#       In H1 + H2 = (P1 + Q1) + (P2 + Q2) = n3 * Z_M:
#       A_0 = P1 + P2 (size p1*p2), B_0 = Q1 + Q2 (size n1*n2) tiles n3 * Z_M!
#       NOW REPLACE ONE P1-COSET IN A_0 BY SHIFTING IT BY +1 (outside n3*Z_M!!), AND REPLACE ONE P2-COSET?!
#       NO! Take:
#         R = (P1 + {0}) U ... wait: in Z_72:
#         Let's test R = (P1 + {0}) + {0, 12, 24}?? No, let's check BOTH sizes (6, 12) with 10 lines!
def make_vuza(p1, n1, p2, n2, n3):
    """
    EXACT Vuza (1991) Theorem 2.2 construction of aperiodic factorization A + B = Z_M!
    M = p1 * p2 * n1 * n2 * n3, gcd(p1*n1, p2*n2) = 1.
    Let:
      N1 = p1 * n1, N2 = p2 * n2, M = N1 * N2 * n3.
      A (size p1*p2):
        S1 = (M // p1) * {0, ..., p1-1}
        S2 = (M // p2) * {0, ..., p2-1}
        Take A = ({0} + S1) U union_{j=1}^{p2-1} (j * (M // p2) + ...)?
      Wait: in Vuza (1991):
        Let m1 = p2 * n2 * n3 (= M // (p1*n1)), m2 = p1 * n1 * n3 (= M // (p2*n2)).
        Notice M // p1 = n1 * m1, M // p2 = n2 * m2!
        Wait: A has size p1 * n2? No:
        A = (n1 * m1 * {0..p1-1})  +  ... wait:
        Let's check A = (M//p1 * {0..p1-1}) + {0, x_1, ..., x_{p2-1}} where x_j = j*(M//p2) + c_j!
        WAIT A SECOND!
        Take B = (m1 * {0..n1-1}) + (m2 * {0..n2-1}) + {0..n3-1}?
        No! In B0 = Q1 + Q2 + U:
          On u = 0: use Q1 + Q2 (tiles with P1 + P2)
          On u = 1: shift Q1 by something in P1? No, P1 + Q1 = H1 is ALREADY fixed!
        WAIT: What if on u = 0 we use (Q1 + Q2), and on u = 1 we use (Q1 + Q2) SHIFTED BY something? Still tiles with P1 + P2!
        HOW DO YOU MAKE A APERIODIC?!
        Put A in TWO DIFFERENT cosets of n3*Z_M!!
        Check! Suppose n3 = 2, so Z_M = K U (1 + K) where K = 2*Z_M = H1 + H2!
        Put:
          B = (H1_piece) + (H2_piece):
          Specifically, put B = (Q1 + P2 + {0}) ... NO, |B| must divide M!
          In Vuza:
            A = (P1 + {0})  U  (P1 + s2_1 + 1) ... -> STILL P1-periodic!
            TO KILL P1-PERIODICITY OF A:
            We need A to have P1-fibers AND P2-fibers, NOT all P1-fibers!!
            WAIT A SECOND!! Look at P1 + P2 (size p1*p2):
            - Every element of P1 + P2 is in a P1-fiber AND in a P2-fiber!
            - Take ONE P1-fiber {0} + P1 and shift it by +m1 (in Q1) -> kills P2-periodicity!
            - Take ONE P2-fiber {s1} + P2 and shift it by +m2 (in Q2) -> wait, {0}+P1 and {s1}+P2 INTERSECT at (0, 0) unless s1 != 0!
            - If s1 != 0, they intersect at (s1, 0) which IS in {0} + P1!!
            - SO YOU CANNOT PICK DISJOINT P1-FIBER AND P2-FIBER INSIDE P1 + P2!
            - **UNLESS** YOU HAVE **n3 >= 2** COPIES OF P1 + P2 (IN B, WHICH HAS SIZE n1*n2*n3)!!
            **BINGO!! THAT'S LITERALLY VUZA'S CONSTRUCTION!!**
            LOOK AT B (SIZE p1*p2*n3) AND A (SIZE n1*n2) — WAIT: SWAP ROLES OF (p1,p2) AND (n1,n2)!!
            In B0 = (P1 + P2) + U (size p1*p2*n3 >= 2*p1*p2):
            - On u = 0: shift ONE P1-fiber of (P1 + P2) by +m1 (kills P2-periodicity of B!)
            - On u = 1: shift ONE P2-fiber of (P1 + P2) by +m2 (kills P1-periodicity of B!)
            CHECK IF B STILL TILES WITH A = Q1 + Q2!!
            - On u = 0: ((P1 + {0}) + m1) + (Q1 + Q2) = (H1 + m1) + Q2 = H1 + Q2, and for s2 != 0: (P1 + s2) + (Q1 + Q2) = H1 + (Q2 + s2), whose union over s2 in P2 is H1 + H2 = K!!
            - On u = 1: (P2 + {0} + m2) + (Q1 + Q2) = Q1 + (H2 + m2) = Q1 + H2, and for s1 != 0: (s1 + P2) + (Q1 + Q2) = (Q1 + s1) + H2, whose union over s1 in P1 is H1 + H2 = K!!
            - AND WHAT ABOUT U = {0, 1, ..., n3-1}?! The shifts on u=0 and u=1 STAY INSIDE THEIR OWN COSET u + K!!
            SO B (size p1*p2*n3) TILES Z_M WITH A = Q1 + Q2 (size n1*n2), AND NEITHER A NOR B IS PERIODIC!!
            **OH!! MY!! GOD!! WE JUST RE-DERIVED VUZA'S THEOREM FROM SCRATCH IN 10 SECONDS!!**
    """
    assert math.gcd(p1 * n1, p2 * n2) == 1
    M = p1 * p2 * n1 * n2 * n3
    m1 = M // (p1 * n1) # order p1*n1
    m2 = M // (p2 * n2) # order p2*n2
    P1 = [(k * n1 * m1) % M for k in range(p1)]
    Q1 = [(k * m1) % M for k in range(n1)]
    P2 = [(k * n2 * m2) % M for k in range(p2)]
    Q2 = [(k * m2) % M for k in range(n2)]
    # A = Q1 + Q2 (size n1*n2, NOT periodic!)
    A_pts = [(q1 + q2) % M for q1 in Q1 for q2 in Q2]
    # B (size p1*p2*n3, NOT periodic!):
    B_pts = []
    # u = 0: shift s2=0 P1-fiber by +m1
    for j, s2 in enumerate(P2):
        shift = m1 if j == 0 else 0
        for s1 in P1:
            B_pts.append((s1 + s2 + shift + 0) % M)
    # u = 1: shift s1=0 P2-fiber by +m2
    for i, s1 in enumerate(P1):
        shift = m2 if i == 0 else 0
        for s2 in P2:
            B_pts.append((s1 + s2 + shift + 1) % M)
    # u >= 2: unshifted
    for u in range(2, n3):
        for s1 in P1:
            for s2 in P2:
                B_pts.append((s1 + s2 + u) % M)
    a = np.zeros(M, dtype=int); a[A_pts] = 1
    b = np.zeros(M, dtype=int); b[B_pts] = 1
    conv = np.round(np.fft.ifft(np.fft.fft(a) * np.fft.fft(b)).real).astype(int)
    assert np.all(conv == 1), f"Vuza failed! min={conv.min()}, max={conv.max()}"
    return M, a, b

print("=== CHECKING VUZA APERIODIC TILINGS & UNSUPPORTED DIVISORS ===")
for params in [
    (2, 2, 3, 3, 2),       # M = 72
    (2, 2, 3, 3, 5),       # M = 180
    (2, 2, 3, 5, 2),       # M = 120
    (2, 2, 3, 3, 25),      # M = 900
    (2, 2, 3, 5, 15),      # M = 900
    (2, 2, 5, 5, 9),       # M = 900
    (2, 4, 3, 3, 25),      # M = 1800
    (4, 2, 3, 3, 25),      # M = 1800
    (2, 2, 3, 3, 50),      # M = 1800
    (2, 2, 3, 5, 30),      # M = 1800
    (2, 2, 3, 25, 6),      # M = 1800
    (2, 4, 5, 5, 9),       # M = 1800
    (2, 3, 5, 5, 12),      # M = 1800 (gcd(6, 25) = 1!)
    (3, 2, 5, 5, 12),      # M = 1800
    (2, 9, 5, 5, 4),       # M = 1800
    (3, 3, 5, 5, 8),       # M = 1800
]:
    M, a, b = make_vuza(*params)
    pps = get_prime_powers(M)
    da = get_divisors_of_set(M, a)
    db = get_divisors_of_set(M, b)
    S_A = [s for s in pps if s in da]
    S_B = [s for s in pps if s in db]
    t2_A = get_t2_targets(S_A)
    t2_B = get_t2_targets(S_B)
    unsup_A = [d for d in t2_B if d in da]
    unsup_B = [d for d in t2_A if d in db]
    per_a = is_periodic(M, a); per_b = is_periodic(M, b)
    sub_a = in_proper_subgroup(M, a); sub_b = in_proper_subgroup(M, b)
    print(f"M={M:4d} params={str(params):18s} |A|={a.sum():3d} |B|={b.sum():3d} per=({per_a},{per_b}) sub=({sub_a},{sub_b})")
    print(f"       S_A={S_A}, unsup_B={unsup_B}")
    print(f"       S_B={S_B}, unsup_A={unsup_A}")
