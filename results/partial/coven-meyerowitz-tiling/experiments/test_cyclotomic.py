import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, csc_matrix

def get_prime_powers(M):
    fac = factorint(M)
    pps = []
    for p, e in sorted(fac.items()):
        for k in range(1, e + 1):
            pps.append(p ** k)
    return pps

def rad(d):
    fac = factorint(d)
    r = 1
    for p in fac:
        r *= p
    return r

def cyclotomic_constraints_matrix(M, d):
    """
    Returns an exact integer matrix C of shape (phi(d), M) such that
    for a vector a of length M, C @ a == 0 iff Phi_d(x) | A(x).
    Uses Phi_d(x) = Phi_{rad(d)}(x^g) where g = d // rad(d),
    which makes C ultra-sparse and exact!
    """
    r = rad(d)
    g = d // r
    phi_r = int(totient(r))
    # Compute rem(y^k, Phi_r(y)) for k = 0 .. r-1
    Phi_r = Poly(cyclotomic_poly(r, x), x)
    # Build (phi_r, r) reduction matrix
    R = np.zeros((phi_r, r), dtype=np.int64)
    for k in range(r):
        rem = Poly(x**k, x).rem(Phi_r)
        coeffs = rem.all_coeffs() # highest degree first
        deg = rem.degree()
        for idx, c in enumerate(coeffs):
            pw = deg - idx
            if pw >= 0:
                R[pw, k] = int(c)
    # Now for each residue s in 0..g-1, and each row pw in 0..phi_r-1,
    # row index is s * phi_r + pw.
    # Column j in 0..M-1 contributes to s = j % g, k = (j // g) % r.
    rows = g * phi_r
    C = lil_matrix((rows, M), dtype=np.float64)
    for j in range(M):
        s = j % g
        k = (j // g) % r
        for pw in range(phi_r):
            val = R[pw, k]
            if val != 0:
                C[s * phi_r + pw, j] = val
    return C.tocsc()

def check_divisors(M, vec):
    divs = [d for d in divisors(M) if d > 1]
    res = []
    for d in divs:
        C = cyclotomic_constraints_matrix(M, d)
        err = np.max(np.abs(C @ vec))
        if err < 1e-6:
            res.append(d)
    return res

# Quick test on de Bruijn's non-periodic tiling of Z_72!
# Wait: let's test M=1800 prime power partitions and check single-set feasibility for B with unsupported divisor d*!
M = 1800
divs = [d for d in divisors(M) if d > 1]
pps = get_prime_powers(M)
print(f"M = {M}, #divisors (>1) = {len(divs)}, prime powers = {pps}")

# Enumerate all splits (S_A, S_B) where every prime {2,3,5} appears in both S_A and S_B
# Up to symmetry swap A <-> B, let |S_A cap {2,4,8}| = 1, |S_B cap {2,4,8}| = 2 (so |A|=30, |B|=60)
# Wait: we must test BOTH:
#   - A violates T2 (|A|=30, |B|=60) -> B has unsupported divisor d* from S_A
#   - B violates T2 (|B|=60, |A|=30) -> A has unsupported divisor d* from S_B
# Actually those are just ALL 12 splits for {2,4,8} in {1,2} without symmetry, OR 12 splits testing BOTH A-violation and B-violation!
splits = []
for p2 in [[2], [4], [8]]:
    q2 = [v for v in [2, 4, 8] if v not in p2]
    for p3 in [[3], [9]]:
        q3 = [v for v in [3, 9] if v not in p3]
        for p5 in [[5], [25]]:
            q5 = [v for v in [5, 25] if v not in p5]
            S_small = sorted(p2 + p3 + p5) # size 3 -> |set| = 30
            S_big = sorted(q2 + q3 + q5)   # size 4 -> |set| = 60
            splits.append((S_small, S_big))

print(f"Total distinct partitions (up to swapping A<->B): {len(splits)}")
for idx, (S1, S2) in enumerate(splits):
    print(f"  [{idx:2d}] S1 (|A|=30): {S1}  |  S2 (|B|=60): {S2}")
