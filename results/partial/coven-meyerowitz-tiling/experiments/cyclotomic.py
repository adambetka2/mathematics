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
            if pw >= 0:
                R[pw, k] = int(c)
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

M = 1800
divs = [d for d in divisors(M) if d > 1]
pps = get_prime_powers(M)
print(f"M = {M}, #divisors (>1) = {len(divs)}, prime powers = {pps}")

splits = []
for p2 in [[2], [4], [8]]:
    q2 = [v for v in [2, 4, 8] if v not in p2]
    for p3 in [[3], [9]]:
        q3 = [v for v in [3, 9] if v not in p3]
        for p5 in [[5], [25]]:
            q5 = [v for v in [5, 25] if v not in p5]
            S_small = sorted(p2 + p3 + p5)
            S_big = sorted(q2 + q3 + q5)
            splits.append((S_small, S_big))

print(f"Total distinct partitions (up to swapping A<->B): {len(splits)}")
for idx, (S1, S2) in enumerate(splits):
    print(f"  [{idx:2d}] S1 (|A|=30): {S1}  |  S2 (|B|=60): {S2}")
