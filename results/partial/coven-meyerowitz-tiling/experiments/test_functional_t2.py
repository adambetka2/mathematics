"""
Explore EXACT nonnegative (real / integer) functional tilings f * g = const on Z_M
violating (T2), and understand how Kiss-Londner-Matolcsi-Somlai / Kiss-Marshall-Matolcsi-Somlai
construct them, and whether ANY integer or 0-1 lift can survive!
"""
import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, vstack, csc_matrix

def rad(d):
    r = 1
    for p in factorint(d):
        r *= p
    return r

def cyclotomic_matrix(M, d):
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

# Test 1: Check ALL 2-prime and 3-prime functional tilings f >= 0, g >= 0
# Wait: for M = 36 = 2^2 * 3^2, can a nonnegative functional tiling (f >= 0, g >= 0) violate T2?!
# Remember: in Z_6, we ALREADY found f = 1 + 2x + 2x^2 + x^3 (Phi_2, Phi_3 | f, Phi_6 \nmid f)
# and g = 2 + x^2 + x^3 + x^4 (Phi_6 | g) with f * g = 5 * (1 + ... + x^5)!
# Notice in that Z_6 example, f(1)=6, g(1)=5, and g does NOT satisfy T1 (since S_g = empty, prod Phi_s(1) = 1 != 5).
# WAIT A SECOND!!
# What if BOTH f and g satisfy T1 (or f is a 0-1 set tiling, or f, g are normalized nonnegative)?
# Look at Z_30 = 2 * 3 * 5:
# Lift f = 1 + 2x + 2x^2 + x^3 (sum 6) and g = 2 + x^2 + x^3 + x^4 (sum 5)?
# In Z_30, Phi_5 | g would make g(1) = 5 = Phi_5(1), satisfying T1 for BOTH f (S_f={2,3}, sum 6) and g (S_g={5}, sum 5)!!
# WAIT A SECOND! CHECK IF THERE EXISTS A NONNEGATIVE FUNCTIONAL TILING (f, g) IN Z_30
# WITH S_f = {2, 3} (sum 6), S_g = {5} (sum 5), Phi_6 \nmid f, Phi_6 | g!!
M = 30
# We want:
# f >= 0, sum(f) = 6, Phi_2, Phi_3 | f, Phi_6 \nmid f
# g >= 0, sum(g) = 5, Phi_5, Phi_6 | g
# And for all other d | 30 (d in {10, 15, 30}): Phi_d | f OR Phi_d | g!
# Wait: if Phi_5, Phi_10, Phi_15, Phi_30 | g (i.e. g is a multiple of 1 + x^6 + x^12 + x^18 + x^24 ? No, that kills 5,10,15,30!)
# WAIT A SECOND! Look at g(x) = (2 + x^2 + x^3 + x^4) * ???
# No! If g(x) = (2 + x^2 + x^3 + x^4) on Z_6, and we want Phi_5, Phi_10, Phi_15, Phi_30 | g,
# that literally means g(x) is 6-PERIODIC: g(x) = g0(x) * (1 + x^6 + x^12 + x^18 + x^24)!!
# CHECK THAT!!
# Let g0(x) = 2 + x^2 + x^3 + x^4 (degree < 6).
# Wait: then g(1) = 5 * 5 = 25 (so scale g by 1/5!).
# Let g(x) = (1/5) * (2 + x^2 + x^3 + x^4) * (1 + x^6 + x^12 + x^18 + x^24)!!
# AND let f(x) = 1 + 2x + 2x^2 + x^3 (NOT scaled, sum = 6)!!
# Check f(x) * g(x) mod (x^30 - 1)!!
# Since g is 6-periodic, f(x) * g(x) mod (x^30 - 1) = (f mod 6 * g0 mod 6) * (1/5) * (1 + x^6 + ... + x^24)
# = (5 * (1 + x + ... + x^5)) * (1/5) * (1 + x^6 + ... + x^24) = 1 + x + ... + x^29!!
# HOLY COW!! Check the values of f and g:
# - f is NONNEGATIVE INTEGER (max coeff 2), sum(f) = 6, S_f = {2, 3}, Phi_6 \nmid f (VIOLATES T2!!)
# - g is NONNEGATIVE RATIONAL (values in {0, 1/5, 2/5}), sum(g) = 5, S_g = {5}!!
# - f * g = 1_{Z_30}!!
# WAIT A SECOND! Why isn't f a 0-1 set in Z_30?! Because f has coeff 2!
# CAN WE LIFT f (max coeff 2) TO A 0-1 SET IN Z_30 (so f mod 6 = 1 + 2x + 2x^2 + x^3)?!
# CHECK!! Take A = {0, 1, 7, 2, 8, 3} in Z_30!!
# Wait: A mod 6 = {0, 1, 1, 2, 2, 3} -> A(x) mod (x^6 - 1) = 1 + 2x + 2x^2 + x^3!!
# NOW CHECK A(x) * g(x) mod (x^30 - 1)!!
A = [0, 1, 7, 2, 8, 3]
a = np.zeros(30)
for v in A: a[v] = 1.0
g0 = np.array([2, 0, 1, 1, 1, 0], dtype=float) / 5.0
g = np.tile(g0, 5) # 6-periodic!
conv = np.round(np.fft.ifft(np.fft.fft(a) * np.fft.fft(g)).real, 8)
print("Z_30 0-1 SET A * rational g:")
print("  A =", A)
print("  conv min/max:", conv.min(), conv.max())
print("  Divisors of A:", [d for d in divisors(30) if d > 1 and np.max(np.abs(cyclotomic_matrix(30, d) @ a)) < 1e-6])
print("  Divisors of g:", [d for d in divisors(30) if d > 1 and np.max(np.abs(cyclotomic_matrix(30, d) @ g)) < 1e-6])
