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

M = 30
A = [0, 1, 7, 2, 8, 3]
a = np.zeros(30)
for v in A: a[v] = 1.0
g0 = np.array([2, 0, 1, 1, 1, 0], dtype=float) / 5.0
g = np.tile(g0, 5)
conv = np.round(np.fft.ifft(np.fft.fft(a) * np.fft.fft(g)).real, 8)
print("Z_30 0-1 SET A * rational g:")
print("  A =", A)
print("  conv min/max:", conv.min(), conv.max())
print("  Divisors of A:", [d for d in divisors(30) if d > 1 and np.max(np.abs(cyclotomic_matrix(30, d) @ a)) < 1e-6])
print("  Divisors of g:", [d for d in divisors(30) if d > 1 and np.max(np.abs(cyclotomic_matrix(30, d) @ g)) < 1e-6])
