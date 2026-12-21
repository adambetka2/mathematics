"""
Construct EXPLICIT Szabo-shifted (per=None, sub=None) tilings of Z_1800 = Z_8 x Z_9 x Z_25
for Split 11 (S_A=[8,9,25], |A|=30; S_B=[2,3,4,5], |B|=60) and Split 0 (S_A=[4,8,9,25], |A|=60; S_B=[2,3,5], |B|=30),
and test if ANY complement has unsupported divisors AND/OR violates (T2)!
"""
import time
import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, vstack

def crt_map(coords, moduli):
    M = 1
    for m in moduli: M *= m
    val = 0
    for c, m in zip(coords, moduli):
        Mi = M // m
        inv = pow(Mi, -1, m)
        val = (val + c * Mi * inv) % M
    return val

def rad(d):
    r = 1
    for p in factorint(d): r *= p
    return r

def cyclotomic_matrix(M, d):
    r = rad(d); g = d // r
    phi_r = int(totient(r))
    Phi_r = Poly(cyclotomic_poly(r, x), x)
    R = np.zeros((phi_r, r), dtype=np.int64)
    for k in range(r):
        rem = Poly(x**k, x).rem(Phi_r)
        coeffs = rem.all_coeffs(); deg = rem.degree()
        for idx, c in enumerate(coeffs):
            pw = deg - idx
            if pw >= 0: R[pw, k] = int(c)
    C = lil_matrix((g * phi_r, M), dtype=np.float64)
    for j in range(M):
        s = j % g; k = (j // g) % r
        for pw in range(phi_r):
            val = R[pw, k]
            if val != 0: C[s * phi_r + pw, j] = val
    return C.tocsc()

def circulant_matrix(M, supp):
    mat = lil_matrix((M, M), dtype=np.float64)
    for b in supp:
        for i in range(M):
            mat[(i + b) % M, i] = 1.0
    return mat.tocsc()

def get_divisors_of_set(M, vec):
    fft = np.fft.fft(vec)
    return [d for d in divisors(M) if d > 1 and abs(fft[M // d]) < 1e-6]

def is_periodic(M, vec):
    for p in factorint(M):
        if np.all(vec == np.roll(vec, M // p)): return p
    return None

def in_proper_subgroup(M, vec):
    idx = np.where(vec > 0.5)[0]
    for p in factorint(M):
        if len(set(idx % p)) == 1: return p
    return None

M = 1800
mod = (8, 9, 25)

# Split 11: B0 = {0,1,2,3} x {0,1,2} x {0,1,2,3,4} (|B|=60), A0 = {0,4} x {0,3,6} x {0,5,10,15,20} (|A|=30)
B0_pts = [crt_map((i, j, k), mod) for i in range(4) for j in range(3) for k in range(5)]
A_sz = []
for i in range(2):
    for j in range(3):
        for k in range(5):
            x0, y0, z0 = 4*i, 3*j, 5*k
            if j == 0 and k == 0: x0 = (x0 + 1) % 8 # 2-fiber shift in Z_8!
            elif i == 0 and k == 1: y0 = (y0 + 1) % 9 # 3-fiber shift in Z_9!
            elif i == 1 and j == 1: z0 = (z0 + 1) % 25 # 5-fiber shift in Z_25!
            elif j == 2 and k == 2: x0 = (x0 + 2) % 8 # extra shift by 2 in Z_8!
            A_sz.append(crt_map((x0, y0, z0), mod))

a = np.zeros(M, dtype=int); a[A_sz] = 1
b = np.zeros(M, dtype=int); b[B0_pts] = 1
conv = np.round(np.fft.ifft(np.fft.fft(a) * np.fft.fft(b)).real).astype(int)
assert np.all(conv == 1), "Szabo 1800 failed!"
print(f"Szabo Z_1800 Split 11: per=({is_periodic(M,a)},{is_periodic(M,b)}), sub=({in_proper_subgroup(M,a)},{in_proper_subgroup(M,b)})")
print(f"  D_A = {get_divisors_of_set(M, a)}")

# Test if ANY complement B' of Szabo A has unsupported divisor d* in [72, 200, 225, 1800]!
MA = circulant_matrix(M, A_sz)
lb = np.zeros(M); ub = np.ones(M); lb[0] = 1.0
rng = np.random.default_rng(777)
for d_star in [72, 200, 225, 1800]:
    C = cyclotomic_matrix(M, d_star)
    A_eq = vstack([MA, C], format='csc')
    b_eq = np.concatenate([np.ones(M), np.zeros(C.shape[0])])
    t0 = time.time()
    r = opt.milp(c=rng.uniform(-1, 1, M), integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                 constraints=opt.LinearConstraint(A_eq, b_eq, b_eq), options={'time_limit': 5.0})
    if r.success:
        b_new = np.round(r.x).astype(int)
        print(f"  Szabo A -> complement B' with unsup d*={d_star:4d}: FOUND ({time.time()-t0:.2f}s)! per={is_periodic(M,b_new)}, sub={in_proper_subgroup(M,b_new)}")
        # Immediately test if B' has ANY complement A' violating Phi_{d*}!!
        MB = circulant_matrix(M, np.where(b_new > 0.5)[0])
        c0 = C[0].toarray().ravel()
        for sgn in [1.0, -1.0]:
            r2 = opt.milp(c=sgn*c0, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                          constraints=opt.LinearConstraint(MB, np.ones(M), np.ones(M)), options={'time_limit': 5.0})
            if r2.success and abs(r2.fun) > 0.5:
                print(f"  !!! COUNTEREXAMPLE AT d*={d_star} !!!")
                raise SystemExit(0)
            print(f"    check complement A' of B': status={r2.status}, opt={sgn*r2.fun if r2.success else None}")
    else:
        print(f"  Szabo A -> complement B' with unsup d*={d_star:4d}: status={r.status} ({r.message[:35]}) ({time.time()-t0:.2f}s)")
