"""
1. Diagnose Split1_A_d360 in Z_1800:
   - Did HiGHS PROVE optimal 0-1 value == 0.0, or time out?
   - Does Split1_A_d360 admit a POSITIVE-DEFINITE weak complement violating Phi_360?
2. Understand the EXACT algebraic obstruction in the 2-prime Ramanujan PD system (M = 36):
   - Enumerate ALL 2^7 = 128 choices of x_phys on g < 36 and check why EVERY choice fails!
"""
import math, time
import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, mobius, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, csc_matrix, vstack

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

def make_standard_tiling(M, S_A):
    fac = factorint(M)
    A_set = [0]; B_set = [0]
    for p, e in sorted(fac.items()):
        ep = M // (p**e)
        for k in range(1, e + 1):
            step = ep * (p ** (k - 1))
            digits = [d * step for d in range(p)]
            if (p ** k) in S_A:
                A_set = [(a + v) % M for a in A_set for v in digits]
            else:
                B_set = [(b + v) % M for b in B_set for v in digits]
    a = np.zeros(M, dtype=int); a[A_set] = 1
    b = np.zeros(M, dtype=int); b[B_set] = 1
    return a, b

# PART 1: Diagnose Split1_A_d360 in Z_1800!
print("=== PART 1: EXACT DIAGNOSIS OF Z_1800 SPLIT 1 (|A|=30, S_A=[2,3,25], unsup d*=360) ===", flush=True)
M = 1800
a0, b0 = make_standard_tiling(M, [2, 3, 25])
rng = np.random.default_rng(2026)
# Reconstruct exact A with Phi_360 | A and Phi_72 | A
C360 = cyclotomic_matrix(M, 360)
C72 = cyclotomic_matrix(M, 72)
A_eq = vstack([circulant_matrix(M, np.where(b0 > 0.5)[0]), C360, C72], format='csc')
b_eq = np.concatenate([np.ones(M), np.zeros(C360.shape[0] + C72.shape[0])])
lb = np.zeros(M); ub = np.ones(M); lb[0] = 1.0
resA = opt.milp(c=rng.uniform(-1, 1, M), integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                constraints=opt.LinearConstraint(A_eq, b_eq, b_eq), options={'time_limit': 5.0})
assert resA.success
a_tile = np.round(resA.x).astype(int)
suppA = np.where(a_tile > 0.5)[0]
print(f"  Found tile A (|A|={len(suppA)}): {suppA[:10]}...", flush=True)

# Check EXACT 0-1 MILP status for max/min (C360[0] @ b) over ALL 0-1 complements b of A!
MA = circulant_matrix(M, suppA)
c0 = C360[0].toarray().ravel()
for sign, lbl in [(1.0, "min"), (-1.0, "max")]:
    t0 = time.time()
    r = opt.milp(c=sign * c0, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                 constraints=opt.LinearConstraint(MA, np.ones(M), np.ones(M)),
                 options={'time_limit': 15.0})
    print(f"  0-1 MILP {lbl} C360[0]@B: status={r.status} ({r.message[:45]}), val={sign*r.fun if r.success else None} ({time.time()-t0:.2f}s)", flush=True)

# Check EXACT LP (nonnegative weak complement g in [0,1]^M, 1_A * g = 1)!
for sign, lbl in [(1.0, "min"), (-1.0, "max")]:
    r = opt.linprog(sign * c0, A_eq=MA, b_eq=np.ones(M), bounds=(0.0, 1.0), method='highs')
    print(f"  LP weak complement {lbl} C360[0]@g: status={r.status}, val={sign*r.fun:.6f}", flush=True)
    if r.success and abs(r.fun) > 1e-4:
        g = r.x
        nz = np.where(g > 1e-6)[0]
        uniq_vals = sorted(set(np.round(g[nz], 4)))
        print(f"    |supp(g)|={len(nz)}, unique nonzero values={uniq_vals[:10]}", flush=True)

# NOW CHECK POSITIVE-DEFINITE WEAK COMPLEMENT (g_hat(k) >= 0, g(0)=1, g(-x)=g(x), 1_A * g = 1?
# Wait: recall Kiss-Marshall-Matolcsi-Somlai: weak complement g of A with g(0)=1, g>=0, 1_A * g = 1, g_hat >= 0!
# Since g is real and g_hat >= 0, g MUST be even (g[-x]=g[x])!
# Wait: does 1_A * g = 1 allow g to be even? Check!
# If g is even, (1_A * g)[k] = sum_{a in A} g[(k-a)%M] = 1 for all k.
# Even simpler: check on the 901 variables g[0..900] (g[M-j] = g[j]), with cosine transform >= 0!
print("  Checking POSITIVE-DEFINITE weak complement (g>=0, g even, g_hat>=0, 1_A*g=1)...", flush=True)
half = M // 2 + 1 # 0..900
# Build symmetric circulant matrix (1800 x 901)
MA_sym = lil_matrix((M, half), dtype=np.float64)
for a in suppA:
    for j in range(M):
        jj = j if j <= M // 2 else M - j
        MA_sym[(a + j) % M, jj] += 1.0
# Cosine transform matrix (901 x 901): g_hat[k] = g[0] + (-1)^k g[900] + 2 sum_{j=1}^{899} cos(2pi k j / M) g[j] >= 0
k_idx = np.arange(half)[:, None]
j_idx = np.arange(half)[None, :]
CosMat = 2.0 * np.cos(2.0 * np.pi * k_idx * j_idx / M)
CosMat[:, 0] = 1.0
CosMat[:, -1] = (-1.0) ** np.arange(half)
# Wait: g[0] = 1 is NOT required if we normalize sum(g) = 60? Actually 1_A * g = 1 AUTOMATICALLY fixes sum(g) = M/|A| = 60!
# And in Kiss-Marshall-Matolcsi-Somlai, g(0) = 1 is required for weak tiling (which is equivalent to g(a1-a2)=0 for a1!=a2 in A, since 0 <= g and (1_A*g)(a1) = sum_{a in A} g(a1-a) = 1!).
# Wait: let's test BOTH with g[0]=1 AND without g[0]=1!
c0_sym = np.zeros(half)
for j in range(M):
    jj = j if j <= M // 2 else M - j
    c0_sym[jj] += c0[j]

for fix_g0 in [False, True]:
    bnds = [(1.0, 1.0) if (fix_g0 and j == 0) else (0.0, 1.0) for j in range(half)]
    t0 = time.time()
    best_pd = 0.0
    for sign in [1.0, -1.0]:
        r = opt.linprog(sign * c0_sym, A_ub=-CosMat, b_ub=np.zeros(half),
                        A_eq=MA_sym.toarray(), b_eq=np.ones(M), bounds=bnds, method='highs')
        if r.success:
            best_pd = max(best_pd, abs(r.fun))
    print(f"  PD weak complement (fix_g0={fix_g0}): max |C360[0]@g| = {best_pd:.6f} ({time.time()-t0:.2f}s)", flush=True)

# PART 2: Exact mathematical structure of 2-prime Ramanujan PD infeasibility at M = 36!
print("\n=== PART 2: WHY IS 2-PRIME RAMANUJAN PD ALWAYS INFEASIBLE? (M = 36) ===", flush=True)
divs36 = divisors(36) # [1, 2, 3, 4, 6, 9, 12, 18, 36]
D = len(divs36)
K36 = np.zeros((D, D))
for i, d in enumerate(divs36):
    for j, g in enumerate(divs36):
        q = d // math.gcd(d, g)
        K36[i, j] = float(mobius(q)) / float(totient(q))
print("Divisors of 36:", divs36)
# For S_A = [4, 9], S_B = [2, 3], d* = 36:
# Look at the 36-row of K36!
i36 = divs36.index(36)
i4 = divs36.index(4)
i9 = divs36.index(9)
i2 = divs36.index(2)
i3 = divs36.index(3)
print("Row d= 4:", [round(v, 3) for v in K36[i4]])
print("Row d= 9:", [round(v, 3) for v in K36[i9]])
print("Row d=36:", [round(v, 3) for v in K36[i36]])
print("Row d= 2:", [round(v, 3) for v in K36[i2]])
print("Row d= 3:", [round(v, 3) for v in K36[i3]])
