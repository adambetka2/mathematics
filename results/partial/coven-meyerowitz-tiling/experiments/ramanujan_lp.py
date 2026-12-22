import math
import time
import itertools
import numpy as np
from sympy import divisors, factorint, totient, mobius
import scipy.optimize as opt
from scipy.sparse import lil_matrix, csc_matrix

def ramanujan_matrix(M):
    divs = divisors(M)
    D = len(divs)
    K = np.zeros((D, D), dtype=np.float64)
    for i, d in enumerate(divs):
        for j, g in enumerate(divs):
            q = d // math.gcd(d, g)
            K[i, j] = float(mobius(q)) / float(totient(q))
    return divs, K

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

def check_ramanujan_t2(M, S_A, S_B, d_star, require_int=False, use_gap=True, time_limit=10.0):
    divs, K = ramanujan_matrix(M)
    D = len(divs)
    idx = {d: i for i, d in enumerate(divs)}
    size_A = 1
    for s in S_A:
        size_A *= list(factorint(s).keys())[0]
    size_B = M // size_A
    
    n_vars = 4 * D
    lb = np.zeros(n_vars)
    ub = np.zeros(n_vars)
    integrality = np.zeros(n_vars)
    
    for j, g in enumerate(divs):
        phi_Mg = int(totient(M // g))
        if g == M:
            lb[j] = ub[j] = float(size_A)
            lb[D + j] = ub[D + j] = float(size_B)
        else:
            ub[j] = float(min(size_A * (size_A - 1), size_A * phi_Mg))
            ub[D + j] = float(min(size_B * (size_B - 1), size_B * phi_Mg))
        if require_int:
            integrality[j] = 1
            integrality[D + j] = 1
        lb[2*D + j] = 0.0
        ub[2*D + j] = 1.0
        integrality[2*D + j] = 1
        lb[3*D + j] = 0.0
        ub[3*D + j] = 1.0
        integrality[3*D + j] = 1

    for s in S_A:
        lb[3*D + idx[s]] = ub[3*D + idx[s]] = 1.0
    for s in S_B:
        lb[3*D + idx[s]] = ub[3*D + idx[s]] = 0.0
    lb[3*D + idx[d_star]] = ub[3*D + idx[d_star]] = 0.0


    rows = []
    lhs_list = []
    rhs_list = []

    def add_row(entries, lo, hi):
        rows.append(entries)
        lhs_list.append(lo)
        rhs_list.append(hi)

    add_row([(j, 1.0) for j in range(D)], float(size_A**2), float(size_A**2))
    add_row([(D + j, 1.0) for j in range(D)], float(size_B**2), float(size_B**2))

    for j, g in enumerate(divs):
        if g < M:
            add_row([(j, 1.0), (2*D + j, -ub[j])], -np.inf, 0.0)
            add_row([(D + j, 1.0), (2*D + j, ub[D + j])], -np.inf, ub[D + j])

    for i, d in enumerate(divs):
        if d == 1:
            continue
        f_entries = [(j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        b_entries = [(D + j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        
        if d == d_star:
            gap = 1.0 if use_gap else 1e-3
            add_row(f_entries, gap, np.inf)
            add_row(b_entries, 0.0, 0.0)
        elif d in S_A:
            add_row(f_entries, 0.0, 0.0)
            add_row(b_entries, 1.0 if use_gap else 0.0, np.inf)
        elif d in S_B:
            add_row(f_entries, 1.0 if use_gap else 0.0, np.inf)
            add_row(b_entries, 0.0, 0.0)
        else:
            add_row(f_entries, 0.0, np.inf)
            add_row(f_entries + [(3*D + i, float(size_A**2))], -np.inf, float(size_A**2))
            add_row(b_entries, 0.0, np.inf)
            add_row(b_entries + [(3*D + i, -float(size_B**2))], -np.inf, 0.0)

    A_mat = lil_matrix((len(rows), n_vars), dtype=np.float64)
    for r_idx, entries in enumerate(rows):
        for col, val in entries:
            A_mat[r_idx, col] += val
    
    c = np.zeros(n_vars)
    i_star = idx[d_star]
    for j in range(D):
        c[j] = -K[i_star, j]

    res = opt.milp(c=c, integrality=integrality,
                   bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_mat.tocsc(), np.array(lhs_list), np.array(rhs_list)),
                   options={'time_limit': time_limit})
    return res, divs, K

print("=== TEST 1: M = 36 = 2^2 * 3^2 ===")
for S_A, S_B in [([4, 9], [2, 3]), ([2, 3], [4, 9]), ([4, 3], [2, 9])]:
    for d_star in get_t2_targets(S_A):
        res, divs, K = check_ramanujan_t2(36, S_A, S_B, d_star, require_int=False, use_gap=False)
        if res.success:
            D = len(divs)
            f = res.x[:D]; b = res.x[D:2*D]
            Fhat = K @ f; Ghat = K @ b
            print(f"  S_A={S_A}, d*={d_star:2d}: FEASIBLE! max Fhat_d*={Fhat[divs.index(d_star)]:.4f}")
            print(f"    supp(f)={[divs[j] for j in range(D) if f[j]>1e-6]}")
            print(f"    supp(b)={[divs[j] for j in range(D) if b[j]>1e-6]}")
            print(f"    zero(Fhat)={[divs[i] for i in range(D) if Fhat[i]<1e-6]}")
            print(f"    zero(Ghat)={[divs[i] for i in range(D) if Ghat[i]<1e-6]}")
        else:
            print(f"  S_A={S_A}, d*={d_star:2d}: INFEASIBLE! ({res.message})")

print("\n=== TEST 2: M = 72 = 2^3 * 3^2 ===")
for S_A, S_B in [([8, 9], [2, 4, 3]), ([2, 4, 9], [8, 3]), ([4, 8, 9], [2, 3])]:
    for d_star in get_t2_targets(S_A):
        res, divs, K = check_ramanujan_t2(72, S_A, S_B, d_star, require_int=False, use_gap=False)
        print(f"  S_A={S_A}, d*={d_star:2d}: {'FEASIBLE max='+f'{-res.fun:.4f}' if res.success else 'INFEASIBLE'}")

print("\n=== TEST 3: M = 900 = 2^2 * 3^2 * 5^2 ===")
for S_A, S_B in [([4, 9, 25], [2, 3, 5]), ([2, 3, 5], [4, 9, 25]), ([4, 9, 5], [2, 3, 25])]:
    for d_star in get_t2_targets(S_A):
        t0 = time.time()
        res, divs, K = check_ramanujan_t2(900, S_A, S_B, d_star, require_int=False, use_gap=False, time_limit=5.0)
        dt = time.time() - t0
        status = f"FEASIBLE max={-res.fun:.4f}" if res.success else f"STATUS={res.status} ({res.message[:30]})"
        print(f"  S_A={S_A}, d*={d_star:3d}: {status} ({dt:.2f}s)")
