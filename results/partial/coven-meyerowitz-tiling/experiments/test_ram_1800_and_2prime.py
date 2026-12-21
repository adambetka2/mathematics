"""
1. Prove/check whether 2-prime M = p^a q^b ALWAYS has INFEASIBLE real PD Ramanujan LP!
   Test M = 36, 72, 100, 108, 144, 200, 225, 324, 400!
2. Run REAL (fast!) Ramanujan PD complementarity on ALL 12 splits of M = 1800
   to find WHICH (S_A, S_B, d*) are ALREADY killed by pure PD Ramanujan LP vs which survive!
"""
import math, time, itertools
import numpy as np
from sympy import divisors, factorint, totient, mobius
import scipy.optimize as opt
from scipy.sparse import lil_matrix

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

def check_ram_real(M, S_A, S_B, d_star, min_gap=1.0, time_limit=8.0):
    divs, K = ramanujan_matrix(M)
    D = len(divs)
    idx = {d: i for i, d in enumerate(divs)}
    size_A = 1
    for s in S_A: size_A *= list(factorint(s).keys())[0]
    size_B = M // size_A
    primes_M = list(factorint(M).keys())

    n_vars = 4 * D
    lb = np.zeros(n_vars); ub = np.zeros(n_vars); integrality = np.zeros(n_vars)
    for j, g in enumerate(divs):
        phi_Mg = int(totient(M // g))
        if g == M:
            lb[j] = ub[j] = float(size_A)
            lb[D + j] = ub[D + j] = float(size_B)
        else:
            ub[j] = float(min(size_A * (size_A - 1), size_A * phi_Mg))
            ub[D + j] = float(min(size_B * (size_B - 1), size_B * phi_Mg))
        lb[2*D + j] = 0.0; ub[2*D + j] = 1.0; integrality[2*D + j] = 1
        lb[3*D + j] = 0.0; ub[3*D + j] = 1.0; integrality[3*D + j] = 1

    for s in S_A: lb[3*D + idx[s]] = ub[3*D + idx[s]] = 1.0
    for s in S_B: lb[3*D + idx[s]] = ub[3*D + idx[s]] = 0.0
    lb[3*D + idx[d_star]] = ub[3*D + idx[d_star]] = 0.0

    rows, lhs_list, rhs_list = [], [], []
    def add_row(entries, lo, hi):
        rows.append(entries); lhs_list.append(lo); rhs_list.append(hi)

    add_row([(j, 1.0) for j in range(D)], float(size_A**2), float(size_A**2))
    add_row([(D + j, 1.0) for j in range(D)], float(size_B**2), float(size_B**2))

    for j, g in enumerate(divs):
        if g < M:
            add_row([(j, 1.0), (2*D + j, -ub[j])], -np.inf, 0.0)
            add_row([(D + j, 1.0), (2*D + j, ub[D + j])], -np.inf, ub[D + j])

    for i, d in enumerate(divs):
        if d == 1: continue
        f_entries = [(j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        b_entries = [(D + j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        if d == d_star:
            add_row(f_entries, min_gap, np.inf)
            add_row(b_entries, 0.0, 0.0)
        elif d in S_A:
            add_row(f_entries, 0.0, 0.0)
            add_row(b_entries, min_gap, np.inf)
        elif d in S_B:
            add_row(f_entries, min_gap, np.inf)
            add_row(b_entries, 0.0, 0.0)
        else:
            add_row(f_entries, 0.0, np.inf)
            add_row(f_entries + [(3*D + i, float(size_A**2))], -np.inf, float(size_A**2))
            add_row(b_entries, 0.0, np.inf)
            add_row(b_entries + [(3*D + i, -float(size_B**2))], -np.inf, 0.0)

    A_mat = lil_matrix((len(rows), n_vars), dtype=np.float64)
    for r_idx, entries in enumerate(rows):
        for col, val in entries: A_mat[r_idx, col] += val
    res = opt.milp(c=np.zeros(n_vars), integrality=integrality, bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_mat.tocsc(), np.array(lhs_list), np.array(rhs_list)),
                   options={'time_limit': time_limit})
    return res, divs, K

print("=== 2-PRIME TEST (M = 100, 108, 144, 225) ===", flush=True)
for M, S_A, S_B in [
    (100, [4, 25], [2, 5]),
    (108, [4, 27], [2, 3, 9]),
    (144, [16, 9], [2, 4, 8, 3]),
    (144, [4, 16, 9], [2, 8, 3]),
    (225, [9, 25], [3, 5]),
]:
    for d_star in get_t2_targets(S_A):
        res, _, _ = check_ram_real(M, S_A, S_B, d_star, min_gap=1e-4, time_limit=5.0)
        print(f"  M={M:3d} S_A={S_A} d*={d_star:3d}: {'FEASIBLE' if res.success else 'INFEASIBLE' if res.status==2 else 'TIMEOUT'}", flush=True)

print("\n=== M = 1800: TOP-LEVEL d* = 1800 & ALL-TOP SPLITS ===", flush=True)
# Test Split 11: S_A=[8,9,25], S_B=[2,3,4,5], d*=1800 (and 72, 200, 225)
# Test Split 0: S_B=[4,8,9,25], S_A=[2,3,5], d*=1800 (for B violating T2!)
for name, S_A, S_B in [
    ("Split11_A=[8,9,25]", [8, 9, 25], [2, 3, 4, 5]),
    ("Split0_A=[4,8,9,25]", [4, 8, 9, 25], [2, 3, 5]),
    ("Split10_A=[5,8,9]", [5, 8, 9], [2, 3, 4, 25]),
]:
    print(f"\n  {name}:", flush=True)
    for d_star in get_t2_targets(S_A):
        t0 = time.time()
        res, _, _ = check_ram_real(1800, S_A, S_B, d_star, min_gap=1.0, time_limit=8.0)
        dt = time.time() - t0
        st = 'FEASIBLE' if res.success else ('INFEASIBLE' if res.status==2 else 'TIMEOUT')
        print(f"    d*={d_star:4d}: {st} ({dt:.2f}s)", flush=True)
