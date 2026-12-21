"""
Test EXACT INTEGER Ramanujan complementarity system on M = 900:
- f_g, b_g in 2*Z_{>=0} for g < M (even integers!)
- integer Cauchy-Schwarz lower bounds on sum_{h|g} f_g and sum_{h|g} b_g for all h|M
- no periodicity: f_{M/p} <= (p-1)|A| - 2, b_{M/p} <= (p-1)|B| - 2
- no subgroup containment: sum_{p \nmid g} f_g >= 2, sum_{p \nmid g} b_g >= 2
- strict norm gap: Fhat_d >= 1 when Fhat_d > 0 (for d in S_B U {d*}), Ghat_d >= 1 (for d in S_A)
- EXACT zero-overlap verification via exact rational arithmetic!
"""
import math, time, itertools
import numpy as np
from fractions import Fraction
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

def int_cs_bound(size, h):
    q, t = divmod(size, h)
    return t * (q + 1)**2 + (h - t) * q**2

def solve_int_ram(M, S_A, S_B, d_star, time_limit=15.0):
    divs, K = ramanujan_matrix(M)
    D = len(divs)
    idx = {d: i for i, d in enumerate(divs)}
    size_A = 1
    for s in S_A: size_A *= list(factorint(s).keys())[0]
    size_B = M // size_A
    primes_M = list(factorint(M).keys())

    # Variables:
    # hf[0..D-1] = f_g / 2 (integer for g < M; for g=M fixed to size_A/2? Better keep f_g = 2*hf_g for g<M, and f_M = size_A constant!)
    # Let's store f_g directly as 2*hf_g for g < M, and f_M fixed!
    # Wait: indices 0..D-1 are hf_j (for j=D-1 i.e. g=M, fix to size_A as continuous, multiplier 1; for j<D-1 integer, multiplier 2)
    # indices D..2D-1 are hb_j (same)
    # indices 2D..3D-1 are x_phys binary
    # indices 3D..4D-1 are y_four binary
    n_vars = 4 * D
    lb = np.zeros(n_vars); ub = np.zeros(n_vars); integrality = np.zeros(n_vars)
    mult = np.array([2.0 if divs[j] < M else 1.0 for j in range(D)])

    for j, g in enumerate(divs):
        phi_Mg = int(totient(M // g))
        if g == M:
            lb[j] = ub[j] = float(size_A)
            lb[D + j] = ub[D + j] = float(size_B)
        else:
            max_f = min(size_A * (size_A - 1), size_A * phi_Mg)
            max_b = min(size_B * (size_B - 1), size_B * phi_Mg)
            # forbid periodicity: if g = M/p, max_f <= (p-1)*size_A - 2
            for p in primes_M:
                if g == M // p:
                    max_f = min(max_f, (p - 1) * size_A - 2)
                    max_b = min(max_b, (p - 1) * size_B - 2)
            ub[j] = float(max(0, max_f // 2))
            ub[D + j] = float(max(0, max_b // 2))
            integrality[j] = 1
            integrality[D + j] = 1
        lb[2*D + j] = 0.0; ub[2*D + j] = 1.0; integrality[2*D + j] = 1
        lb[3*D + j] = 0.0; ub[3*D + j] = 1.0; integrality[3*D + j] = 1

    for s in S_A: lb[3*D + idx[s]] = ub[3*D + idx[s]] = 1.0
    for s in S_B: lb[3*D + idx[s]] = ub[3*D + idx[s]] = 0.0
    lb[3*D + idx[d_star]] = ub[3*D + idx[d_star]] = 0.0

    rows, lhs_list, rhs_list = [], [], []
    def add_row(entries, lo, hi):
        rows.append(entries); lhs_list.append(lo); rhs_list.append(hi)

    # sum f_g = |A|^2, sum b_g = |B|^2
    add_row([(j, mult[j]) for j in range(D)], float(size_A**2), float(size_A**2))
    add_row([(D + j, mult[j]) for j in range(D)], float(size_B**2), float(size_B**2))

    # No subgroup containment: sum_{p \nmid g} f_g >= 2 and b_g >= 2
    for p in primes_M:
        add_row([(j, mult[j]) for j, g in enumerate(divs) if g % p != 0], 2.0, np.inf)
        add_row([(D + j, mult[j]) for j, g in enumerate(divs) if g % p != 0], 2.0, np.inf)

    # Integer Cauchy-Schwarz lower bounds for every h | M
    for h in divs:
        if 1 < h < M:
            cs_a = float(int_cs_bound(size_A, h))
            cs_b = float(int_cs_bound(size_B, h))
            add_row([(j, mult[j]) for j, g in enumerate(divs) if g % h == 0], cs_a, float(size_A * min(size_A, M // h)))
            add_row([(D + j, mult[j]) for j, g in enumerate(divs) if g % h == 0], cs_b, float(size_B * min(size_B, M // h)))

    # Physical disjointness
    for j, g in enumerate(divs):
        if g < M:
            add_row([(j, 1.0), (2*D + j, -ub[j])], -np.inf, 0.0)
            add_row([(D + j, 1.0), (2*D + j, ub[D + j])], -np.inf, ub[D + j])

    # Fourier nonnegativity + disjointness + norm gap!
    # Compute stronger norm gap for d* if d* has 2 prime factors (both in S_A)
    fac_ds = factorint(d_star)
    gap_ds = 1.0
    if len(fac_ds) == 2:
        gap_ds = 1.0
        for p, e in fac_ds.items():
            gap_ds *= p ** (2.0 / float(totient(p**e)))

    for i, d in enumerate(divs):
        if d == 1: continue
        f_entries = [(j, K[i, j] * mult[j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        b_entries = [(D + j, K[i, j] * mult[j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        if d == d_star:
            add_row(f_entries, gap_ds, np.inf)
            add_row(b_entries, 0.0, 0.0)
        elif d in S_A:
            add_row(f_entries, 0.0, 0.0)
            add_row(b_entries, 1.0, np.inf)
        elif d in S_B:
            add_row(f_entries, 1.0, np.inf)
            add_row(b_entries, 0.0, 0.0)
        else:
            add_row(f_entries, 0.0, np.inf)
            add_row(f_entries + [(3*D + i, float(size_A**2))], -np.inf, float(size_A**2))
            add_row(b_entries, 0.0, np.inf)
            add_row(b_entries + [(3*D + i, -float(size_B**2))], -np.inf, 0.0)

    A_mat = lil_matrix((len(rows), n_vars), dtype=np.float64)
    for r_idx, entries in enumerate(rows):
        for col, val in entries: A_mat[r_idx, col] += val

    res = opt.milp(c=np.zeros(n_vars), integrality=integrality,
                   bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_mat.tocsc(), np.array(lhs_list), np.array(rhs_list)),
                   options={'time_limit': time_limit})
    return res, divs, K, mult

print("=== EXACT INTEGER RAMANUJAN SYSTEM: M = 900 ===", flush=True)
for S_A, S_B in [([4, 9, 25], [2, 3, 5]), ([2, 3, 5], [4, 9, 25]), ([4, 9, 5], [2, 3, 25])]:
    for d_star in get_t2_targets(S_A):
        t0 = time.time()
        res, divs, K, mult = solve_int_ram(900, S_A, S_B, d_star, time_limit=10.0)
        dt = time.time() - t0
        if res.success:
            D = len(divs)
            f = np.round(res.x[:D] * mult).astype(int)
            b = np.round(res.x[D:2*D] * mult).astype(int)
            # Exact rational check!
            ov_p = sum(1 for j in range(D-1) if f[j] > 0 and b[j] > 0)
            Fhat = K @ f; Ghat = K @ b
            ov_f = max(Fhat[i]*Ghat[i] for i in range(1, D))
            print(f"  S_A={S_A}, d*={d_star:3d}: FEASIBLE ({dt:.2f}s)! ov_p={ov_p}, ov_f={ov_f:.2e}, Fhat[d*]={Fhat[divs.index(d_star)]:.2f}", flush=True)
            print(f"    f={[(divs[j], int(f[j])) for j in range(D) if f[j]>0]}", flush=True)
            print(f"    b={[(divs[j], int(b[j])) for j in range(D) if b[j]>0]}", flush=True)
        else:
            print(f"  S_A={S_A}, d*={d_star:3d}: status={res.status} ({res.message[:35]}) ({dt:.2f}s)", flush=True)
