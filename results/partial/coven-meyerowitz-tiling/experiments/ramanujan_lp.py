"""
EXACT Ramanujan-sum duality test for Coven-Meyerowitz (T2)!
For any M, let divs = divisors(M) (size D).
For any 0-1 tiling A + B = Z_M:
  f_g = #{(a1, a2) in A^2 : gcd(a1 - a2, M) = g} >= 0, f_M = |A|, sum f_g = |A|^2
  b_g = #{(b1, b2) in B^2 : gcd(b1 - b2, M) = g} >= 0, b_M = |B|, sum b_g = |B|^2
  Fhat_d = sum_g K[d, g] f_g >= 0,  where K[d, g] = mu(d / gcd(d,g)) / phi(d / gcd(d,g))
  Ghat_d = sum_g K[d, g] b_g >= 0
  Physical disjointness (Tijdeman): f_g * b_g = 0 for all g < M
  Fourier disjointness (tiling):    Fhat_d * Ghat_d = 0 for all d > 1
  Prime power partition (T1):       Fhat_s = 0 for s in S_A, Ghat_s = 0 for s in S_B
  Norm lower bound (if Fhat_d > 0): Fhat_d >= 1 (even stronger with prime factors!)

We encode this EXACT complementarity system as a TINY MILP (only 2*D binary indicators!)
and solve it for M = 36, 72, 180, 900, 1800!
"""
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
    
    # Variables:
    # f[0..D-1] (0 <= f_g <= |A|^2, f_M = |A|)
    # b[0..D-1] (0 <= b_g <= |B|^2, b_M = |B|)
    # x_phys[0..D-1] binary: x_phys[j]=1 => b_g = 0; x_phys[j]=0 => f_g = 0 (for g < M)
    # y_four[0..D-1] binary: y_four[i]=1 => Fhat_d = 0; y_four[i]=0 => Ghat_d = 0 (for d > 1)
    # Wait: Note Fhat_d <= |A|^2 and Ghat_d <= |B|^2 ALWAYS!
    # Also f_g <= |A| * (|A|-1) for g < M, and in fact f_g <= |A| * phi(M/g) (Wait: for each a in A, at most phi(M/g) elements in Z_M have gcd(a - a', M) = g, so f_g <= min(|A|*(|A|-1), |A|*phi(M/g))!)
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
        # x_phys
        lb[2*D + j] = 0.0
        ub[2*D + j] = 1.0
        integrality[2*D + j] = 1
        # y_four
        lb[3*D + j] = 0.0
        ub[3*D + j] = 1.0
        integrality[3*D + j] = 1

    # Fix known y_four:
    # d = 1: neither is 0 (Fhat_1 = |A|^2, Ghat_1 = |B|^2)
    # s in S_A: Fhat_s = 0 => y_four[s] = 1 (and Ghat_s >= 1 if use_gap!)
    # s in S_B: Ghat_s = 0 => y_four[s] = 0 (and Fhat_s >= 1 if use_gap!)
    # d_star: Fhat_{d*} > 0 (so y_four[d*] = 0 => Ghat_{d*} = 0!)
    for s in S_A:
        lb[3*D + idx[s]] = ub[3*D + idx[s]] = 1.0
    for s in S_B:
        lb[3*D + idx[s]] = ub[3*D + idx[s]] = 0.0
    lb[3*D + idx[d_star]] = ub[3*D + idx[d_star]] = 0.0

    # Also enforce NO periodicity (A periodic mod M/p <=> f_{M/p} = (p-1)*|A|? Actually periodic mod M/p implies f_{M/p} = (p-1)|A|, let's check!)
    # And enforce NO subgroup containment (A in coset of pZ_M <=> f_g = 0 for all p \nmid g)
    # Don't add those yet — let's see pure Ramanujan feasibility first!

    rows = []
    lhs_list = []
    rhs_list = []

    def add_row(entries, lo, hi):
        rows.append(entries)
        lhs_list.append(lo)
        rhs_list.append(hi)

    # sum f_g = |A|^2, sum b_g = |B|^2
    add_row([(j, 1.0) for j in range(D)], float(size_A**2), float(size_A**2))
    add_row([(D + j, 1.0) for j in range(D)], float(size_B**2), float(size_B**2))

    # Physical disjointness for g < M:
    # f_g <= ub[j] * x_phys[j]
    # b_g <= ub[D+j] * (1 - x_phys[j])
    for j, g in enumerate(divs):
        if g < M:
            add_row([(j, 1.0), (2*D + j, -ub[j])], -np.inf, 0.0)
            add_row([(D + j, 1.0), (2*D + j, ub[D + j])], -np.inf, ub[D + j])

    # Fourier nonnegativity & disjointness for d > 1:
    # Fhat_d = sum_j K[i, j] f_j >= 0
    # Ghat_d = sum_j K[i, j] b_j >= 0
    # Fhat_d <= |A|^2 * (1 - y_four[i])
    # Ghat_d <= |B|^2 * y_four[i]
    for i, d in enumerate(divs):
        if d == 1:
            continue
        f_entries = [(j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        b_entries = [(D + j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        
        if d == d_star:
            # Fhat_{d*} >= gap, Ghat_{d*} == 0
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
            # Fhat_d >= 0, Fhat_d + |A|^2 y_four[i] <= |A|^2
            add_row(f_entries, 0.0, np.inf)
            add_row(f_entries + [(3*D + i, float(size_A**2))], -np.inf, float(size_A**2))
            # Ghat_d >= 0, Ghat_d - |B|^2 y_four[i] <= 0
            add_row(b_entries, 0.0, np.inf)
            add_row(b_entries + [(3*D + i, -float(size_B**2))], -np.inf, 0.0)

    # Build sparse matrix
    A_mat = lil_matrix((len(rows), n_vars), dtype=np.float64)
    for r_idx, entries in enumerate(rows):
        for col, val in entries:
            A_mat[r_idx, col] += val
    
    # Objective: maximize Fhat_{d*} (or minimize 0)
    c = np.zeros(n_vars)
    i_star = idx[d_star]
    for j in range(D):
        c[j] = -K[i_star, j]

    res = opt.milp(c=c, integrality=integrality,
                   bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_mat.tocsc(), np.array(lhs_list), np.array(rhs_list)),
                   options={'time_limit': time_limit})
    return res, divs, K

# TEST 1: M = 36 = 2^2 * 3^2 (2 primes! T2 MUST hold for 0-1 sets! Does Ramanujan LP already kill it?!)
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

# TEST 2: M = 72 = 2^3 * 3^2
print("\n=== TEST 2: M = 72 = 2^3 * 3^2 ===")
for S_A, S_B in [([8, 9], [2, 4, 3]), ([2, 4, 9], [8, 3]), ([4, 8, 9], [2, 3])]:
    for d_star in get_t2_targets(S_A):
        res, divs, K = check_ramanujan_t2(72, S_A, S_B, d_star, require_int=False, use_gap=False)
        print(f"  S_A={S_A}, d*={d_star:2d}: {'FEASIBLE max='+f'{-res.fun:.4f}' if res.success else 'INFEASIBLE'}")

# TEST 3: M = 900 = 2^2 * 3^2 * 5^2 (3 primes!)
print("\n=== TEST 3: M = 900 = 2^2 * 3^2 * 5^2 ===")
for S_A, S_B in [([4, 9, 25], [2, 3, 5]), ([2, 3, 5], [4, 9, 25]), ([4, 9, 5], [2, 3, 25])]:
    for d_star in get_t2_targets(S_A):
        t0 = time.time()
        res, divs, K = check_ramanujan_t2(900, S_A, S_B, d_star, require_int=False, use_gap=False, time_limit=5.0)
        dt = time.time() - t0
        status = f"FEASIBLE max={-res.fun:.4f}" if res.success else f"STATUS={res.status} ({res.message[:30]})"
        print(f"  S_A={S_A}, d*={d_star:3d}: {status} ({dt:.2f}s)")
