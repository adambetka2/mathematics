import time
import itertools
import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, vstack, csc_matrix, hstack, eye

def rad(d):
    r = 1
    for p in factorint(d):
        r *= p
    return r

_cache_C = {}
def cyclotomic_matrix(M, d):
    key = (M, d)
    if key in _cache_C:
        return _cache_C[key]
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
    res = C.tocsc()
    _cache_C[key] = res
    return res

def get_t2_targets(S):
    """Return all products d = s_1 * ... * s_m (m >= 2) of pairwise coprime elements in S."""
    by_prime = {}
    for s in S:
        p = list(factorint(s).keys())[0]
        by_prime.setdefault(p, []).append(s)
    primes = sorted(by_prime.keys())
    targets = []
    for r in range(2, len(primes) + 1):
        for psub in itertools.combinations(primes, r):
            for tup in itertools.product(*(by_prime[p] for p in psub)):
                prod = 1
                for v in tup:
                    prod *= v
                targets.append(prod)
    return sorted(targets)

def find_set_with_divisors(M, size, req_divs, forbid_periodic=True, time_limit=5.0, seed_obj=None):
    """
    Find a 0-1 vector b of length M with sum(b) == size, b[0] == 1,
    Phi_d | B for all d in req_divs.
    Optionally add cuts forbidding exact periodicity mod M/p?
    Wait: exact periodicity mod M/p means b[j] == b[(j + M/p)%M] for all j.
    We can't forbid equality linearly without an auxiliary binary, OR we can just
    use a random linear objective to find non-periodic solutions first!
    """
    mats = [np.ones((1, M))]
    rhs = [float(size)]
    for d in req_divs:
        C = cyclotomic_matrix(M, d)
        mats.append(C)
        rhs.extend([0.0] * C.shape[0])
    A_eq = vstack([csc_matrix(m) for m in mats], format='csc')
    b_eq = np.array(rhs, dtype=np.float64)
    
    bounds = opt.Bounds(lb=np.zeros(M), ub=np.ones(M))
    # fix b[0] = 1 by translation symmetry
    bounds.lb[0] = 1.0
    
    if seed_obj is None:
        rng = np.random.default_rng(42)
        c = rng.uniform(-1.0, 1.0, size=M)
    else:
        c = seed_obj
    
    constraints = opt.LinearConstraint(A_eq, b_eq, b_eq)
    integrality = np.ones(M)
    res = opt.milp(c=c, integrality=integrality, bounds=bounds, constraints=constraints,
                   options={'time_limit': time_limit})
    return res

def check_all_divisors(M, vec):
    divs = [d for d in divisors(M) if d > 1]
    hit = []
    for d in divs:
        C = cyclotomic_matrix(M, d)
        if np.max(np.abs(C @ vec)) < 1e-5:
            hit.append(d)
    return hit

def is_periodic(M, vec):
    for p in factorint(M):
        step = M // p
        if np.all(np.abs(vec - np.roll(vec, step)) < 1e-5):
            return p
    return None

def in_proper_subgroup(M, vec):
    idx = np.where(vec > 0.5)[0]
    for p in factorint(M):
        if len(set(idx % p)) == 1:
            return p
    return None

# Calibration on M = 900 first!
print("=== CALIBRATION: M = 900 = 2^2 * 3^2 * 5^2 ===")
M = 900
# Split: S_A = [4, 9, 25] (|A|=30), S_B = [2, 3, 5] (|B|=30)
for d_star in [36, 100, 225, 900]:
    t0 = time.time()
    res = find_set_with_divisors(M, 30, [2, 3, 5, d_star], time_limit=5.0)
    dt = time.time() - t0
    if res.success:
        b = np.round(res.x).astype(int)
        hit = check_all_divisors(M, b)
        per = is_periodic(M, b)
        sub = in_proper_subgroup(M, b)
        # Check if any prime power from S_A accidentally divides B!
        bad_pp = [s for s in [4, 9, 25] if s in hit]
        print(f"  d*={d_star:4d}: FEASIBLE ({dt:.2f}s), per={per}, sub={sub}, bad_pp={bad_pp}, #divs={len(hit)}")
    else:
        print(f"  d*={d_star:4d}: status={res.status} ({res.message}) ({dt:.2f}s)")

# Now try M = 1800!
print("\n=== PROBING M = 1800 = 2^3 * 3^2 * 5^2 (Top-level d* = 1800, 900, 360, 600) ===")
M = 1800
# Test split [11]: S_A = [8, 9, 25] (|A|=30), S_B = [2, 3, 4, 5] (|B|=60)
for name, size_B, S_B, S_A, d_list in [
    ("Split11_A_viol (|B|=60, S_B=[2,3,4,5])", 60, [2, 3, 4, 5], [8, 9, 25], [72, 200, 225, 1800]),
    ("Split0_B_viol (|A|=30, S_A=[2,3,5])", 30, [2, 3, 5], [4, 8, 9, 25], [36, 72, 100, 200, 225, 900, 1800]),
]:
    print(f"\nCase: {name}")
    for d_star in d_list:
        t0 = time.time()
        res = find_set_with_divisors(M, size_B, S_B + [d_star], time_limit=5.0)
        dt = time.time() - t0
        if res.success:
            b = np.round(res.x).astype(int)
            hit = check_all_divisors(M, b)
            per = is_periodic(M, b)
            sub = in_proper_subgroup(M, b)
            bad_pp = [s for s in S_A if s in hit]
            print(f"  d*={d_star:4d}: FEASIBLE ({dt:.2f}s), per={per}, sub={sub}, bad_pp={bad_pp}, #divs={len(hit)}")
        else:
            print(f"  d*={d_star:4d}: status={res.status} ({res.message}) ({dt:.2f}s)")
