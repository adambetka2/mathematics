"""
Exact-cover + unsupported-divisor hunter for Coven-Meyerowitz (T2) counterexamples!
1. First test on M = 72 and M = 180 and M = 900 to verify we can find tiles B with
   UNSUPPORTED DIVISORS (like the Z_180 tile of Kiss-Marshall-Matolcsi-Somlai!).
2. Then unleash on M = 1800 = 2^3 * 3^2 * 5^2 (the SMALLEST OPEN MODULUS!) across ALL 12 splits!
   At every tile B found, if B has an unsupported divisor d*, IMMEDIATELY check whether
   B admits a 0-1 complement A with Phi_{d*} \nmid A (exact linear MILP!).
"""
import time, itertools
import numpy as np
from sympy import cyclotomic_poly, divisors, factorint, totient, Poly
from sympy.abc import x
import scipy.optimize as opt
from scipy.sparse import lil_matrix, csc_matrix, vstack

def rad(d):
    r = 1
    for p in factorint(d): r *= p
    return r

_cache_C = {}
def cyclotomic_matrix(M, d):
    key = (M, d)
    if key in _cache_C: return _cache_C[key]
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
            if pw >= 0: R[pw, k] = int(c)
    C = lil_matrix((g * phi_r, M), dtype=np.float64)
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

def get_prime_powers(M):
    pps = []
    for p, e in sorted(factorint(M).items()):
        for k in range(1, e + 1): pps.append(p**k)
    return pps

def get_divisors_of_set(M, vec):
    # Fast FFT check!
    fft = np.fft.fft(vec)
    divs = [d for d in divisors(M) if d > 1]
    hit = []
    for d in divs:
        # primitive d-th root is index M//d; check all coprime multiples?
        # Wait: vec is integer, so Phi_d | vec iff fft[M//d] == 0 (up to numerical tol)!
        if abs(fft[M // d]) < 1e-6:
            hit.append(d)
    return hit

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

def circulant_matrix(M, supp):
    """Sparse M x M matrix M_B where (M_B @ a)[k] = sum_{b in supp} a[(k - b) % M]."""
    mat = lil_matrix((M, M), dtype=np.float64)
    for b in supp:
        for i in range(M):
            mat[(i + b) % M, i] = 1.0
    return mat.tocsc()

def solve_complement(M, fixed_vec, obj=None, extra_eq=None, time_limit=3.0, fix_zero=True):
    """Find 0-1 vector x such that x + fixed_vec = Z_M."""
    supp = np.where(fixed_vec > 0.5)[0]
    A_eq = circulant_matrix(M, supp)
    b_eq = np.ones(M, dtype=np.float64)
    if extra_eq is not None:
        A_eq = vstack([A_eq, extra_eq], format='csc')
        b_eq = np.concatenate([b_eq, np.zeros(extra_eq.shape[0])])
    lb = np.zeros(M); ub = np.ones(M)
    if fix_zero:
        lb[0] = 1.0
    if obj is None:
        obj = np.zeros(M)
    res = opt.milp(c=obj, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_eq, b_eq, b_eq),
                   options={'time_limit': time_limit})
    if res.success:
        return np.round(res.x).astype(int)
    return None

def check_t2_violation_for_fixed_B(M, b_vec, S_A, unsupported_d_list, time_limit=5.0):
    """
    Given a tile B with unsupported divisors in unsupported_d_list,
    check if there exists ANY 0-1 complement A of B violating Phi_{d*} | A!
    """
    supp = np.where(b_vec > 0.5)[0]
    A_eq = circulant_matrix(M, supp)
    b_eq = np.ones(M, dtype=np.float64)
    lb = np.zeros(M); ub = np.ones(M); lb[0] = 1.0
    for d_star in unsupported_d_list:
        C = cyclotomic_matrix(M, d_star)
        # Try maximizing and minimizing a few random linear combinations of rows of C!
        rng = np.random.default_rng(12345 + d_star)
        for trial in range(4):
            w = rng.choice([-1.0, 0.0, 1.0], size=C.shape[0])
            if np.all(w == 0): w[0] = 1.0
            obj = np.asarray(w @ C).ravel()
            for sign in [1.0, -1.0]:
                res = opt.milp(c=sign * obj, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                               constraints=opt.LinearConstraint(A_eq, b_eq, b_eq),
                               options={'time_limit': time_limit})
                if res.success:
                    a = np.round(res.x).astype(int)
                    if np.max(np.abs(C @ a)) > 0.5:
                        print(f"!!! COUNTEREXAMPLE FOUND TO COVEN-MEYEROWITZ T2 AT M={M}, d*={d_star} !!!")
                        return a, d_star
    return None, None

def make_standard_tiling(M, S_A):
    """
    Build standard product tiling A0 + B0 = Z_M with prime-power divisor sets S_A and S_B.
    In CRT coordinates Z_{p^e}, if p^k in S_A (k=1..e), include digit {0, ..., p-1} * p^{k-1} in A0, else in B0.
    """
    fac = factorint(M)
    # Build via polynomial product mod x^M - 1!
    # Wait: in Z_{p^e}, Phi_{p^k}(x) = 1 + x^{p^{k-1}} + ... + x^{(p-1)p^{k-1}}.
    # Wait: using CRT, map each prime power component into Z_M via orthogonal idempotents!
    A_set = [0]
    B_set = [0]
    for p, e in sorted(fac.items()):
        # element e_p = M // p^e (has order p^e in Z_M!)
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
    # verify tiling
    conv = np.round(np.fft.ifft(np.fft.fft(a) * np.fft.fft(b)).real).astype(int)
    assert np.all(conv == 1), f"Standard tiling failed! min={conv.min()} max={conv.max()}"
    return a, b

def is_periodic(M, vec):
    for p in factorint(M):
        if np.all(vec == np.roll(vec, M // p)):
            return p
    return None

# TEST 1: Warm-up on M = 72 and M = 180 and M = 900!
for M, S_A in [(72, [4, 8, 9]), (180, [4, 9, 5]), (900, [4, 9, 25]), (900, [4, 9, 5])]:
    pps = get_prime_powers(M)
    S_B = [s for s in pps if s not in S_A]
    t2_A = get_t2_targets(S_A)
    t2_B = get_t2_targets(S_B)
    a, b = make_standard_tiling(M, S_A)
    print(f"\n=== EXPLORING M={M}, S_A={S_A} (|A|={a.sum()}), S_B={S_B} (|B|={b.sum()}) ===")
    rng = np.random.default_rng(7)
    found_unsup = set()
    for step in range(12):
        # Alternate: fix a -> find new b with random objective (trying to break periodicity!)
        obj_b = rng.uniform(-1, 1, size=M)
        b_new = solve_complement(M, a, obj=obj_b, time_limit=2.0)
        if b_new is not None: b = b_new
        divs_b = get_divisors_of_set(M, b)
        unsup_b = [d for d in t2_A if d in divs_b]
        
        obj_a = rng.uniform(-1, 1, size=M)
        a_new = solve_complement(M, b, obj=obj_a, time_limit=2.0)
        if a_new is not None: a = a_new
        divs_a = get_divisors_of_set(M, a)
        unsup_a = [d for d in t2_B if d in divs_a]

        per_a = is_periodic(M, a); per_b = is_periodic(M, b)
        # Check if A or B violates T2!!
        viol_a = [d for d in t2_A if d not in divs_a]
        viol_b = [d for d in t2_B if d not in divs_b]
        if viol_a or viol_b:
            print(f"  STEP {step}: !!! VIOLATION A={viol_a} B={viol_b} !!!")
        if unsup_b or unsup_a or (per_a is None and per_b is None):
            key = (tuple(unsup_a), tuple(unsup_b), per_a, per_b)
            if key not in found_unsup:
                found_unsup.add(key)
                print(f"  step {step:2d}: per=({per_a},{per_b}), unsup_A={unsup_a}, unsup_B={unsup_b}, #D=({len(divs_a)},{len(divs_b)})")
