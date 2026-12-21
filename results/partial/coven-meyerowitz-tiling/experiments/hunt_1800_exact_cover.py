"""
Exact-cover + unsupported-divisor + (T2)-violation hunter on Z_180, Z_900, and ALL 12 splits of Z_1800!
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
    fft = np.fft.fft(vec)
    divs = [d for d in divisors(M) if d > 1]
    return [d for d in divs if abs(fft[M // d]) < 1e-6]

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

def is_periodic(M, vec):
    for p in factorint(M):
        if np.all(vec == np.roll(vec, M // p)): return p
    return None

def in_proper_subgroup(M, vec):
    idx = np.where(vec > 0.5)[0]
    for p in factorint(M):
        if len(set(idx % p)) == 1: return p
    return None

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

def find_complement_with_div(M, fixed_vec, d_req_list, time_limit=4.0, obj=None):
    supp = np.where(fixed_vec > 0.5)[0]
    mats = [circulant_matrix(M, supp)]
    rhs = [np.ones(M, dtype=np.float64)]
    for d in d_req_list:
        C = cyclotomic_matrix(M, d)
        mats.append(C)
        rhs.append(np.zeros(C.shape[0], dtype=np.float64))
    A_eq = vstack(mats, format='csc')
    b_eq = np.concatenate(rhs)
    lb = np.zeros(M); ub = np.ones(M); lb[0] = 1.0
    if obj is None: obj = np.zeros(M)
    res = opt.milp(c=obj, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_eq, b_eq, b_eq),
                   options={'time_limit': time_limit})
    if res.success:
        return np.round(res.x).astype(int)
    return None

def test_t2_violation_of_complements(M, fixed_vec, unsup_list, time_limit=3.0):
    """Given fixed_vec with unsupported divisors unsup_list, check if ANY complement violates Phi_{d*}."""
    supp = np.where(fixed_vec > 0.5)[0]
    A_eq = circulant_matrix(M, supp)
    b_eq = np.ones(M, dtype=np.float64)
    lb = np.zeros(M); ub = np.ones(M); lb[0] = 1.0
    rng = np.random.default_rng(999)
    for d_star in unsup_list:
        C = cyclotomic_matrix(M, d_star)
        # Check BOTH individual rows (first 3) and random combinations!
        n_rows = C.shape[0]
        vecs = []
        for r in range(min(3, n_rows)):
            vecs.append(C[r].toarray().ravel())
        for _ in range(3):
            w = rng.choice([-1.0, 0.0, 1.0], size=n_rows)
            if np.all(w == 0): w[0] = 1.0
            vecs.append(np.asarray(w @ C).ravel())
        for v in vecs:
            for sign in [1.0, -1.0]:
                res = opt.milp(c=sign * v, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                               constraints=opt.LinearConstraint(A_eq, b_eq, b_eq),
                               options={'time_limit': time_limit})
                if res.success:
                    comp = np.round(res.x).astype(int)
                    err = float(np.max(np.abs(C @ comp)))
                    if err > 0.5:
                        print(f"  !!! BOOM!! COUNTEREXAMPLE FOUND AT M={M}, d*={d_star}, err={err} !!!", flush=True)
                        return comp, d_star
    return None, None

# Quick check Z_900 first!
print("=== Z_900 UNSUPPORTED DIVISOR CHECK ===", flush=True)
a900, b900 = make_standard_tiling(900, [4, 9, 25])
rng = np.random.default_rng(42)
for d_star in [6, 10, 15, 30]:
    a_u = find_complement_with_div(900, b900, [d_star], time_limit=3.0, obj=rng.uniform(-1, 1, 900))
    if a_u is not None:
        da = get_divisors_of_set(900, a_u)
        print(f"  Z_900 A (S_A=[4,9,25]) with unsup d*={d_star:2d}: FOUND! per={is_periodic(900, a_u)}, sub={in_proper_subgroup(900, a_u)}, #D={len(da)}", flush=True)
        # Check if any complement B' of a_u violates T2!
        comp, dv = test_t2_violation_of_complements(900, a_u, [d_star], time_limit=2.0)
        if comp is None:
            print(f"    -> All tested complements B' of A still satisfy Phi_{d_star} | B'", flush=True)
    else:
        print(f"  Z_900 A with unsup d*={d_star:2d}: NONE", flush=True)

# NOW UNLEASH ON ALL 12 SPLITS OF Z_1800!!
print("\n=== Z_1800 ALL 12 SPLITS: UNSUPPORTED DIVISORS + T2 VIOLATION HUNT ===", flush=True)
M = 1800
pps = get_prime_powers(M)
splits = []
for p2 in [[2], [4], [8]]:
    q2 = [v for v in [2, 4, 8] if v not in p2]
    for p3 in [[3], [9]]:
        q3 = [v for v in [3, 9] if v not in p3]
        for p5 in [[5], [25]]:
            q5 = [v for v in [5, 25] if v not in p5]
            splits.append((sorted(p2 + p3 + p5), sorted(q2 + q3 + q5)))

for idx, (S1, S2) in enumerate(splits):
    a0, b0 = make_standard_tiling(M, S1)
    t2_1 = get_t2_targets(S1)
    t2_2 = get_t2_targets(S2)
    print(f"\n[Split {idx:2d}] S1(|A|=30)={S1} | S2(|B|=60)={S2}", flush=True)
    # First perturb a0 -> b1 -> a1 (non-periodic walk) with random objective
    # AND try BOTH:
    #   (i) find B (complement of a0) with unsupported divisor d* in t2_1
    #   (ii) find A (complement of b0) with unsupported divisor d* in t2_2
    # Wait: test the smaller/medium d* first (fast!) AND top-level d*!
    for label, fixed_v, targets in [("B_unsup_from_S1", a0, t2_1), ("A_unsup_from_S2", b0, t2_2)]:
        found_any = []
        for d_star in targets:
            obj = rng.uniform(-1, 1, M)
            u = find_complement_with_div(M, fixed_v, [d_star], time_limit=2.5, obj=obj)
            if u is not None:
                du = get_divisors_of_set(M, u)
                per = is_periodic(M, u)
                sub = in_proper_subgroup(M, u)
                found_any.append((d_star, per, sub, len(du)))
                # IMMEDIATELY test if ANY complement of u violates Phi_{d*}!!
                comp, dv = test_t2_violation_of_complements(M, u, [d_star], time_limit=2.0)
                if comp is not None:
                    print("SAVE COUNTEREXAMPLE NOW!!", flush=True)
                    np.save(".scratch/cm398_exp/ce_u.npy", u)
                    np.save(".scratch/cm398_exp/ce_comp.npy", comp)
                    raise SystemExit(0)
                # ALSO do 2 alternating steps from u (keeping u's non-standardness!) to check if a shifted u2 breaks T2!
                comp2 = find_complement_with_div(M, u, [], time_limit=2.0, obj=rng.uniform(-1, 1, M))
                if comp2 is not None:
                    u2 = find_complement_with_div(M, comp2, [d_star], time_limit=2.0, obj=rng.uniform(-1, 1, M))
                    if u2 is not None:
                        comp3, dv3 = test_t2_violation_of_complements(M, u2, [d_star], time_limit=2.0)
                        if comp3 is not None:
                            print("SAVE COUNTEREXAMPLE (2-step) NOW!!", flush=True)
                            np.save(".scratch/cm398_exp/ce_u.npy", u2)
                            np.save(".scratch/cm398_exp/ce_comp.npy", comp3)
                            raise SystemExit(0)
        if found_any:
            print(f"  {label}: FOUND unsupported divisors: {found_any}", flush=True)
        else:
            print(f"  {label}: none from standard seed", flush=True)
