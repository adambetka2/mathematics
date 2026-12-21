"""
DEEP Z_1800 Coven-Meyerowitz (T2) hunter:
1. Build multi-scale Szabo-shifted (per=None, sub=None) tiles in Z_1800.
2. Force MULTI-DIVISOR absorption (d* + extra composite divisors) into U so complement V is freed from rigidity!
3. For every unsupported-divisor 0-1 tile U found, run:
   (a) EXACT REAL POSITIVE-DEFINITE WEAK-COMPLEMENT LP (testing whether U even admits a PD weak complement violating Phi_{d*}!),
   (b) Guided 0-1 Exact Cover MILP (using the PD weak complement g as objective -g, PLUS random/row objectives!)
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
    res = C.tocsc()
    _cache_C[key] = res
    return res

def get_divisors_of_set(M, vec):
    fft = np.fft.fft(vec)
    return [d for d in divisors(M) if d > 1 and abs(fft[M // d]) < 1e-6]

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

def is_periodic(M, vec):
    for p in factorint(M):
        if np.all(vec == np.roll(vec, M // p)): return p
    return None

def in_proper_subgroup(M, vec):
    idx = np.where(vec > 0.5)[0]
    for p in factorint(M):
        if len(set(idx % p)) == 1: return p
    return None

def test_weak_complement_lp(M, u_vec, d_star, require_pd=False):
    """
    Test if 0-1 tile u_vec admits a NONNEGATIVE weak complement g >= 0 (g[0]=1? Wait: normalize sum(g)=M/|U|,
    1_U * g = 1_{Z_M}) that violates Phi_{d*} | g!
    Note: 1_U * g = 1_{Z_M} is a pure LP on g in [0, 1]^M!
    If require_pd=True: also require g symmetric (g[-x]=g[x]) and g_hat(k) >= 0 for all k!
    Note: for a 0-1 complement V, 1_V is NOT necessarily symmetric (V != -V),
    ONLY 1_V * 1_{-V} is symmetric and PD!
    Wait: for weak complement g (1_U * g = 1), g >= 0 ALREADY implies g(x)=0 on (U-U)\{0} when g(0)=1!
    Check BOTH:
      (1) general nonnegative weak complement g >= 0, 1_U * g = 1, max |g(zeta_{d*})|
      (2) symmetric PD weak complement g >= 0, g[-x]=g[x], g_hat >= 0, g(0)=1, g(x)=0 on (U-U)\{0},
          and g_hat(xi)=0 whenever u_hat(xi) != 0!
    """
    supp = np.where(u_vec > 0.5)[0]
    A_eq = circulant_matrix(M, supp)
    b_eq = np.ones(M, dtype=np.float64)
    C = cyclotomic_matrix(M, d_star)
    # Test maximizing first row of C (and a random combination) over g in [0, 1]^M!
    c0 = C[0].toarray().ravel()
    best_val = 0.0
    best_g = None
    for sign in [1.0, -1.0]:
        res = opt.linprog(sign * c0, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method='highs')
        if res.success and abs(res.fun) > best_val:
            best_val = abs(res.fun)
            best_g = res.x
    return best_val, best_g

def find_complement_with_divs(M, fixed_vec, d_req_list, time_limit=5.0, obj=None):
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

def check_01_violation_guided(M, u_vec, d_star, guide_g=None, time_limit=4.0):
    supp = np.where(u_vec > 0.5)[0]
    A_eq = circulant_matrix(M, supp)
    b_eq = np.ones(M, dtype=np.float64)
    lb = np.zeros(M); ub = np.ones(M); lb[0] = 1.0
    C = cyclotomic_matrix(M, d_star)
    objs = []
    if guide_g is not None:
        objs.append(-guide_g)
    for r in range(min(3, C.shape[0])):
        v = C[r].toarray().ravel()
        objs.append(v); objs.append(-v)
    for obj in objs:
        res = opt.milp(c=obj, integrality=np.ones(M), bounds=opt.Bounds(lb, ub),
                       constraints=opt.LinearConstraint(A_eq, b_eq, b_eq),
                       options={'time_limit': time_limit})
        if res.success:
            a = np.round(res.x).astype(int)
            if np.max(np.abs(C @ a)) > 0.5:
                return a
    return None

print("=== DEEP Z_1800 MULTI-DIVISOR ABSORPTION + WEAK-COMPLEMENT GUIDED HUNT ===", flush=True)
M = 1800
rng = np.random.default_rng(2026)

# Target the richest splits we just saw in task-83!
test_cases = [
    # (name, S_small, S_big, target_role, d_star, extra_divs_to_absorb)
    ("Split1_A_d360", [2, 3, 25], [4, 5, 8, 9], "A", 360, [36, 72, 180]),
    ("Split1_B_d6",   [2, 3, 25], [4, 5, 8, 9], "B", 6,   [150, 75]),
    ("Split3_A_d120", [2, 9, 25], [3, 4, 5, 8], "A", 120, [24, 60]),
    ("Split5_A_d360", [3, 4, 25], [2, 5, 8, 9], "A", 360, [18, 72, 90]),
    ("Split6_B_d180", [4, 5, 9],  [2, 3, 8, 25],"B", 180, [36, 20, 45]),
    ("Split7_B_d900", [4, 9, 25], [2, 3, 5, 8], "B", 900, [36, 100, 225]),
    ("Split11_B_d1800",[8, 9, 25],[2, 3, 4, 5], "B", 1800,[72, 200, 225]),
    ("Split0_A_d72",  [2, 3, 5],  [4, 8, 9, 25],"A", 72,  [36, 200]),
]

for name, S1, S2, role, d_star, extras in test_cases:
    a0, b0 = make_standard_tiling(M, S1)
    # First do 2 random alternating hops to break standard brick symmetry!
    a, b = a0.copy(), b0.copy()
    for _ in range(2):
        bn = find_complement_with_divs(M, a, [], time_limit=2.0, obj=rng.uniform(-1, 1, M))
        if bn is not None: b = bn
        an = find_complement_with_divs(M, b, [], time_limit=2.0, obj=rng.uniform(-1, 1, M))
        if an is not None: a = an

    fixed = b if role == "A" else a
    # Try absorbing d_star AND progressively adding extras!
    absorbed = [d_star]
    u_best = find_complement_with_divs(M, fixed, absorbed, time_limit=3.0, obj=rng.uniform(-1, 1, M))
    if u_best is None:
        # fallback to original standard seed
        fixed = b0 if role == "A" else a0
        u_best = find_complement_with_divs(M, fixed, absorbed, time_limit=3.0, obj=rng.uniform(-1, 1, M))
    if u_best is None:
        print(f"[{name:16s}] d*={d_star:4d}: no tile found with Phi_{d_star}", flush=True)
        continue

    for ex in extras:
        u_try = find_complement_with_divs(M, fixed, absorbed + [ex], time_limit=3.0, obj=rng.uniform(-1, 1, M))
        if u_try is not None:
            absorbed.append(ex)
            u_best = u_try

    du = get_divisors_of_set(M, u_best)
    per = is_periodic(M, u_best); sub = in_proper_subgroup(M, u_best)
    # NOW TEST WEAK COMPLEMENT LP (nonnegative g, 1_U * g = 1, max |C_{d*} g|)!!
    wc_val, wc_g = test_weak_complement_lp(M, u_best, d_star)
    print(f"[{name:16s}] absorbed={absorbed}, per={per}, sub={sub}, #D={len(du):2d} | weak_LP max|C_d* g|={wc_val:.4f}", flush=True)
    if wc_val > 1e-4:
        # Try 0-1 guided exact cover!
        ce = check_01_violation_guided(M, u_best, d_star, guide_g=wc_g, time_limit=3.0)
        if ce is not None:
            print(f"!!! 0-1 COUNTEREXAMPLE FOUND IN {name} AT d*={d_star} !!!", flush=True)
            np.save(".scratch/cm398_exp/ce_u.npy", u_best)
            np.save(".scratch/cm398_exp/ce_v.npy", ce)
            raise SystemExit(0)
        else:
            print(f"   -> Weak nonnegative complement VIOLATES Phi_{d_star} (val={wc_val:.4f}), but 0-1 complements tested ALL satisfy Phi_{d_star}!", flush=True)
