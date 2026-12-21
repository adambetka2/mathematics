"""
1. Build Szabo's 3-direction fiber-shifted tiling of Z_900 and Z_1800, inspect all divisors & unsupported divisors!
2. For Z_180, Z_900, and ALL 12 splits of Z_1800:
   Start from Szabo-shifted tiles A (which break ALL periodicities & subgroup containments!),
   then search for complements B that have UNSUPPORTED DIVISORS d* (via exact cover + Phi_{d*} | B!),
   and whenever ANY tile with an unsupported divisor d* is found, IMMEDIATELY test whether it has
   a 0-1 complement VIOLATING (T2) at d*!!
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

def crt_map(coords, moduli):
    """Map tuple (c_0, c_1, ...) in prod Z_{m_i} to Z_M."""
    M = 1
    for m in moduli: M *= m
    val = 0
    for c, m in zip(coords, moduli):
        Mi = M // m
        inv = pow(Mi, -1, m)
        val = (val + c * Mi * inv) % M
    return val

# 1. Build Szabo's classic tile in Z_900 = Z_4 x Z_9 x Z_25
mod900 = (4, 9, 25)
B0_pts = [crt_map((i, j, k), mod900) for i in range(2) for j in range(3) for k in range(5)]
A_szabo_coords = []
for i in range(2):
    for j in range(3):
        for k in range(5):
            x0, y0, z0 = 2*i, 3*j, 5*k
            if j == 0 and k == 0:
                x0 = (x0 + 1) % 4 # shift p-fiber L1
            elif i == 0 and k == 1:
                y0 = (y0 + 1) % 9 # shift q-fiber L2
            elif i == 1 and j == 1:
                z0 = (z0 + 1) % 25 # shift r-fiber L3
            A_szabo_coords.append((x0, y0, z0))
A_szabo_pts = [crt_map(c, mod900) for c in A_szabo_coords]
a900 = np.zeros(900, dtype=int); a900[A_szabo_pts] = 1
b900 = np.zeros(900, dtype=int); b900[B0_pts] = 1
conv = np.round(np.fft.ifft(np.fft.fft(a900) * np.fft.fft(b900)).real).astype(int)
assert np.all(conv == 1), "Szabo 900 failed!"
da = get_divisors_of_set(900, a900); db = get_divisors_of_set(900, b900)
pps = get_prime_powers(900)
S_A = [s for s in pps if s in da]; S_B = [s for s in pps if s in db]
print("=== SZABO Z_900 ===")
print(f"  per=({is_periodic(900, a900)}, {is_periodic(900, b900)}), sub=({in_proper_subgroup(900, a900)}, {in_proper_subgroup(900, b900)})")
print(f"  S_A={S_A}, D_A={da}")
print(f"  S_B={S_B}, D_B={db}")
print(f"  unsup_A={[d for d in get_t2_targets(S_B) if d in da]}, unsup_B={[d for d in get_t2_targets(S_A) if d in db]}")

# WAIT A SECOND!! Notice why Szabo's A has NO unsupported divisors (only 4,9,25,36,100,225,900)!
# HOW DOES A TILE IN Z_180 GET AN UNSUPPORTED DIVISOR?!
# Let's CHECK directly in Z_180!
# In Z_180 = Z_4 x Z_9 x Z_5:
# Take S_A = [4, 9, 5] (|A|=30) and S_B = [2, 3] (|B|=6)!
# Wait: for A (|A|=30) to have an UNSUPPORTED DIVISOR d* in get_t2_targets(S_B) = [6],
# we want A + B = Z_180 with Phi_6 | A!!
# Look at B0 = {0,1} x {0,1,2} x {0} in Z_4 x Z_9 x Z_5!
# Wait: for A to tile with B0, A = union over k=0..4 of A_k (where each A_k tiles Z_4 x Z_9 with {0,1} x {0,1,2})!
# Can we choose the 5 slices A_0..A_4 so that Phi_6(x) | A(x)??
# CHECK WITH 1-LINE MILP RIGHT NOW!!
def circulant_matrix(M, supp):
    mat = lil_matrix((M, M), dtype=np.float64)
    for b in supp:
        for i in range(M):
            mat[(i + b) % M, i] = 1.0
    return mat.tocsc()

def find_complement_with_div(M, fixed_vec, d_req_list, time_limit=5.0, obj=None):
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

print("\n=== SEARCHING FOR UNSUPPORTED DIVISOR d*=6 OF A (|A|=30) IN Z_180 ===")
mod180 = (4, 9, 5)
B180_pts = [crt_map((i, j, 0), mod180) for i in range(2) for j in range(3)]
b180 = np.zeros(180, dtype=int); b180[B180_pts] = 1
a180_unsup = find_complement_with_div(180, b180, [6], time_limit=5.0)
if a180_unsup is not None:
    da = get_divisors_of_set(180, a180_unsup)
    print(f"  FOUND A in Z_180 with unsupported d*=6! D_A={da}, per={is_periodic(180, a180_unsup)}, sub={in_proper_subgroup(180, a180_unsup)}")
    # Wait: does A have ANY complement B' with Phi_6 \nmid B'?! (Should be IMPOSSIBLE in Z_180!)
    # Check!
    supp_a = np.where(a180_unsup > 0.5)[0]
    A_eq = circulant_matrix(180, supp_a); b_eq = np.ones(180)
    C6 = cyclotomic_matrix(180, 6)
    res_check = opt.milp(c=np.asarray(C6[0]).ravel(), integrality=np.ones(180),
                         bounds=opt.Bounds(np.array([1.0]+[0.0]*179), np.ones(180)),
                         constraints=opt.LinearConstraint(A_eq, b_eq, b_eq), options={'time_limit': 5.0})
    print(f"  Max C6[0]@B' over complements of A: {-res_check.fun if res_check.success else res_check.message}")
else:
    print("  NO complement A of standard B_180 has Phi_6 | A! (Because B_180 is in 5*Z_180 -> Wait: let's check!)")

# WAIT A SECOND!! Try B_180 = NON-SUBGROUP-CONTAINED B (e.g. shifted along Z_5!)
# In Z_4 x Z_9 x Z_5: A0 = {0,2} x {0,3,6} x {0,1,2,3,4} (size 30, periodic in all 3!),
# ANY B picking 1 element from each coset of {0,2} x {0,3,6} x Z_5? No, B has size 6, A0 is Z_5-periodic!
# So ANY B whose projection to Z_4 x Z_9 is {0,1} x {0,1,2} (with ARBITRARY Z_5 coordinates!) tiles with A0!!
print("\n=== SEARCHING FOR UNSUPPORTED DIVISORS OF A IN Z_900 (d* in {6,10,15,30}) ===")
for d_star in [6, 10, 15, 30]:
    a_u = find_complement_with_div(900, b900, [d_star], time_limit=5.0)
    print(f"  Z_900 (fixed standard B0, S_B=[2,3,5]), A with unsup d*={d_star:2d}: {'FOUND!!' if a_u is not None else 'NONE'}")
    if a_u is not None:
        da = get_divisors_of_set(900, a_u)
        print(f"    per={is_periodic(900, a_u)}, sub={in_proper_subgroup(900, a_u)}, D_A={da}")
