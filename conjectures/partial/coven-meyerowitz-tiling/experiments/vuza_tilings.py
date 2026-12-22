import time, math, itertools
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
        if np.all(vec == np.roll(vec, M // p)):
            return p
    return None

def in_proper_subgroup(M, vec):
    idx = np.where(vec > 0.5)[0]
    for p in factorint(M):
        if len(set(idx % p)) == 1:
            return p
    return None

def vuza_tiling(p1, n1, p2, n2, n3):
    pass


def check_vuza_72():
    M = 72
    pass

def make_vuza(p1, n1, p2, n2, n3):
    assert math.gcd(p1 * n1, p2 * n2) == 1
    M = p1 * p2 * n1 * n2 * n3
    m1 = M // (p1 * n1)
    m2 = M // (p2 * n2)
    P1 = [(k * n1 * m1) % M for k in range(p1)]
    Q1 = [(k * m1) % M for k in range(n1)]
    P2 = [(k * n2 * m2) % M for k in range(p2)]
    Q2 = [(k * m2) % M for k in range(n2)]
    A_pts = [(q1 + q2) % M for q1 in Q1 for q2 in Q2]
    B_pts = []
    for j, s2 in enumerate(P2):
        shift = m1 if j == 0 else 0
        for s1 in P1:
            B_pts.append((s1 + s2 + shift + 0) % M)
    for i, s1 in enumerate(P1):
        shift = m2 if i == 0 else 0
        for s2 in P2:
            B_pts.append((s1 + s2 + shift + 1) % M)
    for u in range(2, n3):
        for s1 in P1:
            for s2 in P2:
                B_pts.append((s1 + s2 + u) % M)
    a = np.zeros(M, dtype=int); a[A_pts] = 1
    b = np.zeros(M, dtype=int); b[B_pts] = 1
    conv = np.round(np.fft.ifft(np.fft.fft(a) * np.fft.fft(b)).real).astype(int)
    assert np.all(conv == 1), f"Vuza failed! min={conv.min()}, max={conv.max()}"
    return M, a, b

print("=== CHECKING VUZA APERIODIC TILINGS & UNSUPPORTED DIVISORS ===")
for params in [
    (2, 2, 3, 3, 2),
    (2, 2, 3, 3, 5),
    (2, 2, 3, 5, 2),
    (2, 2, 3, 3, 25),
    (2, 2, 3, 5, 15),
    (2, 2, 5, 5, 9),
    (2, 4, 3, 3, 25),
    (4, 2, 3, 3, 25),
    (2, 2, 3, 3, 50),
    (2, 2, 3, 5, 30),
    (2, 2, 3, 25, 6),
    (2, 4, 5, 5, 9),
    (2, 3, 5, 5, 12),
    (3, 2, 5, 5, 12),
    (2, 9, 5, 5, 4),
    (3, 3, 5, 5, 8),
]:
    M, a, b = make_vuza(*params)
    pps = get_prime_powers(M)
    da = get_divisors_of_set(M, a)
    db = get_divisors_of_set(M, b)
    S_A = [s for s in pps if s in da]
    S_B = [s for s in pps if s in db]
    t2_A = get_t2_targets(S_A)
    t2_B = get_t2_targets(S_B)
    unsup_A = [d for d in t2_B if d in da]
    unsup_B = [d for d in t2_A if d in db]
    per_a = is_periodic(M, a); per_b = is_periodic(M, b)
    sub_a = in_proper_subgroup(M, a); sub_b = in_proper_subgroup(M, b)
    print(f"M={M:4d} params={str(params):18s} |A|={a.sum():3d} |B|={b.sum():3d} per=({per_a},{per_b}) sub=({sub_a},{sub_b})")
    print(f"       S_A={S_A}, unsup_B={unsup_B}")
    print(f"       S_B={S_B}, unsup_A={unsup_A}")
