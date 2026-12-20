"""Integer certificate for the SU(2) shape sign in shift-toron-sign.md.

No transcendental evaluations. Distance rounding is outwards. Constants
for 3.14159 < pi < 3.14160 and for the sums outside two finite cubes are
checked as well. A failed assertion invalidates the certificate.
"""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt

P0 = 314159
P1 = 314160
B = 100000
S = 10**15
D = 512
K = 24
ROOT = 10**9
CUBE = [p for p in product(range(-2, 3), repeat=3) if any(p)]


def ceildiv(x, y):
    return -((-x) // y)


def pi_check():
    # Machin's identity with the alternating-series bracket on arctan.
    def atan(k, n):
        return sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n))
    assert F(P0, B) < 16*atan(5, 6) - 4*atan(239, 5)
    assert 16*atan(5, 7) - 4*atan(239, 4) < F(P1, B)


def low(num, den):
    # floor through the lower bound (1-x/2^K)^(2^K).
    d = den << K
    assert 0 <= num < d
    q = S - ceildiv(S*num, d)
    for _ in range(K):
        q = q*q // S
    return q


def high(num, den):
    # ceiling through the upper bound (1+x/2^K)^(-2^K).
    d = den << K
    assert num >= 0
    q = ceildiv(S*d, d+num)
    for _ in range(K):
        q = ceildiv(q*q, S)
    return q


def A(q):
    assert 0 <= q < S
    return F(q*S, (S-q)**2)


def constants():
    pi_check()
    # K beyond the cube of radius 2 in max norm.
    # The ratio of shell bounds is at most (4/3)^2 exp(-2 pi).
    a = high(5*P0, B)
    v = high(2*P0, B)
    assert F(16*v, 9*S) <= F(1, 200)
    assert 4*(24*9+2)*A(a)*F(200, 199) < F(1, 6000)
    # H beyond the cube of radius 3. At most 13 m^2 terms with
    # positive first index, times m^2 times A(exp(-(2m-1)pi)).
    assert F(625*v, 256*S) <= F(1, 200)
    total = 13*4**4*A(high(7*P0, B))*F(200, 199)
    den = 0
    for i, j, k in product(range(1, 4), range(-3, 4), range(-3, 4)):
        n = isqrt((i*i+j*j+k*k)*ROOT*ROOT)
        q = low(2*(n+1)*P1, ROOT*B)
        if i == 1:
            den += F(q, S)
        total += i*i*((A(high((2*n-ROOT)*P0, ROOT*B))
                       + A(high((2*n+ROOT)*P0, ROOT*B)))/2 - A(q))
    z = high(P0, B)
    cosh_minus_one = F((S-z)**2, 2*S*z)
    assert total < F(11, 10)*cosh_minus_one*den
    print("Machin, shell tails and H(t) <= (11/10)(cosh(t)-1) verified")


@cache
def q_upper(n):
    return high(P0*isqrt(n*ROOT*ROOT), B*D*ROOT)


@cache
def cost(n):
    q = q_upper(n)
    assert 0 <= q < S
    return ceildiv(4*q*S*S, (S-q)**2)


@cache
def growth(k):
    q = low(P1*k, B*D)
    assert q > 0
    return ceildiv((S-q)**2, 2*q)


def excess_bound(a, b):
    # Upper bound on K over x_i/pi in [a_i/D,b_i/D].
    ds = [[max(0, 2*r*D+l, -2*r*D-u)**2 for r in (-2, -1, 0, 1, 2)]
          for l, u in zip(a, b)]
    f, g, h = ds
    return ceildiv(S, 6000) + sum(cost(f[i+2]+g[j+2]+h[k+2]) for i, j, k in CUBE)


def check_box(a, step):
    b = tuple(i+step for i in a)
    k = excess_bound(a, b)
    # If |x| <= 1 the elementary quadratic bounds apply.
    if P1**2*sum(i*i for i in b) <= (B*D)**2 and 5*k <= S:
        return True
    q = q_upper(sum(i*i for i in a))
    h = ceildiv(2*q*S*S, S*S+q*q)
    m = min(h+ceildiv(k, 2), S-(S-h)*S//(S+2*k))
    growth_sum = sum(growth(i) for i in b)
    return m*(30*S+11*growth_sum) < 30*S*S


def check():
    constants()
    pending = {(0, 0, 0)}
    step = D
    while pending:
        children = set()
        for a in pending:
            if check_box(a, step):
                continue
            assert step >= 2, a
            for offsets in product((0, step//2), repeat=3):
                children.add(tuple(sorted(x+y for x, y in zip(a, offsets))))
        print(f"side pi/{D//step}, {len(pending)} boxes, {len(children)} children modulo permutations")
        pending = children
        step //= 2
    print("All boxes verified by integer inequalities")


if __name__ == "__main__":
    check()

