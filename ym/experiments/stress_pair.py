"""Free Maxwell control for the two successive Wilson stress readings.

Use rational arithmetic for the six field-strength components and the
closed form separately. Overall field normalization cancels in the ratio.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log

PAIRS = list(combinations(range(4), 2))


def wick(t, s):
    x = (t, s, 0, 0)
    r2 = t*t + s*s

    def reflection(i, j):
        return int(i == j) - Q(2*x[i]*x[j], r2)

    def sign(i):
        return 1 if i == 0 else -1

    total = Q(0)
    for (a, b), (c, d) in product(PAIRS, repeat=2):
        covariance = (reflection(a, c)*reflection(b, d)
                      - reflection(a, d)*reflection(b, c)) / r2**2
        total += sign(a)*sign(c)*covariance**2
    return total / 2


def closed(t, s):
    r2 = t*t + s*s
    return Q(3*r2**2 - 16*t*t*s*s, r2**6)


def contrast(n):
    t = n + 2
    return 2*closed(t, 0) - closed(t, 1) - closed(t, -1)


if __name__ == "__main__":
    for t, s in product(range(1, 25), range(-4, 5)):
        assert wick(t, s) == closed(t, s)
    print("216 exact component checks passed")
    print("    n      t^10 D_n      D_(n+1)/D_n     log(D_n/D_(n+1))")
    for n in (0, 1, 4, 10, 100, 1000, 10000, 100000):
        d = contrast(n)
        ratio = contrast(n+1)/d
        assert 0 < ratio < 1 and d*contrast(n+2) > contrast(n+1)**2
        print(f"{n:6}  {float((n+2)**10*d):12.7f}   {float(ratio):14.10f}   {-log(ratio):18.10f}")
