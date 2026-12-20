"""Exact coefficient checks for the two-link SU(2) estimate.

Run as uv run python -B ym/experiments/shifted_curvature.py. NumPy object arrays
contain only Python integers. The check on the whole parameter rectangle
uses the convexity of the circular cone.
See ../notes/wightman/shift-curvature.md for the argument.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial as fac, lcm

import numpy as np


class Polynomial(dict):
    """Sparse rational polynomials in X, Y, Z, p."""

    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__(value)
        elif value:
            super().__init__({(0, 0, 0, 0): F(value)})
        else:
            super().__init__()

    def __add__(self, other):
        s = Polynomial(self)
        for k, v in Polynomial(other).items():
            s[k] = s.get(k, 0) + v
        return s

    __radd__ = __add__

    def __mul__(self, other):
        s = defaultdict(int)
        if not isinstance(other, dict):
            return Polynomial({k: v*other for k, v in self.items()})
        for i, a in self.items():
            for j, b in other.items():
                s[tuple(x+y for x, y in zip(i, j))] += a*b
        return Polynomial(s)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def diff(self, pos):
        s = {}
        for k, v in self.items():
            if k[pos]:
                t = list(k)
                t[pos] -= 1
                s[tuple(t)] = v*k[pos]
        return Polynomial(s)


X, Y, Z, p = [Polynomial({tuple(int(i == j) for i in range(4)): F(1)})
               for j in range(4)]


def pair_series():
    # Keep total external degree 2*(i+j+k) <= 26 and p-degree <= 9.
    s = {}
    for k in range(10):
        for d in range((9-k)//2 + 1):
            for i in range(14-k):
                for j in range(14-k-i):
                    n = i+j+k
                    s[i, j, k, k+2*d] = F(
                        fac(1+n+d), fac(1+n)*4**(n+d)*fac(i)*fac(j)*fac(k)*
                        fac(d)*fac(1+i+k+d)*fac(1+j+k+d))
    return Polynomial(s)


D = pair_series()
Dx, Dy, Dz = (D.diff(i) for i in range(3))
P, S = 4*Dx.diff(1), Dz.diff(2)
C, E = 2*Dx.diff(2), 2*Dy.diff(2)
T = C*X + E*Y + (P+S)*Z
R = T + 4*Dz
half = F(1, 2)
chi = 2*(X+Y)
LD = (half*(X+Y) + p*p)*D + p*(2*Z*(Dx+Dy) + (X+Y)*Dz)
err = F(1, 100000)


def cone(name):
    """Triples (B,U,V), checking B >= sqrt(U^2+(XY-Z^2)V^2)."""
    if name == "product":
        return F(36, 100)*D - err, R, P-S
    if name == "derivatives":
        # X >= Y, so check both partial derivatives.
        return C+E, C-E, Polynomial()
    if name == "adjacent":
        a, b0, m, l0 = F(113, 100), F(190, 1000), F(115, 1000), F(27, 10)
        U, V = R - F(26, 100)*p*D, P-S
    elif name == "opposite":
        a, b0, m, l0 = F(1), F(201, 1000), F(14, 100), F(3)
        U, V = T, P+S
    else:
        raise ValueError(name)
    l = b0 + F(15, 1000)*chi
    s = F(145, 1000)
    A, B = l+3*(1-s)-a, l+6-a
    # Upper tangent bounds to the two variance terms multiplied by D.
    u = 4 + l0/6
    v = 16 + F(13, 10)*l0
    variance = (1-1/u - F(49, 40000)*chi)*D + (LD-l0*D)*(1/(6*u*u))
    projection = (l0/v - F(67, 40000)*chi)*D + (LD-l0*D)*(16/(v*v))
    Ynum = A*variance + (B-A)*projection*(2/(1-s))
    H = (a*l-m*m)*A*B*D - (a-l)*Ynum
    I = (a+l-2*m)*A*B
    return H-err, I*U, I*V


def param(polys):
    """X=25x/4, Y=Xr^2, Z=Xrt, p=h/2. Last entry also times Xr."""
    terms = defaultdict(int)
    for i, poly in enumerate(polys):
        for (u, v, w, k), coeff in poly.items():
            if coeff:
                f = int(i == 2)
                n = u+v+w+f
                terms[i, n, 2*v+w+f, w, k] += coeff*F(25, 4)**n/2**k
    den = 1
    for v in terms.values():
        den = lcm(den, v.denominator)
    shape = [max(j[i] for j in terms)+1 for i in range(5)]
    shape[0] = 3
    out = np.zeros(shape, dtype=object)
    for k, v in terms.items():
        out[k] = v.numerator*(den//v.denominator)
    return out


def mat_power(n):
    """Power coefficients to Bernstein for degree n with a common factor."""
    d = lcm(*(comb(n, i) for i in range(n+1)))
    return np.array([[comb(i, k)*(d//comb(n, k)) if i >= k else 0
                      for i in range(n+1)] for k in range(n+1)], dtype=object)


def change(t, axis, m):
    return np.moveaxis(np.moveaxis(t, axis, -1) @ m, -1, axis)


def angle(t, sign):
    """t=sign*(1-u^2)/(1+u^2), sin=2u/(1+u^2), u in [0,1]."""
    n = t.shape[3]
    mats = [np.zeros((n, 2*n+1), dtype=object) for _ in range(2)]
    for f, m in enumerate(mats):
        for k in range(n):
            for a in range(k+1):
                for b in range(n-k-f+1):
                    m[k, 2*(a+b)+f] += (2**f * sign**k * (-1)**a * comb(k, a)
                                             * comb(n-k-f, b))
    return np.concatenate([change(t[:2], 3, mats[0]), change(t[2:], 3, mats[1])])


def step(x, m):
    return tuple(a+((m > 0) - (m < 0))*(abs(m) == j+1)
                 for j, a in enumerate(x))


def link(x, v):
    return (x, v) if v > 0 else (step(x, v), -v)


def faces(e):
    x, j = e
    return {frozenset((e, link(step(x, v), j), link(x, v), link(step(x, j), v)))
            for v in DIRECTIONS if abs(v) != j}


DIRECTIONS = (1, -1, 2, -2, 3, -3, 4, -4)


def incidence():
    from collections import Counter
    origin = (0,)*4
    i = link(origin, 1)
    first = set.union(*(set(s) for s in faces(i)))
    count = Counter()
    seen = set()
    for v in DIRECTIONS[2:]:
        for x, k in [(step(origin, v), 1), (origin, v), (step(origin, 1), v)]:
            neighbor = link(x, k)
            seen.add(neighbor)
            spokes = {}
            for m in DIRECTIONS:
                if abs(m) == abs(k):
                    continue
                r = link(step(x, m), k)
                q = link(step(x, k), m)
                p = frozenset((neighbor, r, q, link(x, m)))
                assert p in faces(neighbor)
                if i in p:
                    continue
                assert not {r, q} & first
                spokes[m] = (r, q)
                count.update((r, q))
            assert len(spokes) == 5
            for m, (r, q) in spokes.items():
                for n, (s, u) in spokes.items():
                    if n == m:
                        continue
                    assert len({r, q, s, u}) == 4
                    for a, b in ((r, s), (r, u), (q, s)):
                        assert not faces(a) & faces(b)
                    assert len(faces(r) & faces(q)) == len(faces(s) & faces(u)) == 1
                    assert len(faces(q) & faces(u)) <= 1
    assert seen == first - {i} and len(seen) == 18
    assert Counter(count.values()) == {1: 36, 2: 36, 3: 24}
    print("spoke incidence and four-variable interaction graph passed")


def constants():
    # Bound t >= 0 by truncating the exponential and a geometric tail.
    def upper(t, deg=30):
        return (sum(t**k/fac(k) for k in range(deg)) +
                t**deg/fac(deg)/(1-t/deg))
    assert upper(F(5)) < 149 and upper(half) < F(33, 20)
    a = F(33, 20)*5**26/fac(26)/(1-F(5, 27))
    b = 149*half**10/fac(10)/(1-F(1, 22))
    assert a+b < F(1, 19_000_000)
    assert (20+20*F(113, 100))*(a+b) < err
    assert F(1, 4+9/(6+9/(8+F(9, 10)))) > F(189, 1000)
    assert F(3, 4+9/(6+9/(8+9/(10+F(9, 12))))) < F(568, 1000)
    for w in [F(0), F(9)]:
        assert 8*(6+w/8) + w - F(13, 10)*(6+w/8)**2 > 0
    assert F(189, 1000)**2/(6+F(9, 8)) >= F(49, 10000)
    assert F(189, 1000)**3 >= F(67, 10000)
    assert F(1, 48) < F(145, 1000)**2
    assert F(1, 4) / (1-F(1, 48)) * half**2 / F(5, 2) <= F(16, 100)**2
    assert F(84, 100)*F(36, 100)**2 + F(16, 100)*F(568, 1000)**2 < F(161, 1000)
    assert F(1, 4) + F(3, 4)*(1-4*F(189, 1000))**2 < F(3, 10)
    assert F(3, 10) < (F(1, 5)-F(161, 1000))*(10-F(4, 5))
    assert 5*24*half*F(15, 1000) <= 1
    assert 3-6*half*(F(581, 1000)+3*F(15, 1000)*9) == F(42, 1000)
    def ch(t):
        return (upper(t)+1/sum(t**i/fac(i) for i in range(30)))/2
    t = F(11, 100)
    assert ch(2*t)-1+2*(ch(t)-1) < F(4, 100)
    assert 6*(ch(t)-1)+F(26, 100)*(upper(t)-1)**2 < F(4, 100)
    print("Taylor, tilt, shell, gauge and time-weight constants passed")


def verify(name):
    a = param(cone(name))
    for j in [1, 2, 4]:
        a = change(a, j, mat_power(a.shape[j]-1))
    for sign in [1, -1]:
        t = angle(a, sign)
        t = change(t, 3, mat_power(t.shape[3]-1))
        x, y, z = t
        assert t.dtype == object and all(type(i) is int for i in t.flat)
        assert np.all(x >= 0) and np.all(x*x >= y*y + z*z)
        print(f"{name:12}  sign {sign:+d}  {x.size:9} cone coefficients", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    constants()
    incidence()
    for test in ("derivatives", "product", "adjacent", "opposite"):
        verify(test)
