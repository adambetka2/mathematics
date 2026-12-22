from fractions import Fraction as Q
from math import prod

import sympy as sp


def airy(x, initial=0, derivative=False):
    assert abs(x) <= 5
    k, t, s = initial, Q(1), Q(0)
    for _ in range(25):
        s += (k * x ** (k - 1) if derivative else x**k) * t
        k += 3
        t /= k * (k - 1)
    first = t * (k * 5 ** (k - 1) if derivative else 5**k)
    assert first < Q(1, 10**20) and Q(125, k * (k + 2)) < Q(1, 30)
    return s - 2 * first, s + 2 * first


def coefficients():
    lo, hi = Q(72901, 100000), Q(72902, 100000)
    assert airy(Q(5), 1, True)[0] > 0 and airy(Q(5), 1)[0] > 0
    assert airy(Q(5), 0, True)[0] > lo * airy(Q(5), 1, True)[1]
    assert airy(Q(5), 0)[1] < hi * airy(Q(5), 1)[0]
    a, b = Q(2338, 1000), Q(40879, 10000)

    def bounds(t):
        values = [f - g * r for f in airy(-t) for g in airy(-t, 1) for r in (lo, hi)]
        return min(values), max(values)

    assert bounds(a)[0] > Q(21, 100000) and bounds(b)[1] < -Q(11, 100000)
    assert (a - 1) ** 2 * a < 3**2 and (b - a) ** 2 * b < 4 * 3**2
    r = sp.Symbol("r", positive=True)
    t = 2 / r - sp.Rational(2, 3) * r / (1 + r / 5)
    lower = sp.cancel(
        (1 + r / 5) ** 2 * (-t.diff(r) - t**2 + 2 / r**2 + r - sp.Rational(10, 3)) / r
    )
    assert sp.discriminant(lower, r) < 0 and lower.subs(r, 0) > 0
    x = sp.symbols("x:9")
    X = sp.Matrix(3, 3, x)
    w = sum(
        X[:, i].cross(X[:, j]).dot(X[:, i].cross(X[:, j]))
        for i in range(3)
        for j in range(i)
    )
    s = sum(t * t for t in x)
    p = sp.Poly(320 + 32 * s + s * s - 9 * w, *x)
    w, s = sp.Poly(w, *x), sp.Poly(s, *x)
    num = sum(t * p.diff(t) - p.diff((t, 2)) for t in x)

    def wick(poly):
        return sum(
            c * prod(prod(range(1, k, 2)) for k in powers)
            for powers, c in poly.terms()
            if all(k % 2 == 0 for k in powers)
        )

    norm, magnetic = wick(p * p), wick(w * p * p)
    kinetic = wick(p * num + (sp.Rational(9, 2) - s * sp.Rational(1, 4)) * p * p)
    omega = sp.Rational(4, 3)
    upper = (kinetic * omega + magnetic / (8 * omega**2)) / norm
    assert upper == sp.Rational(81855873, 19827520)
    gap = min(2 * a + b, a + Q(20, 3)) / 2 - Q(81855873, 19827520)
    assert gap > Q(2535, 10000)
    print(
        f"Matrix comparison after Airy, angular and Wick checks: gap > {gap} > 0.2535"
    )


def powers():
    N, h = sp.symbols("N h", positive=True)
    R = h ** sp.Rational(1, 6)
    D = h ** sp.Rational(4, 3) / N
    root = sp.sqrt
    rho = R / N**5
    groups = {
        "near flat versus patch size": (
            (N**2 * root(N**3 * h) + N * (N**3 * h) ** sp.Rational(1, 4)) / rho,
            1,
        ),
        "product IMS versus exterior margin": (
            h**2 * N**3 / rho**2 / (h * R / N ** sp.Rational(3, 2)),
            1,
        ),
        "tube injectivity": (N ** sp.Rational(5, 2) * R, 1),
        "density change": (h**2 * N**10 / R**3 / D, 2),
        "slow form": (N**4 * R**2 + R**3, 2),
        "relative fast error versus excess": (
            N**4 * (N**2 * R + N**4 * R**2 + R**3),
            1,
        ),
        "Gaussian diagonal": ((h**2 * N**11 + h * N**3 * R**3) / D, 2),
        "Gaussian mixed absorption": (
            N**4 * (h * N**5 + (N**4 * R**2 + R**3) * root(h * N**3)) ** 2 / D,
            2,
        ),
        "quadratic slow remainder": (
            (h * N**7 + N**4 * h * N**6) * R / (h / N ** sp.Rational(3, 2)),
            2,
        ),
        "inner IMS and cutoffs": (h**2 / R**2 / D, 2),
        "slow lost norm": (root(N) * h ** sp.Rational(1, 3) / R, 2),
        "fast lost norm": (h * N**4 / R**2, 2),
        "slow versus exterior": (D / (h * R / N ** sp.Rational(3, 2)), 1),
        "loop errors in mean square": (N**5 * h ** sp.Rational(1, 3), 1),
    }
    eps = N**7 * h ** sp.Rational(1, 12)
    A = eps ** (-sp.Rational(2, 3))
    d0 = N ** sp.Rational(11, 2) * h ** sp.Rational(2, 3) * A**2
    d1 = d0 / h ** sp.Rational(1, 3)
    groups.update(
        {
            "inner projection norm": (root(root(N) * R), 1),
            "log chart": (N**2 * h ** sp.Rational(1, 3) * A, 1),
            "Jacobian and Gaussian log ratio": (
                N**3 * d1 + (d0 * root(h) * N**2 + d0**2) / h,
                sp.Rational(2, 3),
            ),
            "correction cutoff and slow tail": (
                N**4 * h ** sp.Rational(1, 3) + 1 / A,
                sp.Rational(2, 3),
            ),
        }
    )
    count = 0
    for name, (budget, k) in groups.items():
        terms = sp.Add.make_args(sp.expand(budget))
        for term in terms:
            p, q = term.as_powers_dict()[N], term.as_powers_dict()[h]
            assert 12 * q >= k and p - 84 * q <= 0, (name, p, q, k)
            count += 1
    print(
        f"{count} monomials in {len(groups)} error comparisons satisfy the stated powers of epsilon."
    )


if __name__ == "__main__":
    coefficients()
    powers()
