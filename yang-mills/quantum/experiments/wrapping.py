from fractions import Fraction as Q
from itertools import product
from math import (acos, asin, asinh, atan, cos, cosh, exp, expm1, isclose, log,
                  log1p, pi, sin, sqrt, tanh)


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def power(a, n):
    if n == 1:
        return a
    half = power(a, n // 2)
    square = mul(half, half)
    return mul(square, a) if n % 2 else square


def tr_prod(a, b):
    return sum(x * y for row, col in zip(a, zip(*b))
               for x, y in zip(row, col))


def signed_test():
    states = list(product(range(2), repeat=2))

    def seam(z, derivative=False):
        def entry(left, right):
            direct = sum(x != y for x, y in zip(left, right))
            crossed = sum(x != y for x, y in zip(left, reversed(right)))
            exponent = 5 * ((1 - z) * direct + z * crossed)
            assert exponent.denominator == 1
            weight = Q(1, 2 ** int(exponent))
            return weight * Q(direct - crossed, 2) if derivative else weight

        return [[entry(x, y) for y in states] for x in states]

    a = power(seam(Q(0)), 12)

    def mixed(z, r):
        b, db = (mul(a, seam(z, deriv)) for deriv in (False, True))
        c, dc = (mul(a, seam(r, deriv)) for deriv in (False, True))
        value = tr_prod(b, c)
        return (tr_prod(db, dc) / value
                - tr_prod(db, c) * tr_prod(b, dc) / value**2)

    off = mixed(Q(1, 10), Q(9, 10))
    diag = mixed(Q(1, 10), Q(1, 10))
    assert Q(-21, 1000) < off < Q(-20, 1000)
    assert Q(91, 1000) < diag < Q(93, 1000)
    print(f"Replica mixed derivative in score units: off {float(off):.9f}, "
          f"diagonal {float(diag):.9f}")


def angular_test():
    b, w, beta = 5, 3, 0.6

    def transfer(s):
        return [[exp(s), 0.5], [0.5, exp(-s)]]

    a = power(transfer(beta), b - w)
    f = mul(a, [[1.0, 1.0], [1.0, 1.0]])
    initial = mul(a, power(transfer(0), w))
    endpoint = mul(a, power(transfer(beta), w))
    angle = acos(tr_prod(f, initial)
                 / sqrt(tr_prod(f, f) * tr_prod(initial, initial)))
    assert angle < asin(3 ** (-w))

    def path(s):
        k = transfer(s)
        dk = [[exp(s), 0.0], [0.0, -exp(-s)]]
        p, dp = k, dk
        for _ in range(w - 1):
            first, second = mul(dp, k), mul(p, dk)
            dp = [[x + y for x, y in zip(r, t)] for r, t in zip(first, second)]
            p = mul(p, k)
        return mul(a, p), mul(a, dp)

    def speed(s):
        p, dp = path(s)
        z = tr_prod(p, p)
        c = tr_prod(dp, dp) / z - (tr_prod(dp, p) / z)**2
        assert c >= 0
        return sqrt(c)

    def check_grid(n):
        delta = beta / n
        length = sum(speed((j + 0.5) * delta) for j in range(n)) * delta
        angles = 0.0
        p, _ = path(0.0)
        for j in range(n):
            r, _ = path((j + 1) * delta)
            rel_cov = tr_prod(p, p) * tr_prod(r, r) / tr_prod(p, r)**2 - 1
            assert rel_cov >= 0
            angles += atan(sqrt(rel_cov))
            p = r
        return length, angles

    length, polygon = check_grid(128)
    assert abs(length - polygon) < 1e-6
    assert polygon <= length + 1e-6
    top = cosh(beta) + sqrt(cosh(beta)**2 - 0.75)
    x = log(tr_prod(endpoint, endpoint)) - 2 * b * log(top)
    bound = -2 * log(cos(asin(3 ** (-w)) + polygon))
    assert 0 < x <= bound
    print(f"Two-state slab angles: midpoint {length:.9f}, "
          f"polygon {polygon:.9f}, X {x:.4g} <= {bound:.4g}")


def endpoint_test():
    assert -2 * log(cos(0.0316)) < 0.001
    assert -4 * log(cos(0.0223)) < 0.001
    assert 0.002 + 81 * 0.001 / 4 < 0.0223
    assert 36**3 * 5**4 / (1 - 180 * exp(-6)) < 6e7
    for t in (64, 128, 256, 512, 1024):
        beta, w, m = log(t), t // 4, 81 * t**3
        q = (2 * beta / (2 * beta + 3))**w
        u = q * (4 - 3 * q + q**2) / (1 - q)**3
        h = m * 36**3 * u**4 / (1 - 36 * u) if 36 * u < 1 else float("inf")
        delta = asin(expm1(h)) if h < log(2) else None
        if t == 256:
            assert 0 < delta < 4e-11
        print(f"Wilson endpoint t={t:4d}, beta=log(t), "
              f"angle bound {delta if delta is not None else 'inconclusive'}")


def scalar_test():
    a, rho = 2.1, 0.7
    n = 4096
    integral = 0.0
    for j in range(n):
        z = (j + 0.5) / n
        b = a / (1 - z)
        inner = a**2 * rho**2 / (2 * b * (a * b - (a * rho)**2))
        integral += inner * a / (2 * (1 - z)**2) / n
    assert isclose(2 * integral, -0.5 * log1p(-rho**2), rel_tol=1e-8)

    alpha = 2 * asinh(sqrt(13) / 2) / sqrt(13)
    c, d = alpha / sqrt(2), 4 * alpha / (3 * sqrt(6))
    for t, mu in ((8, 2), (16, 8), (26, 25), (32, 25)):
        side = 3 * t
        modes = [4 * sin(pi * i / side)**2 for i in range(side)]
        info, defect = 0.0, 0.0
        for x, y, z in product(modes, repeat=3):
            scale = 2 * t * asinh(sqrt((mu / t)**2 + x + y + z) / 2)
            info -= 0.5 * log1p(-1 / cosh(scale / 2)**2)
            q = exp(-scale)
            defect += log1p(q) - log1p(-q)
        cap = 4 * exp(-c * mu) / ((1 - exp(-2 * c * mu)) * tanh(d / 2)**3)
        assert isclose(defect, info, rel_tol=1e-11) and 2 * info < cap
        if mu == 25:
            assert cap < 0.001
        print(f"Free scalar t={t:2d}, mu={mu:2d}: "
              f"Psi = I = {info:.8g}, 2I <= {cap:.7g}")


if __name__ == "__main__":
    signed_test()
    angular_test()
    endpoint_test()
    scalar_test()
