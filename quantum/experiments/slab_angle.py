from fractions import Fraction as Q
from itertools import product
from math import (acos, atan, ceil, cos, cosh, e, exp, isclose, log, pi, sin,
                  sinh, sqrt)

from wrapping import mul, power, tr_prod


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def diagonal(values):
    return [[x if i == j else 0 for j in range(len(values))]
            for i, x in enumerate(values)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def multiply_all(*arrays):
    result = identity(len(arrays[0]))
    for array in arrays:
        result = mul(result, array)
    return result


def eliminate():
    k = [[Q(1), Q(1, 3)], [Q(1, 3), Q(1)]]
    inv = [[Q(9, 8), Q(-3, 8)], [Q(-3, 8), Q(9, 8)]]
    spins = range(2)
    for z in spins:
        r = [Q(2 + y, 4) * k[y][z] for y in spins]
        target = [[sum(k[x][y] * r[y] * (1 + x + 3*y - 5*x*y*z)
                       for y in spins)] for x in spins]
        coefficients = mul(inv, target)
        new_word = [coefficients[y][0] / r[y] for y in spins]
        assert all(sum(k[x][y] * r[y] * new_word[y] for y in spins)
                   == target[x][0] for x in spins)
    print("Two-slice conditional numerator matching passed.")


def insertions():
    a, b = sqrt(1.45), sqrt(0.55)
    root = [[(a+b)/2, (a-b)/2], [(a-b)/2, (a+b)/2]]
    field = diagonal([exp(0.4), exp(-0.4)])
    bond = multiply_all(root, field, field, root)
    primitive = [0.2, 1, -0.5, 0.9, 0.4, -0.7]
    difference = [h - primitive[i-1] for i, h in enumerate(primitive)]
    base = trace(power(bond, len(primitive)))

    def symmetric(z):
        return [[cosh(z), sinh(z)], [sinh(z), cosh(z)]]

    def skew(z):
        return [[cos(z), sin(z)], [-sin(z), cos(z)]]

    for strength in [1e-3, 0.05, 0.15]:
        for matrix in (symmetric, skew):
            direct = trace(multiply_all(*(
                multiply_all(field, root, matrix(strength*d), root, field)
                for d in difference)))
            cyclic = trace(multiply_all(*(
                multiply_all(matrix(strength*h), bond, matrix(-strength*h))
                for h in primitive)))
            assert isclose(direct, cyclic, rel_tol=1e-12)
            if matrix is skew:
                assert 0 < direct <= base
    print("Bond conjugations and skew trace contraction passed.")


def masks():
    for width in (4, 8, 12):
        def signed(m):
            return (int(m % (2*width) == width // 2)
                    - int(m % (2*width) == 3*width // 2))
        for transverse, mirror in product(range(2*width), range(4)):
            assert sum(signed(j - transverse) for j in range(2*width)) == 0
            assert signed(2*width*mirror - transverse) == -signed(transverse)
    print("Strip reflection and temporal zero averages passed.")


def weights(ell):
    return [Q(v, 6) for v in (1, -4, 6, -4, 1) for _ in range(ell)]


def signed_profile():
    for ell in (2, 3, 5, 12, 31):
        d = weights(ell)
        for k in range(4):
            assert sum(w * j**k for j, w in enumerate(d)) == 0
        h = sum_sq = 0
        for w in d:
            h += w
            sum_sq += h*h
        assert sum_sq == Q(25*ell**3 + 35*ell, 108)
        assert 0 <= min(1 - w for w in d) <= max(1 - w for w in d) <= Q(5, 3)

    ell, b = 3, 16
    d = weights(ell)
    v = diagonal([1.0, -1.0])
    transfer = [[1.0, 0.2], [0.2, 0.8]]
    correlation = []
    for lag in range(1, 2*b):
        value = trace(multiply_all(v, power(transfer, lag), v, power(transfer, 2*b-lag)))
        correlation.append(value / trace(power(transfer, 2*b)))
    direct = sum(float(x*y) * correlation[b+i-j-1] for i, x in enumerate(d)
                 for j, y in enumerate(d))
    u = (0.9 - sqrt(0.05)) / (0.9 + sqrt(0.05))
    polynomial = sum(u**j for j in range(ell)) * (1-u**ell)**4 / 6
    spectral = 2 * 0.8 * u**(b-5*ell+1) * polynomial**2 / (1 + u**(2*b))
    assert isclose(direct, spectral, abs_tol=1e-13)
    print(f"Four moments, squared primitive and spectral C_0={spectral:.9g} passed.")


def parameters():
    for beta, t in product((0.01, 1, 5, 40, 1000), (32, 256, 4096)):
        m = 81*t**3
        order = ceil(16 * (beta + log(4*t*m)))
        log_error = (2*beta + (ceil(beta)-order)*log(2)
                     + log((order + 3)**2 + 2))
        assert log_error < -4*log(4*t*m)
        assert 3*t*m/(4*t*m)**4 + e/4 < log(2)
    assert 4*(8/e)**4 < 18**2
    print("Harmonic cutoff and exponential moment constants passed.")


def obstruction():
    projection = [[1, 0, 0], [0, 0.5, 0.5], [0, 0.5, 0.5]]
    v = [[0], [1], [-1]]
    d = weights(3)
    direct = 1.0
    for w in d:
        direct *= cosh(4*float(w))
    expected = atan(direct) - pi/4
    for epsilon in (0, 1e-6):
        transfer = [[(1-epsilon)*x + epsilon/3 for x in row] for row in projection]
        assert mul(transfer, v) == [[0], [0], [0]]
        initial = power(transfer, len(d)+1)
        endpoint = transfer
        for w in d:
            endpoint = multiply_all(endpoint, diagonal([1, exp(-4*w), exp(4*w)]),
                                    transfer)
        angle = acos(tr_prod(initial, endpoint) /
                     sqrt(tr_prod(initial, initial)*tr_prod(endpoint, endpoint)))
        assert abs(angle-expected) < 1e-4
        print(f"Slow-sector test epsilon={epsilon:g}, C_0=0, angle={angle:.8f}.")


if __name__ == "__main__":
    eliminate()
    insertions()
    masks()
    signed_profile()
    parameters()
    obstruction()
