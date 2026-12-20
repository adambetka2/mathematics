"""Rational SU(2) certificate for the collective estimate at beta <= 0.51.
Run uv run python -B ym/experiments/collective_curvature.py without -O.
Reuses the original series, incidence enumeration and Bernstein transforms.
"""

from fractions import Fraction as F
from math import factorial as fac

import numpy as np
from shifted_curvature import (
    LD,
    C,
    D,
    E,
    P,
    Polynomial,
    R,
    S,
    T,
    angle,
    change,
    chi,
    err,
    incidence,
    mat_power,
    p,
    param,
)

bmax = F(".51")
slope = F(".0148")


def trial(name):
    if name == "derivatives":
        return C + E, C - E, Polynomial()
    if name == "product":
        return F(".365") * D - err, R, P - S
    if name == "adjacent":
        a, b0, m, l0 = 1 + F(".26") * bmax, F(".191"), F(".115"), F("2.7")
        U, W = R - F(".26") * p * D, P - S
    else:
        a, b0, m, l0 = F(1), F(".192"), F(".125"), F(3)
        U, W = T, P + S
    l = b0 + slope * chi
    s = bmax / 4
    d = F(3, 2) / bmax
    A, B = l + d * (1 - s) - a, l + 2 * d - a
    u = 4 + l0 / 6
    v = 16 + F("1.29") * l0
    variance = (1 - 1 / u - F(".0048") / 4 * chi) * D + (LD - l0 * D) * (
        1 / (6 * u * u)
    )
    projection = (l0 / v - F(".0065") / 4 * chi) * D + (LD - l0 * D) * (16 / (v * v))
    Ynum = A * variance + (B - A) * projection * (2 / (1 - s))
    H = (a * l - m * m) * A * B * D - (a - l) * Ynum
    I = (a + l - 2 * m) * A * B
    if name == "opposite":
        J = A + (B - A) * (2 / (1 - s))
        Q = A * B + (a - l) * J
        H = (a * l * A * B - Q * m * m) * D - (a - l) * Ynum
        I = (a + l) * A * B - 2 * m * Q
    return H - err, I * U, I * W


def verify(name):
    polynomials = trial(name)
    # param uses Xmax=25/4, bmax=1/2. Rescale also the explicit
    # sqrt(XY-Z²) in the last coordinate, which is not in the polynomial.
    scaled = tuple(
        Polynomial(
            {
                k: v * (2 * bmax) ** (2 * (k[0] + k[1] + k[2] + int(i == 2)) + k[3])
                for k, v in poly.items()
            }
        )
        for i, poly in enumerate(polynomials)
    )
    a = param(scaled)
    for j in (1, 2, 4):
        a = change(a, j, mat_power(a.shape[j] - 1))
    count = 0
    for sign in (1, -1):
        t = angle(a, sign)
        t = change(t, 3, mat_power(t.shape[3] - 1))
        assert t.dtype == object and all(type(i) is int for i in t.flat)
        x, y, z = t
        assert np.all(x >= 0) and np.all(x * x >= y * y + z * z), (name, sign)
        count += x.size
    print(name, count, "exact cone coefficients passed")
    return count


def constants():
    b = bmax
    w = (6 * b) ** 2
    v = F(".1876")
    assert 1 / (4 + w / (6 + w / (8 + w / 10))) > v
    assert 6 * b / (4 + w / (6 + w / (8 + w / (10 + w / 12)))) < F(".575")
    for t in (F(0), w):
        assert 8 * (6 + t / 8) + t - F("1.29") * (6 + t / 8) ** 2 > 0
    assert v * v / (6 + w / 8) > F(".0048") and v**3 > F(".0065")

    def upper(x):
        return sum(x**k / fac(k) for k in range(30)) + x**30 / fac(30) / (1 - x / 30)

    assert upper(b) < F("1.67") and upper(10 * b) < 165
    delta = F("1.67") * (10 * b) ** 26 / fac(26) / (
        1 - 10 * b / 27
    ) + 165 * b**10 / fac(10) / (1 - b / 11)
    assert 14_000_000 * delta < 1 and 100 * delta < err
    s = b / 4
    assert s / (1 - s * s) < F(".13")
    mu = F(".159")
    assert F(".87") * F(".365") ** 2 + F(".13") * F(".575") ** 2 < mu
    assert (1 + 3 * (1 - 4 * v) ** 2) / 4 < F(".297")
    assert F("1.62") ** 2 > F("1.62") + 1
    price = F("5.3")
    cost = F(".185")
    reserve = price * (3 - F("1.62") * b) - 1 + cost
    assert reserve > 2 * mu and (cost - mu) * reserve > F(".297") - mu**2
    assert 24 * price * (2 * b) ** 2 * slope * b < 1
    assert 4 * F(".26") * b < 2 * F(".191") + F(".192")
    gap = 3 - 6 * b * (
        2 * F(".191") + F(".192") + 3 * slope * (2 * b) ** 2 * (5 + 20 * cost)
    )
    assert gap > F(".013")
    assert 2 + 3 * b / F(".013") < 120
    print("Signed lower bound:", gap, float(gap))
    print("Uniform event constant at one link: K <= 120")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    constants()
    incidence()
    print(
        "Total:",
        sum(
            verify(name) for name in ("derivatives", "product", "adjacent", "opposite")
        ),
    )
