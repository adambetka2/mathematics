"""Force estimate with two outside signs, from shift-opposed.md.

The middle links have precisely the SU(2) temporal bond factors.
The auxiliary exterior law is deliberately not a Wilson vacuum.
"""

from math import cos, cosh, exp, log, pi, sin, sinh, sqrt, tanh

from scipy.integrate import quad
from scipy.special import iv, jv


def phi(k):
    if abs(k) < 1e-3:
        return 1 - k**2 / 8 + k**4 / 192
    return 2 * jv(1, k) / k


def tangent(k):
    if abs(k) < 1e-3:
        return 0.75 - k**2 / 16 + k**4 / 512
    return 6 * jv(2, k) / k**2


def response(n, t):
    """Energy divided by loss and sqrt(n). The variable is scaled frequency."""

    def value(u):
        k = u / sqrt(n)
        x = pi * k / (2 * t)
        pulse = x / sinh(x) if x else 1.0
        return pulse * tangent(k) * phi(k) ** (n - 1)

    return 2 * t / pi * quad(value, 0, max(28, 40 * t), epsabs=1e-12)[0]


def direct(t):
    """Independent one-link integrals including the two endpoints."""

    def weight(theta, observable):
        h = cosh(t * cos(theta))
        p = tanh(t * cos(theta))
        total = 0.0
        for y in (-1, 1):
            for z in (-1, 1):
                g = t * sin(theta) / h**2
                d = 0.5 * (y - z) ** 2 * t * sin(theta)
                u = (1 + y * p) * (1 + z * p) / 4
                total += u * (g * g, d * g, (y - p) ** 2)[observable]
        return 2 / pi * sin(theta) ** 2 * h**2 * total

    e, mixed, loss = [quad(weight, 0, pi, args=(i,))[0] for i in range(3)]
    assert abs(e - mixed) < 2e-11
    assert abs(loss - 1) < 2e-11
    assert abs(e / loss - response(1, t)) < 2e-11
    return e / loss


def main():
    for t in (0.5, 1.0, 2.0):
        print(f"t = {t}, one-link integral {direct(t):.9f}")
        print("       n    log loss       energy / loss / sqrt(n)")
        for n in (1, 2, 4, 16, 64, 256, 4096, 65536):
            z = n * log(iv(1, 2 * t) / t)
            log_loss = log(2) - z - log(1 + exp(-z))
            ratio = response(n, t)
            print(f"{n:8} {log_loss:13.6f}    {ratio:18.9f}")
            assert ratio < 3 * t * sqrt(2 * max(1, 2 * t))
        limit = 1.5 * t * sqrt(2 / pi)
        print(f"limit{'':23}{limit:16.9f}")
        assert abs(ratio - limit) < 1e-4


if __name__ == "__main__":
    main()
