from fractions import Fraction
from math import comb, exp, log, pi, sqrt
from itertools import product

import numpy as np


def crossover(coeff):
    m = len(coeff) - 1
    scaled = [coeff[d] / comb(m, d) for d in range(0, m + 1, 2)]
    assert min(scaled) >= 0 and coeff[0] == 1 and coeff[-1] > 0
    assert all(c == 0 for c in coeff[1::2])
    assert all(y * y <= (1 + 1e-10) * x * z for x, y, z in zip(scaled, scaled[1:], scaled[2:]))
    t = exp(log(coeff[-1]) / m)
    ds = np.array([d for d, c in enumerate(coeff) if c])
    logs = np.array([log(coeff[d]) for d in ds])

    def statistics(z):
        x = logs + ds * log(z)
        p = np.exp(x - max(x))
        p /= p.sum()
        mean = p @ ds
        theta, variance = mean / m, (p @ (ds - mean) ** 2) / m
        assert variance >= theta * (1 - theta) - 1e-10
        assert theta <= z * t + 1e-10 and (1 - theta) * z * t <= 1 + 1e-10
        return theta, variance

    lo, hi = 0.1 / t, 5 / t
    for _ in range(65):
        z = (lo + hi) / 2
        if statistics(z)[0] < 0.5:
            lo = z
        else:
            hi = z
    theta, variance = statistics(z)
    assert abs(theta - 0.5) < 1e-10 and 0.5 <= t * z <= 2
    return t, z, variance


def signed_test():
    t = np.array([[53, 42, 38, 26], [42, 43, 27, 18],
                  [38, 27, 31, 21], [26, 18, 21, 16]], dtype=object)
    s = np.array([[0, 4, 0, -2], [-4, 0, 0, 2],
                  [0, 0, 0, 6], [2, -2, -6, 0]], dtype=object)
    assert np.linalg.eigvalsh(t.astype(float)).min() > 0 and np.array_equal(s, -s.T)
    m = 8
    coeff = [0] * (m + 1)
    negative = []
    for mask in range(1 << m):
        d = mask.bit_count()
        if d % 2:
            continue
        a = np.eye(4, dtype=object)
        for j in range(m):
            a = a @ (s if mask & (1 << j) else t)
        value = (-1) ** (d // 2) * np.trace(a)
        if value < 0:
            negative.append(value)
        coeff[d] += value
    assert min(negative) == -168651648
    assert coeff[-1] == np.trace(np.linalg.matrix_power(s, m))
    for r in range(2, m, 2):
        x, y, z = (Fraction(coeff[d], comb(m, d)) for d in (r - 2, r, r + 2))
        assert y * y <= x * z
    print("Signed transfer   negative subsets", len(negative), "minimum", min(negative))
    print("Unnormalized even totals", coeff[::2])
    result = crossover([Fraction(c, coeff[0]) for c in coeff])
    a = t.astype(float) + 1j * result[1] * s.astype(float)
    share = np.trace(t.astype(float) @ np.linalg.matrix_power(a, m - 1)) / np.trace(np.linalg.matrix_power(a, m))
    assert abs(share - 0.5) < 1e-12
    print("t, crossing, variance/M", *(f"{v:.9g}" for v in result))


def covariance(m, mu, cutoff=9.0):
    radius = int(cutoff * m)
    sq = np.arange(-radius, radius + 1) ** 2
    counts = np.bincount(sq).astype(float)
    counts = np.convolve(np.convolve(counts, counts), counts)[:radius**2 + 1]
    momentum_sq = (2 * pi / m) ** 2 * np.arange(len(counts))
    energy = np.sqrt(mu**2 + momentum_sq)
    keep = (energy > 0) & (counts > 0)
    e = energy[keep]
    a, b = np.zeros(m), np.zeros(m)
    for j in range(1, m):
        propagator = (np.exp(-j * e) + np.exp(-(m - j) * e)) / (-np.expm1(-m * e))
        weights = counts[keep] * propagator / (2 * m**3 * e)
        a[j] = np.sum(weights * e**2) + (1 / m**4 if mu == 0 else 0)
        b[j] = np.sum(weights * momentum_sq[keep]) / 3
    return a, b


def coefficients(m, mu):
    a, b = covariance(m, mu)
    u, v = covariance(m, mu, cutoff=7.0)
    assert np.allclose(a, u, rtol=1e-10, atol=0)
    assert np.allclose(b, v, rtol=1e-10, atol=0)
    h, k = [0.0] * (1 << m), [0.0] * (1 << m)
    h[0] = k[0] = 1.0
    c = [0.0] * (m + 1)
    c[0] = 1.0
    for mask in range(1, 1 << m):
        d = mask.bit_count()
        if d % 2:
            continue
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i)
        js = rest
        while js:
            j = js.bit_length() - 1
            child = rest ^ (1 << j)
            h[mask] += a[i - j] * h[child]
            k[mask] += b[i - j] * k[child]
            js ^= 1 << j
        c[d] += h[mask] * k[mask]
    t, z, var = crossover(c)
    assert sqrt(a[1] * b[1]) <= t * (1 + 1e-12) <= sqrt(a.sum() * b.sum()) * (1 + 1e-10)
    return t, z, var


if __name__ == "__main__":
    signed_test()
    print("Scalar torus with derivative shear")
    print(" M   mL            t             z*          t z*    variance/M")
    for m, mu in product((4, 8, 12, 16), (0, 4, 12)):
        t, z, var = coefficients(m, mu)
        print(f"{m:2d}  {mu:3d}  {t:12.6g}   {z:12.6g}   {t*z:11.6g}  {var:12.6g}")
