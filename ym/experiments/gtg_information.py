"""Finite checks for the paper estimates in ../notes/wightman/gtg-information.md.

No Wilson ensemble samples or claims about its spectral gap are used.
Run with uv run python -B ym/experiments/gtg_information.py.
"""

from itertools import product
from math import prod

import mpmath as mp
import numpy as np


def projection_check():
    """Compare (6) to an explicit Hilbert-space projection with overlapping sets."""
    family = ((0, 1), (1, 2), (0, 2, 3))
    keep = (0.32, 0.79, 0.71, 0.92)
    one = np.array([1.0, 0.0])
    factors = []
    for p in keep:
        v = np.sqrt([p, 1 - p])
        factors.append(np.outer(v, v))

    def tensor(items):
        matrix = np.array(1.0)
        for item in items:
            matrix = np.kron(matrix, item)
        return matrix

    terms = [
        tensor(factors[i] if i in a else np.eye(2) for i in range(len(keep)))
        for a in family
    ]
    basis, singular, _ = np.linalg.svd(np.hstack(terms), full_matrices=False)
    projection = basis[:, singular > 1e-10].T @ tensor([one] * len(keep))
    norm = projection @ projection
    probability = sum(
        prod(p if bit else 1 - p for p, bit in zip(keep, bits))
        for bits in product([0, 1], repeat=len(keep))
        if any(all(bits[i] for i in a) for a in family)
    )
    assert abs(norm - probability) < 1e-13
    print(f"Overlapping sets   projection={norm:.9f}   erasure={probability:.9f}")


def tilted_su2_check():
    """Compute the character Gram matrix independently of the moment asymptotics."""
    mp.mp.dps = 70
    print("SU(2)              k    B      B^(2k) * loss     limit")
    for k in (1, 2, 3):
        limit = mp.factorial(k) * mp.rf(3, k) ** 2 / (4**k * mp.rf(mp.mpf("1.5"), k))
        for b in (30, 300, 3000):
            integrals = [mp.besseli(i, b) for i in range(2 * k + 3)]
            gram = mp.matrix([
                [(integrals[abs(i - j)] - integrals[i + j + 2]) /
                 (integrals[0] - integrals[2]) for j in range(k + 1)]
                for i in range(k + 1)
            ])
            scaled = mp.mpf(b) ** (2 * k) / (gram**-1)[0, 0]
            print(f"                   {k} {b:4d}   {float(scaled):16.9g} {float(limit):9g}")
        assert abs(scaled / limit - 1) < mp.mpf("0.02")


def scalar_check():
    """Confirm the Hermite coefficient and asymptotic relative one-step loss."""
    mp.mp.dps = 70
    rho = mp.mpf("0.0001")
    cov = mp.exp(-1) * (
        mp.cosh(rho) - 1 - (mp.cosh(2 * rho) - 1) / 2
        + (mp.cosh(4 * rho) - 1) / 16
    )
    assert abs(cov / rho**4 - 9 * mp.exp(-1) / 24) < mp.mpf("1e-8")

    def reading(t):
        return 2 * (mp.mpf(t) ** -8 - mp.mpf(t * t + 1) ** -4)

    print("Scalar control     t        D(t+1)/D(t)      t * log[D(t)/D(t+1)]")
    for t in (2, 10, 1000, 100000):
        ratio = reading(t + 1) / reading(t)
        scaled_cost = -t * mp.log(ratio)
        print(f"              {t:6d}      {float(ratio):14.9f}           {float(scaled_cost):11.7f}")
    assert abs(scaled_cost - 10) < mp.mpf("0.0001")


if __name__ == "__main__":
    projection_check()
    tilted_su2_check()
    scalar_check()
