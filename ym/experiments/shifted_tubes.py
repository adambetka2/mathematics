"""Tests for analytic continuation of the shifted Wilson contrast.

Independent square tubes are a diagnostic model. They keep the compact
gauge projection and omit magnetic plaquettes between tubes. The code
also tests a family of meromorphic functions with bulk zeros and poles.
"""
from __future__ import annotations

import itertools
from math import exp, log, pi

import numpy as np


def single(z):
    """Four spatial Z2 links, all time links explicitly integrated."""
    x = np.asarray(list(itertools.product((-1, 1), repeat=4)))
    T = np.zeros((16, 16), dtype=np.result_type(z, float))
    for g in x:
        vertical = x[:, None, :] * x[None, :, :] * (g * np.roll(g, -1))
        T += (1 + z * vertical).prod(axis=2)
    return T / 256, x.prod(axis=1)


def double(z, L):
    K, loop = single(z)
    P = (np.ones_like(K) + z**4 * loop[:, None] * loop[None, :])/16
    np.testing.assert_allclose(K, P, atol=1e-14)
    # Swap the two tubes at the seam.
    M = np.linalg.matrix_power(K, L)
    Z = np.trace(M)**2
    Zh = (M * M.T).sum()
    s = z**(4*L)
    np.testing.assert_allclose([Z, Zh], [(1+s)**2, 1+s*s], atol=2e-13)
    np.testing.assert_allclose((Z-Zh)/2, s, atol=2e-13)
    return Z, Zh


def paired():
    for z in (0, 0.125, -0.75, 0.8, 0.7+0.5j, 0.93-0.18j):
        for L in (1, 2, 4, 8, 12):
            double(z, L)
    print("Z2 pair: 30 real and complex checks on integrated link matrices passed")
    print("Velocity calibration using r=exp(-0.25/D)")
    for D in (3, 83, 729):
        for R in (4, 8, 12):
            L = D*R
            r = exp(-0.25/D)
            s = exp(-R)
            Z, Zh = double(r, L)
            U = (Z+Zh)/2
            V = (Z-Zh)/2
            lhs = 4*V/Z
            np.testing.assert_allclose(lhs, 4*s/(1+s)**2, atol=1e-12)
            assert U >= 1 and U*lhs <= 4*s+3e-12
            print(f"D {D:3}, R {R:2}, cost {lhs:.9g}, rescaled {lhs/s:.7f}")
    # Looking just past the critical rate must fail for large R.
    for R in (16, 32, 64):
        rate = 1 - log(4/(1+exp(-R))**2)/R
        assert rate < 1 and 1-rate < 2/R
    z = 0.999 * np.exp(2j*pi/(3*16))
    Z, Zh = double(z, 4)
    assert (Zh / Z).real < 0
    print(f"Uncompensated failure at z = {z:.6g}, Re(Zh/Z) = {(Zh/Z).real:.6f}")


def jensen():
    """Reduced meromorphic contrast in a fixed disk chart.

    Boundary quadrature is only a numerical cross-check. The rational
    contrast, its divisor and its bulk factor are known exactly.
    """
    t = np.arange(2**16)*(2*pi / 2**16)
    z = np.exp(1j*t)
    a, d = 0.73+0.07j, -0.5+0.2j
    r, order = 0.89, 32
    f = lambda w: w**order*(w-d)*(w-d.conjugate()) / (
        3*(w-a)*(w-a.conjugate()))
    bulk = lambda w: ((w-0.8)**2 + 0.17**2)**8
    for w in (z, r):
        Z, Zh = bulk(w)*(1+f(w)), bulk(w)*(1-f(w))
        np.testing.assert_allclose((Z-Zh)/(Z+Zh), f(w), atol=1e-14)
    G = lambda b: log(abs((1-r*b.conjugate())/(b-r)))
    logs = np.log(np.abs(f(z)))
    poiss = (1-r*r)/np.abs(z-r)**2
    signed = (logs*poiss).mean() + 2*G(a)-2*G(d)
    charge = (np.maximum(0, logs)*poiss).mean() + 2*G(a)
    signal = log(abs(f(r))) - order*log(r)
    np.testing.assert_allclose(signal, signed, atol=1e-12)
    assert 0 < f(r).real < 1 and signed < charge
    print(f"Reduced divisor: log|f(r)/r^n| {signal:.9f}, Jensen {signed:.9f}, "
          f"sufficient charge {charge:.9f}")
    print(f"Common zeros drop out, spurious separate pole charge {16*G(0.8+0.17j):.6f}")


if __name__ == "__main__":
    paired()
    jensen()
