from fractions import Fraction
from math import acosh, ceil, exp, log, log1p, sqrt, tanh

import numpy as np
from scipy.special import ive


def tail_majorant(q):
    return (1 + q) / (1 - q)**3 - 1


def certificate():
    q = Fraction(1, 100)
    s = tail_majorant(q)
    delta = 24 * q
    kappa = s + 8*q + delta/(1-delta)
    assert s < Fraction(41, 1000)
    assert kappa < Fraction(437, 1000)
    var = Fraction(1, 4)
    assert var**2 / (1-var) == Fraction(1, 12)
    print(f"Exact kappa upper bound {kappa} < 437/1000")
    print(f"Lower rate per block {acosh(500/437):.9f}")
    print(f"Limit of lower rate in temporal units {3*acosh(500/437)/(2*log(100)):.9f}")


def check_obstruction():
    f = Fraction
    assert f(2*7, 22)*f(7, 5)*f(2, 3)*f(1, 1000) > f(1, 2000)
    assert f(95, 100) - f(197, 300) >= f(29, 100)
    term = total = f(1)
    for n in range(1, 20):
        term *= f(87, 10*n)
        total += term
    assert total > 4000
    print("Exact whole-strand obstruction at beta >= 30 passed")


def check_temporal_kernel():
    print("beta_t   b       beta_s_max    q          sup(partial-1)   rate")
    for t in (0.1, 1, 10, 100, 1000, 10000):
        b = ceil(log(100)/log1p(1.5/t))
        q = exp(-b*log1p(1.5/t))
        assert q <= .01
        s = 1/(100*b)
        n = np.arange(1, 25)
        ratios = ive(n + 1, t)/ive(1, t)
        assert np.all(ratios**b <= q**n * (1 + 1e-8))
        err = np.sum((n+1)**2 * ratios**b)
        assert err <= tail_majorant(q)
        delta = 12*(2*b-1)*s
        kappa = tail_majorant(q) + 2*tanh(2*(2*b-1)*s) + delta/(1-delta)
        assert kappa < .437
        print(f"{t:6g} {b:6d}   {s:12.5g}  {q:9.6f}  {err:16.9e}  {acosh(500/437)/b:.7g}")


def check_comparison():
    side = 3
    sites = list(np.ndindex(side, side, side))
    edges = {(x, i): 3*j+i for j, x in enumerate(sites) for i in range(3)}

    def shift(x, i):
        y = list(x)
        y[i] = (y[i] + 1) % side
        return tuple(y)

    shared = np.zeros((len(edges), len(edges)))
    for x in sites:
        for i in range(3):
            for j in range(i):
                face = (edges[x, i], edges[x, j], edges[shift(x, i), j], edges[shift(x, j), i])
                for e in face:
                    for f in face:
                        shared[e, f] += e != f
    assert np.all(shared.sum(axis=1) == 12)
    assert np.array_equal(shared, shared.T)
    C = shared / 50
    eye = np.eye(len(C))
    D = np.linalg.inv(eye-C)
    np.testing.assert_allclose(C @ D, D-eye, atol=1e-13)
    np.testing.assert_allclose((D-eye).sum(axis=1), .24/.76, atol=1e-13)
    print("Pinned strand comparison on 3^3 torus passed")


def check_parity():
    n = 64
    step = np.roll(np.eye(n), 1, axis=0)
    for rho in (.1, .5, .95, .99):
        precision = ((1+rho*rho)*np.eye(n) - rho*(step+step.T))/(1-rho*rho)
        cov = np.linalg.inv(precision)
        ev, od = slice(None, None, 2), slice(1, None, 2)
        c = cov[ev, od].sum()/sqrt(cov[ev, ev].sum()*cov[od, od].sum())
        assert abs(c - 2*rho/(1+rho*rho)) < 1e-12
        assert abs(acosh(1/c) + log(rho)) < 1e-11
    print("Gaussian checkerboard equalities passed")


if __name__ == "__main__":
    certificate()
    check_obstruction()
    check_temporal_kernel()
    check_comparison()
    check_parity()
