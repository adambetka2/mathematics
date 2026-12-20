"""Cross-check the magnetic coefficient in shift-block-flux.md.

Exact doubled oriented-area moments for square-lattice closed walks
versus the resolvent calculation on one fixed spectator fiber. Also
check the small-mass limits of the scalar part and of the constant
spin term. This is not a test of the nonlinear RG induction.
"""
from collections import defaultdict
from itertools import pairwise
from math import pi

import numpy as np
from numpy.polynomial.legendre import leggauss


def area_moments(nmax):
    # The outgoing step changes twice the enclosed area by x dy-y dx.
    state = {(0, 0): (1, 0, 0)}
    values = []
    for n in range(1, nmax+1):
        more = defaultdict(lambda: (0, 0, 0))
        for (x, y), (c, a, b) in state.items():
            for i, j, s in ((x+1, y, -y), (x-1, y, y),
                            (x, y+1, x), (x, y-1, -x)):
                if abs(i)+abs(j) > nmax-n:
                    continue
                u, v, w = more[i, j]
                more[i, j] = u+c, v+a+s*c, w+b+2*s*a+s*s*c
        state = more
        c, a, b = state.get((0, 0), (0, 0, 0))
        assert a == b % 4 == 0
        values.append(b//4)
    assert values[3] == 8
    return values


def integrals(mass2, order=32):
    # Tensor Gauss rule with geometric refinement at the only pole.
    x, w = leggauss(order)
    ends = [pi]
    while ends[-1] > mass2**.5:
        ends.append(ends[-1]*.5)
    ends.append(0.)
    parts = [((a+b+(a-b)*x)/2, w*(a-b)/(2*pi))
             for a, b in pairwise(ends)]
    p, w1 = (np.concatenate(t) for t in zip(*parts))
    lam = 4*np.sin(.5*p)**2
    g, h = (2*np.sin(p))**2, 2*np.cos(p)
    z = mass2+lam[:, None]+lam[None, :]
    d = 1/z**2
    scalar = (np.outer(h, h)*.25-(np.outer(h, g)+np.outer(g, h))/(6*z))*d
    return w1 @ scalar @ w1, w1 @ (-4*d) @ w1


def report():
    nmax = 128
    vals = area_moments(nmax)
    print("Fixed spectator value   walk sum             resolvent            absolute error")
    for a in [1.5, 2., 4., 7.]:
        walk = sum(v/(n*(4+a)**n) for n, v in enumerate(vals, 1))
        scalar, _ = integrals(a)
        print(f"{a:9.2f}               {walk:.15f}    {scalar:.15f}    {abs(walk-scalar):.2e}")
        assert abs(walk-scalar) < 1.e-13
    print("Low spectator momentum, per unit squared charge")
    print("     M     4*pi*M*scalar     4*pi*M*spin       total log slope")
    for power in range(1, 12, 2):
        a = 10.**(-power)
        scalar, spin = integrals(a)
        slope = (scalar+spin)*a/(2*pi)
        print(f" {a:1.0e}     {4*pi*a*scalar: .10f}     {4*pi*a*spin: .10f}      {slope: .12f}")
    print(f" target    {1/3: .10f}     {-4.: .10f}      {-11/(24*pi**2): .12f}")
    assert abs(slope+11/(24*pi**2)) < 1.e-9


if __name__ == "__main__":
    report()

