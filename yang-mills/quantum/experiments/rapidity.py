from math import asinh, atanh, atan, exp, log, pi, sqrt
from random import Random

import numpy as np


def cdf(u):
    return 2*atan(exp(u))/pi


def cauchy():
    rng = Random(82)
    worst = 0.
    for _ in range(500):
        E = 10**rng.uniform(-4, 4)
        ratio = rng.uniform(-.999999, .999999)
        M = E*sqrt(1-ratio*ratio)
        a = atanh(ratio)
        y = 10**rng.uniform(-4, 4)
        v = asinh(y/M)
        prob = cdf(v-a)-cdf(-v-a)
        target = 2*atan(y/E)/pi
        worst = max(worst, abs(prob-target))
        assert abs(cdf(log(y/E))-target) < 1e-14
    assert worst < 2e-14
    print(f"500 massive and null CDF tests passed, largest error {worst:.2g}.")


u = np.linspace(-40, 40, 80001)
w = 1/(pi*np.cosh(u))
w[[0, -1]] *= .5
w *= .001


def pair(n, h, atoms):
    t = n*h
    x = h*sqrt(2*n+1)
    theta = atan(x/t)
    low = min(sqrt((E-p)*(E+p)) for E, p, _ in atoms)
    D = C = D1 = moved = 0.
    for E, p, weight in atoms:
        a = (E+p)/2*np.exp(u)
        b = (E-p)/2*np.exp(-u)
        r, s = a+b, a-b
        law = weight*w*np.exp(-t*(r-low))
        D += law.sum()
        C += (law*np.cos(x*s)).sum()
        D1 += (law*np.exp(-h*r)).sum()
        moved += (law*np.exp(-h*r)*np.real(np.cosh(u)/np.cosh(u+1j*theta))).sum()
    assert abs(C-moved) < 2e-11*D
    assert n/(n+1)*D1 <= C + 1e-12*D
    assert C <= (n+1)/n*D1 + 1e-12*D
    return C/D, D1/D


def bridge():
    for atoms in ([(1., .6, 1.)], [(2., -2., 1.)], [(2., 1.99, .5), (1., -.1, .5)]):
        for h in (.3, 1., 2.):
            ratios = [pair(n, h, atoms)[1] for n in (1, 2, 4, 12, 32, 80)]
            assert all(b >= a-1e-10 for a, b in zip(ratios, ratios[1:]))
    print("54 direct versus contour-shifted comparisons passed.")
    print("    n    massive response     with 1e-30 lightlike weight")
    massive = [(1., 0., 1.)]
    hidden = massive + [(1., 1., 1e-30)]
    for n in (8, 32, 64, 80, 128, 512):
        A, B = (1-pair(n, 1., x)[0] for x in (massive, hidden))
        print(f"{n:5d}   {A:17.9f}    {B:17.9f}")
        if n == 8:
            assert abs(A-B) < 1e-12
        if n == 512:
            assert abs(A-(1-exp(-1))) < .002 and B < .005


if __name__ == "__main__":
    cauchy()
    bridge()
