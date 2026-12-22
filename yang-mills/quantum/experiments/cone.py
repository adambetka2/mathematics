from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import asinh, ceil, cos, exp, fsum, isclose, log, pi, sin


STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def walk_check(steps):
    probability = {(0, 0): 1}
    visits = defaultdict(int)
    for n in range(steps + 1):
        assert sum(probability.values()) == 4**n
        if n % 2 == 0:
            assert (2*n + 1)*probability[0, 0] >= 4**n
        nxt = defaultdict(int)
        for (x, y), w in probability.items():
            visits[x, y] += w
            for i, j in STEPS:
                nxt[x+i, y+j] += w
        for key in visits:
            visits[key] *= 4
        probability = nxt
    total = 0
    for x, y in product(range(-steps-1, steps+2), repeat=2):
        a = visits[x, y]
        assert a == visits[-y, -x] and 0 <= a <= visits[0, 0]
        laplacian = 4*a - sum(visits[x+i, y+j] for i, j in STEPS)
        assert laplacian == 4*((x == y == 0)*4**(steps + 1) - probability[x, y])
        total += abs(laplacian)
    assert total <= 8 * 4**(steps+1)
    print(f"Walk N={steps:2d}   G_N(0)={float(Fraction(visits[0,0],4**(steps+1))):.7f}"
          f"   Laplacian l1={float(Fraction(total, visits[0,0])):.7f}")


def grid_check():
    r = Fraction(3, 5)
    q = Fraction(1, 3)
    real = [Fraction(1), r]
    for _ in range(12):
        real.append(2*r*real[-1] - real[-2])
    for s, k in product((0, 1, 7, 17), range(1, 12)):
        a = [q**((2*s+4)*k) * real[abs(i-k)] for i in range(2*k+1)]
        for _ in range(2*k):
            a = [v-u for u, v in zip(a, a[1:])]
        assert a[0] == (-1)**k * ((2-2*r)*q**(2*s+4))**k
    print("44 exact mixed-difference identities passed.")


def dispersion_check():
    for i in range(2001):
        p = pi*i/2000
        energy = 2*asinh(abs(sin(p/2)))
        assert energy >= log(2)/(18*pi)*p
        for L in (1, 3, 17, 256):
            chord = 2*abs(sin(L*p/2))
            q = exp(-L*energy)
            assert chord <= 36*pi*(1-q) + 1e-14
            for s in (0, 3, 7, 127):
                assert (chord*q**(s+2))**2 <= 8/(s+1)
            for N in (1, 7, 32, 500):
                price = chord*(1-q**N)/(1-q) if q != 1 else N*chord
                assert price <= 36*pi and chord*q**N <= 36*pi/(N+1)
        if p:
            b = ceil((pi/2)/p)
            assert pi/2 - 1e-13 <= b*p <= pi + 1e-13
            assert exp(-18*b*energy) <= 0.5
    print("Massless free-field dispersion and geometric correction checks passed.")


def hidden():
    print("\nPropagation for 1/a physical units followed by normalization")
    print("   1/a      slow mass      weight at p/a=1      next norm    spatial difference")
    for n in (4, 8, 16, 32, 64):
        a = 1/n
        theta = [a, 0]
        energy = [2*asinh(sin(a/2)), a*a]
        prob = [1-a*a, a*a]
        weights = [w*exp(-2*n*n*e) for w, e in zip(prob, energy)]
        weights = [w/fsum(weights) for w in weights]
        assert isclose(sum(weights), 1)
        residual = fsum(w*exp(-2*n*e) for w, e in zip(weights, energy))**0.5
        diff = fsum(w*(2-2*cos(n*p)) for w, p in zip(weights, theta))**0.5
        assert residual**2 <= 1-weights[0]*(1-exp(-2*log(2)/(18*pi))) + 1e-14
        assert diff <= 36*pi*(fsum(
            w*(1-exp(-n*e))**2 for w, e in zip(weights, energy)))**0.5
        print(f"{n:6d}   {a:12.7f}       {weights[0]:14.6e}    "
              f"{residual:11.8f}    {diff:14.6e}")


if __name__ == "__main__":
    for length in (4, 16, 48):
        walk_check(length)
    grid_check()
    dispersion_check()
    hidden()
