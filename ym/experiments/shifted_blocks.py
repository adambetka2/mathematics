"""Independent checks for ../notes/wightman/shift-anisotropic.md.

The exact finite example uses a four-link square, Z2 links, and a seam
gauge that flips the two incident links at a vertex. The dimensions are
much smaller than in the general estimate. All rational tests use
fractions, including the inhomogeneous-block partition identities.
"""

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction as F

import numpy as np
from scipy.special import ive


def constants():
    x = F(1, 100)
    assert (1 + x) / (1 - x)**3 - 1 < F(1, 23)
    eps = F(1, 23)
    wt = 2 * eps / (1 - eps)
    pt, ph = wt / (1 + wt), F(1, 64)
    assert wt == F(1, 11)
    assert 2*pt + 48*ph == F(11, 12)
    assert 12*pt + 152*ph <= 4*F(11, 12)
    assert 3*(wt + 4*ph) <= F(1, 2)
    print("rational mixing, walk, integral constants passed")


def degrees(L, M, J, shift, swap):
    """Build the actual endpoint graph including the seam."""
    def inc(p, i, step=1):
        a = list(p)
        a[i] = (a[i] + step) % L
        return tuple(a)

    coords, index = [], defaultdict(set)
    kinds = []
    for c, j, x, i in itertools.product(
            range(J), range(M), itertools.product(range(L), repeat=3), range(3)):
        def add(kind, support):
            t = len(coords)
            ids = set()
            for u, k in support:
                ids.add((c, j, u, k))
                if j == M - 1:
                    ids.add((1-c if swap else c, 0, inc(u, 0, shift), k))
                else:
                    ids.add((c, j+1, u, k))
            for a in ids:
                index[a].add(t)
            coords.append(ids)
            kinds.append(kind)

        add("T", [(x, i)])
        for k in range(i+1, 3):
            add("H", [(x, i), (x, k), (inc(x, i), k), (inc(x, k), i)])
    assert Counter(kinds) == {"T": 3*J*L**3*M, "H": 3*J*L**3*M}
    for t, ids in enumerate(coords):
        neighbors = set.union(*(index[a] for a in ids)) - {t}
        assert Counter(kinds[a] for a in neighbors) == (
            {"T": 2, "H": 12} if kinds[t] == "T" else {"T": 12, "H": 38})
    return len(coords)


def four_link_test():
    """Check normalized bridges against exact elementary time evolution."""
    size = 16
    idm = np.eye(size, dtype=object)
    flip = idm[[i ^ 3 for i in range(size)]]
    rho = F(1, 4)
    eps = F(1, 23)
    h = F(501, 500)
    b = 3
    assert rho**b <= eps
    assert 2*b*(h-1) <= F(1, 64)
    w = np.diag([h if i.bit_count() % 2 == 0 else F(1) for i in range(size)])
    def independent(d):
        return np.array([[math.prod(1 + r * (-1)**((i ^ j) >> a & 1)
                                    for a, r in enumerate(d)) / size
                          for j in range(size)] for i in range(size)], dtype=object)
    step = independent([rho]*4)
    power = np.linalg.matrix_power
    lengths = [3, 5, 3, 4]
    blocks = []
    for n in lengths:
        K = independent([rho**n]*4)
        assert np.array_equal(K, power(step, n))
        W = power(w @ step, n)
        assert np.array_equal(W @ flip, flip @ W)
        # One vertical label per link and one horizontal face label.
        Wbridge = W / K - F(1)
        assert all(0 <= v <= h**n-1 for v in Wbridge.flat)
        def block(z, Wbridge=Wbridge, n=n):
            # Includes the removed (1-eps)^4 and the four endpoint Haar masses.
            a = 1 - eps + z*eps
            return a**4 * independent([z * rho**n / a]*4) * (1+z*Wbridge)
        assert np.array_equal(block(F(1)), W)
        blocks.append(block)
    for z in [F(0), F(1, 3), F(1)]:
        P = idm
        for blk in blocks:
            P = P @ blk(z)
        ordinary, twisted = P.trace(), (P @ flip).trace()
        assert 0 < twisted <= ordinary
        if not z:
            assert ordinary == twisted == (1-eps)**(4*len(lengths))
        if z == 1:
            assert np.array_equal(P, power(w @ step, sum(lengths)))
            assert twisted < ordinary
            print(f"exact square on {lengths} blocks, 1-Zs/Z = {float(1-twisted/ordinary):.9g}")
        # A gauge change moves the seam through any one block.
        for cut in range(len(lengths)):
            A = idm
            for i, blk in enumerate(blocks):
                A = A @ blk(z)
                if i == cut:
                    A = A @ flip
            assert np.array_equal(A, P @ flip)
        # A swap on two copies is one circle of twice the length.
        assert (P @ P).trace() == sum(P[i, j]*P[j, i] for i in range(size)
                                     for j in range(size))


def su2():
    print("SU(2) diagnostic, sum of the first 64 nonconstant dimensions squared times eigenvalue^b")
    print("    beta        b       lambda max         partial sum")
    n = np.arange(2, 66)
    for beta in (0.001, 0.01, 0.1, 0.5, 1, 2, 4, 10, 100, 1000, 10000):
        b = math.ceil(math.log(100)/math.asinh(1.5/beta))
        r = (ive(n, beta)/ive(1, beta))**b
        assert np.all(r <= 0.01**(n-1)*(1+1e-10))
        tail = float(np.sum(n**2*r))
        assert tail < 1 / 23
        print(f"{beta:8.3f} {b:8d} {1/(256*b):16.9g} {tail:19.12g}")


if __name__ == "__main__":
    constants()
    count = sum(degrees(*args) for args in
                [(4, 4, 1, 0, False), (4, 5, 1, 3, False), (5, 6, 2, 0, True),
                 (5, 7, 2, 2, True)])
    print(f"all {count} endpoint-graph neighborhoods verified")
    four_link_test()
    su2()
