"""Direct checks of four-link twists with 2x2 matrices and winding ranks over F2.

Run with Python 3 and NumPy. No sampling of the Wilson probability distribution.
"""

from itertools import combinations, product
from math import sqrt

import numpy as np

I = np.eye(2, dtype=complex)
planes = list(combinations(range(4), 2))


def inv(x):
    return x.conj().T


def unit(x):
    norm = np.linalg.norm(x) / sqrt(2)
    if norm < 1e-12:
        return np.diag([1j, -1j]), 0.0
    return x / norm, norm


def sample(rng):
    a, b, c, d = rng.normal(size=4)
    return unit(np.array([[a + 1j*d, c + 1j*b], [-c + 1j*b, a - 1j*d]]))[0]


def squares(dims, shift=0):
    def forward(x, i):
        y = list(x)
        y[i] = (y[i] + 1) % dims[i]
        if i == 3 and y[i] == 0:
            y[0] = (y[0] + shift) % dims[0]
        return tuple(y)

    sites = list(product(*(range(d) for d in dims)))
    link = {(x, i): 4*k+i for k, x in enumerate(sites) for i in range(4)}
    return np.array([[link[x, i], link[forward(x, i), j],
                      link[forward(x, j), i], link[x, j]]
                     for x in sites for i, j in planes])


def flat_dimension(dims, shift):
    pivots = {}
    for row in squares(dims, shift):
        bits = 0
        for e in row:
            bits ^= 1 << int(e)
        while bits:
            i = bits.bit_length()
            if i not in pivots:
                pivots[i] = bits
                break
            bits ^= pivots[i]
    return 4*int(np.prod(dims)) - len(pivots)


def loops(field, faces):
    a, b, c, d = field[faces.T]
    dagger = lambda x: x.conj().swapaxes(1, 2)
    return a @ b @ dagger(c) @ dagger(d)


def rotate(field, edges, r):
    # Work in the oriented cyclic order. Transport r by the original prefix.
    out = field.copy()
    prefix = I
    for i, e in enumerate(edges):
        u = field[e] if i < 2 else inv(field[e])
        v = inv(prefix) @ r @ prefix @ u
        out[e] = v if i < 2 else inv(v)
        prefix = prefix @ u
    return out


def check():
    rng = np.random.default_rng(42)
    trials = 0
    worst = 0
    for n in (2, 3, 4):
        for h in range(n):
            assert flat_dimension((n,)*4, h) == n**4 + 3
    for dims in ((3, 3, 3, 2), (4, 4, 4, 5)):
        faces = squares(dims)
        for t in range(90):
            selected = rng.integers(len(faces)//6)*6
            count = 4*int(np.prod(dims))
            field = np.array([I if t < 3 else sample(rng) for _ in range(count)])
            base = loops(field, faces)
            target = (-I if t % 3 == 0 else I) if t % 3 < 2 else sample(rng)
            z, _ = unit(I + target @ inv(base[selected]))
            delta, weights = [], []
            for sign in (1, -1):
                r, w = unit(I + sign*z)
                if w == 0:
                    continue
                new = loops(rotate(field, faces[selected], r), faces)
                assert np.max(np.abs(new[selected] - target)) < 1e-10
                differences = np.trace(base - new, axis1=1, axis2=2).real / 2
                assert (np.abs(differences) > 1e-10).sum() <= 21
                delta.append(differences.sum())
                weights.append(w)
            assert np.average(delta, weights=weights) <= 2+20*(1-1/sqrt(2))+1e-10
            worst = max(worst, min(delta))
            trials += 1
    print(f"9 sign ranks and {trials} matrix twists passed. Worst cheaper cost {worst:.12f}")


if __name__ == "__main__":
    check()
