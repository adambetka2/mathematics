"""Independent finite checks for the one-shift gap test.

The finite-group calculation is a diagnostic. No simple Lie-group
measurement or continuum extrapolation is made here.
"""
from __future__ import annotations

import itertools
from fractions import Fraction
from math import exp, log, log10
from typing import NamedTuple

import numpy as np


class Cellulation(NamedTuple):
    vertices: list[tuple[int, ...]]
    planes: list[tuple[int, int]]
    curvature: list[int]
    cubes: list[int]


def complex4(lengths, h) -> Cellulation:
    """Links in directions 0,1,2,3. Time closes at x+h mod L_x."""
    vertices = list(itertools.product(*map(range, lengths)))
    planes = list(itertools.combinations(range(4), 2))
    loc = {x: i for i, x in enumerate(vertices)}

    def advance(x, d):
        y = list(x)
        y[d] = (y[d] + 1) % lengths[d]
        if d == 3 and not y[3]:
            y[0] = (y[0] + h) % lengths[0]
        return tuple(y)

    def form(x, a):
        if len(a) == 1:
            return 1 << (4 * loc[x] + a[0])
        return 1 << (6 * loc[x] + planes.index(a))

    def boundary(x, a):
        out = 0
        for d in a:
            b = tuple(i for i in a if i != d)
            out ^= form(x, b) ^ form(advance(x, d), b)
        return out

    plaquettes = [boundary(x, a) for x in vertices for a in planes]
    cubes = [boundary(x, a) for x in vertices for a in itertools.combinations(range(4), 3)]
    return Cellulation(vertices, planes, plaquettes, cubes)


def independent(forms):
    """Basis of the span of a list of mod-two cellular cochains."""
    pivots = {}
    for value in forms:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return list(pivots.values())


def columns(rows, dim):
    out = [0] * dim
    for i, r in enumerate(rows):
        while r:
            bit = r & -r
            out[bit.bit_length() - 1] |= 1 << i
            r ^= bit
    return out


def count(lengths, h, enumerate_all=False):
    cell = complex4(lengths, h)
    v = len(cell.vertices)
    basis = independent(columns(cell.curvature, 4*v))
    assert len(basis) == 3*v-3
    assert 4*v - len(basis) == v+3
    assert 6*v - len(basis) - len(independent(cell.cubes)) == 6
    for c in cell.cubes:
        boundary = 0
        while c:
            bit = c & -c
            boundary ^= cell.curvature[bit.bit_length()-1]
            c ^= bit
        assert boundary == 0
    if not enumerate_all:
        return None
    # Each attainable plaquette assignment occurs exactly 2^(v+3) times.
    coeff = [0]*(6*v+1)
    value = 0
    coeff[0] = 1
    assert len(basis) <= 21
    for k in range(1, 1 << len(basis)):
        value ^= basis[(k & -k).bit_length()-1]
        coeff[value.bit_count()] += 1
    assert sum(coeff) == 1 << (3*v-3)
    return coeff


def exact_z2():
    print("Four-dimensional Z/2 Wilson curvature count")
    for L in (2, 3, 4, 5, 6):
        for h in range(L):
            count((L,)*4, h)
        print(f"L={L}, all {L} shifts: flat dimension {L**4+3}, second Betti number 6")
    for dims in [(2, 1, 1, 2), (3, 1, 1, 2), (2, 2, 1, 2)]:
        v = int(np.prod(dims))
        z, zh = (count(dims, h, True) for h in [0, 1])
        x = Fraction(1, 3)
        ordinary, shifted = [sum(a*x**i for i, a in enumerate(cs)) / (1 << (3*v-3))
                             for cs in [z, zh]]
        defect = 2*(1-shifted/ordinary)
        assert 0 < defect < 2
        order = next(i for i in range(len(z)) if z[i] != zh[i])
        print(f"{dims}, x=1/3, shift 1: first different coefficient {order}, D={defect}")
    # Exact constants for the deletion argument in the note.
    r, delta = Fraction(1, 256), Fraction(1, 40)
    q = r/(1-delta)**21
    assert 80*q < 1 and q/(1-80*q) < delta
    assert delta/(1-delta) == Fraction(1, 39)
    print("Deletion bound", f"{float(q/(1-80*q)):.9f} < {float(delta):.3f}")
    print(f"Pressure limit 240 log 2 = {240*log(2):.10f}")
    beta = 3.5
    x = exp(-2*beta)
    for L in (32, 64, 128, 256):
        m = (L-3)//2
        err = 6*L**4*(2/39*(256*x)**(m+1)/(1-256*x) + 4*x*(80*x)**m/(1-80*x))
        assert err < 1
        print(f"beta={beta}, L={L}, certified log10 D <= {log10(2*err):.3f}")


def transfer(nx, beta):
    """Wilson one-step matrix with time links integrated, on nx by 1 by 1."""
    bits = np.array(list(itertools.product((1, -1), repeat=3*nx)), dtype=np.int16)
    u = bits.reshape(len(bits), nx, 3)
    nxt = np.roll(u, -1, axis=1)
    spatial = np.zeros(len(u))
    for i, j in itertools.combinations(range(3), 2):
        plaquette = u[:, :, i] * (nxt if i == 0 else u)[:, :, j] * u[:, :, j] * u[:, :, i]
        spatial += (1-plaquette).sum(axis=1)
    ker = np.zeros((len(u), len(u)))
    for g in itertools.product((1, -1), repeat=nx):
        signs = np.ones((nx, 3), dtype=np.int16)
        signs[:, 0] = np.asarray(g) * np.roll(g, -1)
        factors = (u*signs).reshape(len(u), -1)
        vertical = 3*nx - factors @ bits.T
        ker += np.exp(-beta*(vertical + (spatial[:, None] + spatial[None, :])/2))
    ker /= len(u) * 2**nx
    # Active translate, with the old row at x-1 used as the new row at x.
    lookup = {tuple(row): n for n, row in enumerate(bits)}
    perm = np.array([lookup[tuple(row)] for row in np.roll(u, 1, axis=1).reshape(len(u), -1)])
    assert np.allclose(ker, ker.T, atol=1e-14)
    assert np.allclose(ker, ker[np.ix_(perm, perm)], atol=1e-14)
    return ker, perm, u


def check_sheets():
    print("Kernel checks, exact finite Z/2 transfer summed over all vertical links")
    for nx in [2, 3]:
        beta = log(3)/2
        k, perm, u = transfer(nx, beta)
        z = np.sum(k*k)
        zh = np.sum(k*k[perm, :])
        def direct(h):
            coeff = count((nx, 1, 1, 2), h, True)
            return sum(c * (1/3)**j for j, c in enumerate(coeff)) / 2**(6*nx-3)
        np.testing.assert_allclose([z, zh], [direct(0), direct(1)], rtol=2e-13, atol=0)
        np.testing.assert_allclose(np.sum((k-k[perm, :])**2)/z, 2*(1-zh/z), atol=2e-13)
        print(f"{nx}x1x1x2: Z={z:.10g}, Z_shift={zh:.10g}, D={2*(1-zh/z):.10g}")
    # The next test uses the same nx=3 kernel, rescaled to avoid underflow.
    k /= np.linalg.eigvalsh(k)[-1]
    pw = [np.eye(len(k))]
    for _ in range(20):
        pw.append(pw[-1] @ k)
    def row(a):
        return a[perm]-a
    def sq(a):
        return float(np.sum(a*a))
    # For long slabs the moving sector is many orders below the stationary
    # one. Keep it explicitly so subtracting almost equal rows does not
    # replace the test by roundoff. k commutes with the three-cycle.
    km = k - (k + k[perm] + k[perm[perm]])/3
    km = (km + km.T)/2
    changing = [row(pw[0])]
    for _ in range(20):
        changing.append(changing[-1] @ km)
    np.testing.assert_allclose(changing[4], row(pw[4]), atol=1e-14)
    t, w = 18, 2
    word = (k*u[:, 0, 1]) @ k
    b = word
    for width in [w, 2*w, 4*w]:
        assert t > 2*width
        a = changing[t-width] @ b
        c = changing[t-2*width] @ (b@b.T)
        val, rhs = sq(a), float(np.sum(changing[t]*c))
        print(f"w={width}, squared shifted reading={val:.7g}, inner product={rhs:.7g}")
        np.testing.assert_allclose(val, rhs, rtol=2e-10, atol=0)
        assert 0 < val**2 <= sq(changing[t])*sq(c)*(1+1e-11)
        b = b@b.T
    vals = []
    m = t-w-2
    for i in range(m+1):
        a = pw[i+1] @ word @ pw[m-i+1]
        d = sq(a[np.ix_(perm, perm)] - a)
        assert d <= 2*(sq(row(a))+sq(row(a.T))) + 1e-14
        vals.append(sq(changing[i+1] @ word @ pw[m-i+1]))
    for left, mid, right in zip(vals, vals[1:], vals[2:]):
        assert 0 < mid**2 <= left*right*(1+1e-11)
    D = sq(changing[t])/sq(pw[t])
    assert 0 <= D <= 4*(1-1/sq(pw[t])) + 1e-13
    print("Reflected endpoints, repeated words, row log convexity and trace bound passed.")


if __name__ == "__main__":
    exact_z2()
    check_sheets()
