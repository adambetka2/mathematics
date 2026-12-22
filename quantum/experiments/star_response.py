from itertools import combinations, permutations, product
from math import factorial

import numpy as np


def check_stars(sides):
    def step(v, k):
        return tuple((x + int(i == k)) % sides[i] for i, x in enumerate(v))

    def black(v):
        return sum(v) % 2 == 0

    def color(v):
        return tuple(x % 2 for x in v)

    vertices = list(product(*(range(n) for n in sides)))
    degrees = {v: 0 for v in vertices if black(v)}
    colors = {color(v) for v in degrees}
    assert len(colors) == 4
    for v in vertices:
        for i in range(3):
            degrees[v if black(v) else step(v, i)] += 1
        for i, j in combinations(range(3), 2):
            square = [v, step(v, i), step(v, j), step(step(v, i), j)]
            assert len({color(u) for u in square if black(u)}) == 2
    assert set(degrees.values()) == {6}
    assert all(sum(color(v) == c for v in degrees) == len(vertices)//8 for c in colors)


def check_components():
    n, m = 4, 9
    rng = np.random.default_rng(216)
    grid = 2*np.pi*np.arange(m)/m
    weights = np.exp(rng.uniform(-2, 2, (n, 1)) * np.cos(grid))
    weights /= weights.sum(axis=1, keepdims=True)
    shape = (m,) * n

    def broadcast(row, i):
        return row.reshape((1,)*i + (m,) + (1,)*(n-i-1))

    w = np.ones(shape)
    for i in range(n):
        w *= broadcast(weights[i], i)

    def norm2(f):
        return np.sum(w * f**2)

    def average(f, i):
        return (f*broadcast(weights[i], i)).sum(axis=i, keepdims=True) + np.zeros(shape)

    def derivative(f, i):
        freq = broadcast(1j*np.fft.fftfreq(m, d=1/m), i)
        return np.fft.ifft(np.fft.fft(f, axis=i)*freq, axis=i).real

    g = rng.normal(size=shape)
    pieces = {}
    for mask in range(1 << n):
        h = g
        for i in range(n):
            avg = average(h, i)
            h = h-avg if mask & (1 << i) else avg
        pieces[mask] = h
    np.testing.assert_allclose(sum(pieces.values()), g, atol=1e-13)
    direct = sum(norm2(g-average(g, i)) for i in range(n))
    count = sum(mask.bit_count()*norm2(h) for mask, h in pieces.items())
    np.testing.assert_allclose(direct, count)
    d = [derivative(g, i) for i in range(n)]
    expected = sum(norm2(derivative(h, i))/mask.bit_count()
                   for mask, h in pieces.items() for i in range(n) if mask & (1 << i))
    observed = 0.
    for order in permutations(range(n)):
        for j, i in enumerate(order):
            h = d[i]
            for k in order[j+1:]:
                h = average(h, k)
            observed += norm2(h)/factorial(n)
    np.testing.assert_allclose(expected, observed)
    print(f"Conditional influence {direct:.6g}, mean ordered response {observed:.6g}")


def check_exterior():
    b = 0.7
    for n in [2, 6, 12]:
        y = np.array(list(product([-1., 1.], repeat=n)))
        f = y.mean(axis=1)
        p = np.array([((1+z*b*y)/2).prod(axis=1) for z in [-1, 1]])
        b_cond = p @ y
        h_cond = p @ f
        full = p.mean(axis=0) @ (f[:, None]*y)
        local = np.mean(p @ (f[:, None]*y)-h_cond[:, None]*b_cond, axis=0)
        exterior = h_cond @ b_cond / 2
        kappa = np.linalg.eigvalsh(b_cond.T @ b_cond / 2)[-1]
        np.testing.assert_allclose(full, local+exterior)
        np.testing.assert_allclose(kappa, n*b**2)
        np.testing.assert_allclose(exterior@exterior, kappa * np.mean(h_cond**2))
        assert local@local <= p.mean(axis=0) @ f**2
        print(f"{n} signs, exterior norm {kappa:.6g}, squared local term {local@local:.6g}")


if __name__ == "__main__":
    for periods in [(4, 4, 4), (6, 8, 10), (8, 8, 8)]:
        check_stars(periods)
    print("Black stars and four independent colors passed.")
    check_components()
    check_exterior()
