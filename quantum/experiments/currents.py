from fractions import Fraction as Q
from itertools import combinations, product
from math import exp, expm1, isclose

EDGES = tuple(combinations(range(4), 2))


def copy(row, src, dst):
    data = dict(zip(EDGES, row))
    return tuple(
        data[tuple(sorted((src, i if j == dst else j)))] if dst in (i, j)
        and src not in (i, j) else data[i, j]
        for i, j in EDGES
    )


def polarization():
    labels = tuple(range(6))
    for a, b in EDGES:
        assert sorted(copy(labels, a, b) + copy(labels, b, a)) == sorted(labels * 2)
    for steps in [[(0, 2), (0, 3), (1, 0), (1, 2)],
                  [(0, 2), (1, 2), (0, 3), (1, 3)]]:
        row = labels
        for a, b in steps:
            row = copy(row, a, b)
        assert row == (0,) * 6
    print("Both consensus sequences and all six copying identities passed.")


def mirrors():
    vertices = faces = crossings = 0
    for length in (4, 5, 6, 7, 8, 11):
        period = 2 * length
        walk = ((1, 1), (-1, 1))

        def move(x, d):
            return tuple((v + t) % period for v, t in zip(x, walk[d]))

        for axis, cut in product(range(2), range(period)):
            def reflect(x):
                return tuple((2 * cut - v) % period if i == axis else v
                             for i, v in enumerate(x))

            for x in product(range(period), repeat=2):
                if sum(x) % 2:
                    continue
                vertices += 1
                assert (reflect(x) == x) == ((x[axis] - cut) % length == 0)
                for d in (0, 1):
                    y = move(x, d)
                    z, w = reflect(x), reflect(y)
                    if axis == 1:
                        z, w = w, z
                    assert move(z, 1 - d) == w
                    tile = ((x[0] - d) % period, x[1])
                    dest = ((z[0] - (1 - d)) % period, z[1])
                    assert sum(tile) % 2 == d and sum(dest) % 2 == 1 - d
                    assert dest[axis] == (2 * cut - 1 - tile[axis]) % period
                    assert dest[1 - axis] == tile[1 - axis]
                    faces += 1
                center = (x[0], (x[1] + 1) % period)
                if (center[axis] - cut) % length == 0:
                    u, v = move(x, 0), move(x, 1)
                    far = move(u, 1)
                    fixed, exchanged = ((x, far), (u, v)) if axis == 0 else ((u, v), (x, far))
                    assert all(reflect(z) == z for z in fixed)
                    assert reflect(exchanged[0]) == exchanged[1]
                    crossings += 1
    print(f"Tilted tori passed {vertices} vertex, {faces} mixed-face, "
          f"{crossings} crossing checks.")


def tree():
    for sizes in [(3, 3, 3, 3), (3, 4, 5, 6), (4, 4, 4, 4)]:
        vertices = list(product(*(range(n) for n in sizes)))
        known = {(x, i) for x in vertices for i in range(4)
                 if not any(x[:i]) and x[i] + 1 < sizes[i]}
        assert len(known) == len(vertices) - 1
        used = set()
        for wrap in (False, True):
            for i in range(4):
                for x in sorted(vertices, key=sum):
                    if (x, i) in known or (x[i] + 1 == sizes[i]) != wrap:
                        continue
                    js = [j for j in range(4 if wrap else i) if i != j and x[j]]
                    if not js:
                        assert wrap
                        known.add((x, i))
                        continue
                    j = js[0]
                    y = tuple(v - (k == j) for k, v in enumerate(x))
                    z = tuple((v + (k == i)) % sizes[k] for k, v in enumerate(y))
                    assert {(y, i), (y, j), (z, j)} <= known
                    face = (y, min(i, j), max(i, j))
                    assert face not in used
                    used.add(face)
                    known.add((x, i))
        assert len(used) == 3 * len(vertices) - 3
        assert len(known) == 4 * len(vertices)
    print("Tree integration uses 3V-3 distinct pivots in every example.")


def gaussian():
    print("\nUnit mass Gaussian chain, 20% response error")
    print("     a        A-B          2a price      certified rate")
    for j in (1, 3, 6, 10, 14):
        a = 2.0 ** (-j)
        rho = exp(-a)
        one_minus = -expm1(-2 * a)
        scale = 0.8
        one_noise = (scale * rho) ** 2 / one_minus
        A = scale ** 2 + 2 * one_noise
        B = 2 * one_noise
        price = a * (2 * A - B)
        rate = scale ** 2 / price
        assert isclose(A - B, scale ** 2, abs_tol=1e-10)
        assert isclose(price, 2 * a * scale ** 2 / one_minus)
        assert 0 < rate < 1 and rate >= 1 - a
        print(f"{a:9.6f}  {A-B:11.8f}  {price:15.9f}  {rate:15.9f}")


def odd_windows():
    cases = 0
    for rho in [Q(1, 2), Q(9, 10), Q(999, 1000)]:
        for r in range(1, 6):
            for coeff in product((-1, 0, 1), repeat=r):
                if not any(coeff):
                    continue
                word = {sign*i: sign*c for i, c in enumerate(coeff, 1)
                        for sign in (-1, 1) if c}
                d = sum(c * rho**(r-i) for i, c in word.items())
                price = sum(c * e * rho**abs(i-j) for i, c in word.items()
                            for j, e in word.items())
                loss = 1 - rho**(2*r)
                assert price > 0 and 2*d*d <= price*loss
                if all(c == 0 for c in coeff[:-1]):
                    assert 2*d*d == price*loss
                reduced = 2*d*d / loss
                assert reduced <= price
                for k in (1, 2, 3):
                    cross = sum(c * e * rho**abs(i-j-2*r*k)
                                for i, c in word.items() for j, e in word.items())
                    assert cross == -d*d*rho**(2*r*(k-1))
                cases += 1
    print(f"Odd-word identity and endpoint projections passed {cases} exact tests.")


def hidden():
    print("\nTwo modes, one with physical mass tending to zero")
    print(" 1/a     sum at 0    corr(1)    corr(3)/corr(2)   2a price after propagation")
    for b in (8, 16, 32, 64, 128, 256):
        a = Q(1, b)
        fast, slow = Q(1, 2), 1 - a*a
        weights = (1 - a*a, a*a)

        def moment(n):
            return weights[0] * fast**n + weights[1] * slow**n

        M = weights[0] / (1-fast) + weights[1] / (1-slow)
        assert M == 3 - 2*a*a
        assert moment(2*b) <= (M-1) / (M-1 + 2*b)
        late_ratio = moment(3*b) / moment(2*b)
        price = 2*a * sum(w * r**(2*b) / (1-r*r)
                          for w, r in zip(weights, (fast, slow))) / moment(2*b)
        assert late_ratio > 1 - 2*a and price > b/2
        print(f"{b:4d}   {float(M):10.6f}  {float(moment(b)):10.7f}"
              f"   {float(late_ratio):14.9f}   {float(price):13.6f}")


if __name__ == "__main__":
    polarization()
    mirrors()
    tree()
    gaussian()
    odd_windows()
    hidden()
