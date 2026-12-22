from collections import defaultdict
from itertools import pairwise, product
from math import exp, pi, sqrt

import numpy as np
import sympy as sp

rng = np.random.default_rng(1280926)
axes = np.eye(3)
basis = np.column_stack([np.zeros(3), axes / 2])
one = np.array([1.0, 0.0, 0.0, 0.0])
inv = np.array([1.0, -1.0, -1.0, -1.0])


def mul(p, q):
    a, b, c, d = p
    x, y, z, t = q
    return np.array(
        [
            a * x - b * y - c * z - d * t,
            a * y + b * x + c * t - d * z,
            a * z + c * x + d * y - b * t,
            a * t + d * x + b * z - c * y,
        ]
    )


def word(qs):
    q = one
    for p in qs:
        q = mul(q, p)
    return q


def comm(p, q):
    diff = np.r_[0.0, 2 * np.cross(p[1:], q[1:])]
    return one + word((diff, inv * p / (p @ p), inv * q / (q @ q)))


def group(x):
    theta = np.linalg.norm(x) / 2
    return np.r_[np.cos(theta), 0.5 * np.sinc(theta / pi) * x]


def adj(q):
    return np.column_stack([2 * word((q, g, q * inv))[1:] for g in basis])


def invariants():
    x = sp.Matrix(3, 3, sp.symbols("x:9"))
    a, b, c = (x[:, i] for i in range(3))
    cof = sp.Matrix.hstack(b.cross(c), c.cross(a), a.cross(b))
    gram = x.T * x
    assert (cof.T * cof - gram.adjugate()).applyfunc(sp.expand).is_zero_matrix
    assert sp.expand(cof[:, 2].dot(a.cross(cof[:, 1])) - x.det() * a.dot(a)) == 0
    n, h = sp.symbols("N h", positive=True)
    s = h ** sp.Rational(1, 3) * sp.sqrt(2 * n)
    assert sp.simplify(h**2 / s**2 - s**4 / (8 * n**3)) == 0
    assert sp.simplify(2 * h**2 / s**2 - h ** sp.Rational(4, 3) / n) == 0
    print(
        "Exact polynomial checks passed for the orbit coordinates and both slow coefficients."
    )


def shift(x, i, n, sign=1):
    y = list(x)
    y[i] = (y[i] + sign) % n
    return tuple(y)


def star(x, n):
    return [(x, i) for i in range(3)] + [(shift(x, i, n, -1), i) for i in range(3)]


def geometry(n):
    u = (0, 0, 0)
    e = u, 0
    v = shift(u, 0, n)
    near = (set(star(u, n)) | set(star(v, n))) - {e}
    ends = set()
    for x, i in near:
        ends.update([x, shift(x, i, n)])
    ends -= {u, v}
    assert len(near) == len(ends) == 10
    budgets = []
    for w in ends:
        tail = set(star(w, n)) - near
        assert len(tail) == 5
        budgets.append(
            sum(int(x in ends) + int(shift(x, i, n) in ends) for x, i in tail)
        )
    assert sorted(budgets) == [5, 5] + [6] * 8


def plaquette(x, i, j, n):
    return [
        ((x, i), 1),
        ((shift(x, i, n), j), 1),
        ((shift(x, j, n), i), -1),
        ((x, j), -1),
    ]


def hessian(n):
    qs = {}
    grad = defaultdict(lambda: np.zeros(3))
    H = defaultdict(lambda: np.zeros((3, 3)))
    for x in product(range(2), repeat=3):
        for i, j in ((0, 1), (1, 2), (2, 0)):
            face = plaquette(x, i, j, n)
            for e, _ in face:
                if e not in qs:
                    q = rng.normal(size=4)
                    qs[e] = q / np.linalg.norm(q)
            coeff = rng.normal()
            links = [qs[e] if s == 1 else qs[e] * inv for e, s in face]
            first = [
                [mul(g, qs[e]) if s == 1 else mul(g, qs[e]) * inv for g in basis]
                for e, s in face
            ]
            p = word(links)[0]
            for k, (e, _) in enumerate(face):
                H[e, e] -= coeff * p * axes / 4
                for a in range(3):
                    v = links.copy()
                    v[k] = first[k][a]
                    grad[e][a] += coeff * word(v)[0]
                    for l in range(k):
                        d = face[l][0]
                        for b in range(3):
                            w = v.copy()
                            w[l] = first[l][b]
                            z = coeff * word(w)[0]
                            H[e, d][a, b] += z
                            H[d, e][b, a] += z
    Q = sum(g @ g for g in grad.values())
    diag = sum(np.sum(H[e, e] ** 2) for e in qs)
    near = sum(
        np.sum(z * z)
        for (e, d), z in H.items()
        if e != d and {e[0], shift(*e, n)} & {d[0], shift(*d, n)}
    )
    far = sum(np.sum(z * z) for (e, d), z in H.items() if e != d) - near
    assert near >= Q / 3 + 2 * diag / 5 and 6 * far >= near
    err = 0.0
    vertices = {x for x, _ in qs} | {shift(*e, n) for e in qs}
    for x in vertices:
        incident = star(x, n)
        O = [axes if e[0] == x else -adj(qs.get(e, one)) for e in incident]
        g = np.array([o.T @ grad[e] for e, o in zip(incident, O)])
        err = max(err, np.linalg.norm(g.sum(0)))
        for i, e in enumerate(incident):
            row = sum(O[i].T @ H[e, d] @ o for d, o in zip(incident, O))
            J = np.array([[g[i] @ np.cross(a, b) / 2 for b in axes] for a in axes])
            err = max(err, np.linalg.norm(row - J))
    assert err < 2e-13
    print(
        f"N={n}  derivative error {err:.2e}  near/(Q/3+2D/5)={near / (Q / 3 + 2 * diag / 5):.5f}"
        f"  6*far/near={6 * far / near:.5f}"
    )


def frequencies(n, phi):
    terms = [4 * np.sin((2 * pi * np.arange(n) + p) / (2 * n)) ** 2 for p in phi]
    return np.sqrt(
        terms[0][:, None, None] + terms[1][None, :, None] + terms[2][None, None, :]
    )


def curl_matrix(n, phi):
    pts = list(product(range(n), repeat=3))
    idx = {x: j for j, x in enumerate(pts)}
    ds = []
    for i in range(3):
        t = np.zeros((len(pts), len(pts)))
        for x in pts:
            t[idx[x], idx[shift(x, i, n)]] = 1.0
        ds.append(np.kron(t, adj(group(phi[i] * axes[2] / n))) - np.eye(3 * n**3))
    a, b, c = ds
    z = np.zeros_like(a)
    return np.block([[z, -c, b], [c, z, -a], [-b, a, z]])


def spectra():
    bound = exp(-8 / pi**2) + (1 + 2 / (exp(8) - 1)) ** 3 - 1
    assert bound < 0.5
    print(f"Upper bound for twisted heat trace on the chosen tail {bound:.8f}")
    for phi in [np.zeros(3), np.array([0.3, -1.7, pi])]:
        n = 5
        curl = curl_matrix(n, phi)
        actual = np.linalg.eigvalsh(curl.T @ curl)
        expected = np.sort(
            np.concatenate(
                [np.zeros(3 * n**3)]
                + [
                    np.repeat(frequencies(n, p).ravel() ** 2, 2)
                    for p in (phi, -phi, 0 * phi)
                ]
            )
        )
        err = np.max(abs(actual - expected))
        rank = np.count_nonzero(actual > 1e-8)
        assert err < 1e-11 and rank == 6 * n**3 - (6 if not phi.any() else 2)
        print(
            f"N=5  adjoint twist {phi.round(5)}  positive modes {rank}  squared-frequency error {err:.2e}"
        )
    for n in (5, 6, 9, 16, 32):
        s0 = frequencies(n, np.zeros(3)).sum()
        margin = []
        for phi in list(rng.uniform(-pi, pi, size=(128, 3))) + [
            np.array([x, 0, 0]) for x in (0.001, 0.1, 0.5, 1.0, pi)
        ]:
            gap = sqrt(2) * (frequencies(n, phi).sum() - s0)
            margin.append(n * gap / min(1, np.linalg.norm(phi)))
        assert min(margin) >= 1 / (2 * sqrt(pi))
        print(
            f"N={n:2d}  e_N/N^3={3 * s0 / (sqrt(2) * n**3):.8f}"
            f"  min N*(e(phi)-e_N)/min(1,r) on 133 twists {min(margin):.7f}"
        )


def loops():
    X = np.array([[0.7, 0.3, 0.4], [-0.5, 0.8, 0.2], [0.2, -0.3, 0.9]])
    p, q = group(X[0]), group(X[1])
    assert np.linalg.norm(comm(p, q) - word((p, q, inv * p, inv * q))) < 1e-14
    n = 5
    Y = rng.normal(size=(3, n, 3)) / sqrt(n)
    B = np.array([np.cross(X[(i + 1) % 3], X[(i + 2) % 3]) for i in range(3)])
    exact = np.r_[(B @ B.T).ravel(), np.linalg.det(X) * (X[0] @ X[0])]
    errors = []
    for h in (1e-6, 1e-12, 1e-18, 1e-24):
        L = [
            word(group(sqrt(2) * h ** (1 / 3) * X[i] / n + sqrt(h) * y) for y in Y[i])
            for i in range(3)
        ]

        def observe(Q, h):
            C = [comm(Q[(i + 1) % 3], Q[(i + 2) % 3]) for i in range(3)]
            D = comm(Q[0], C[1])
            v = np.array(C)[:, 1:]
            return np.r_[
                ((v @ v.T) / h ** (4 / 3)).ravel(),
                v[2] @ D[1:] / (sqrt(2) * h ** (5 / 3)),
            ]

        measured = observe(L, h)
        for signs in product([-1, 1], repeat=3):
            assert np.array_equal(
                measured, observe([s * l for s, l in zip(signs, L)], h)
            )
        err = np.linalg.norm(measured - exact)
        errors.append(err)
        print(
            f"h={h:.0e}  error in loop readings {err:.5e}  all eight seam signs agree"
        )
    assert all(b < 0.2 * a for a, b in pairwise(errors)) and errors[-1] < 0.005


def forest_test(n):
    vertices = list(product(range(n), repeat=3))
    edges = [(x, i) for x in vertices for i in range(3) if x[i] + 1 < n]
    idx = {e: k for k, e in enumerate(edges)}
    points = {x: j for j, x in enumerate(vertices)}
    paths, tree = {}, set()
    for x in vertices:
        path = []
        u = (0, 0, 0)
        for i in range(3):
            for _ in range(x[i]):
                path.append(idx[u, i])
                u = shift(u, i, n)
        assert u == x
        paths[x] = path
        tree.update(path)
    chords = sorted(set(range(len(edges))) - tree)
    diff = np.zeros((len(edges), len(vertices)), dtype=int)
    constants = np.zeros((len(edges), 3), dtype=int)
    for k, (x, i) in enumerate(edges):
        diff[k, points[shift(x, i, n)]] = 1
        diff[k, points[x]] = -1
        constants[k, i] = 1
    T = np.zeros((len(chords), len(edges)), dtype=int)
    words = []
    for r, k in enumerate(chords):
        x, i = edges[k]
        there = paths[x] + [k]
        back = paths[shift(x, i, n)]
        T[r, there] += 1
        T[r, back] -= 1
        words.append((there, back))
    assert np.array_equal(T[:, chords], np.eye(len(chords)))
    assert not (T @ diff).any() and not (T @ constants).any()
    assert len(tree) == len(vertices) - 1
    U = T.T @ np.linalg.inv(T @ T.T)
    assert np.linalg.norm(T @ U - np.eye(len(T))) < 1e-10
    assert np.linalg.norm(U, 2) <= 1 + 1e-10
    assert np.linalg.norm(diff.T @ U) + np.linalg.norm(constants.T @ U) < 1e-10
    h = 1e-9
    y = U @ rng.normal(size=(len(chords), 3)) * sqrt(h)
    a = y + constants @ rng.normal(size=(3, 3)) * (sqrt(2) * h ** (1 / 3) / n)
    links = [group(v) for v in a]
    actual = np.array(
        [
            mul(word(links[i] for i in first), inv * word(links[i] for i in last))
            for first, last in words
        ]
    )
    v = actual[:, 1:]
    lengths = np.linalg.norm(v, axis=1)
    logs = (2 * np.arctan2(lengths, actual[:, 0]) / lengths)[:, None] * v
    adjusted = y + U @ (logs - T @ y)
    err = np.max(np.abs(actual - np.array([group(x) for x in T @ adjusted])))
    assert err < 1e-12
    print(
        f"N={n}  forest chords {len(chords)}  right inverse norm {np.linalg.norm(U, 2):.5f}"
        f"  nonlinear reconstruction error {err:.2e}"
    )


if __name__ == "__main__":
    invariants()
    for n in range(5, 66):
        geometry(n)
    print("Every outer-row graph budget passes for sides 5 through 65.")
    hessian(5)
    hessian(6)
    spectra()
    loops()
    forest_test(5)
