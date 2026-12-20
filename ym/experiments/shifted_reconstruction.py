"""Numerical branch test for shift-cube.md.

Compare the actual derivative of the four solved face equations with
the covariant cube block. Find competing roots without using the final
six faces, then impose precisely those six faces by quaternion algebra.
This does not enumerate all roots. The proof of uniqueness of the final
projective answer is the dimension argument, independent of this test.
"""

from collections import defaultdict
from itertools import combinations, product

import numpy as np
from scipy.optimize import least_squares
from scipy.spatial.transform import Rotation
from shifted_walls import expq, inv, rotate

PAIRS = list(combinations(range(4), 2))
TRIPLES = [tuple(i for i in range(4) if i != m) for m in range(4)]
BASIS = np.eye(4)


def mul(a, b):
    a, b = np.broadcast_arrays(a, b)
    x, y = a[..., 1:], b[..., 1:]
    return np.concatenate(
        [
            a[..., :1] * b[..., :1] - np.sum(x * y, axis=-1, keepdims=True),
            a[..., :1] * y + b[..., :1] * x + np.cross(x, y),
        ],
        axis=-1,
    )


def shift(v, *axes):
    return tuple(x - axes.count(i) for i, x in enumerate(v))


def face(U, w, i, j):
    a = mul(U[shift(w, j), i], U[w, j])
    b = mul(U[shift(w, i), j], U[w, i])
    return mul(inv(a), b)


def data(U, w):
    i, j, k = np.array(TRIPLES).T
    X = np.array(
        [[face(U, w, x, y) for x, y in [(a, b), (a, c), (b, c)]] for a, b, c in TRIPLES]
    )
    P, R, T = X.transpose(1, 0, 2)
    A = np.array([face(U, shift(w, c), a, b) for a, b, c in TRIPLES])
    B = np.array([face(U, shift(w, a), b, c) for a, b, c in TRIPLES])
    Q = np.array([face(U, shift(w, b), a, c) for a, b, c in TRIPLES])

    def evaluate(O):
        # Adjoint rotations are enough to solve for the four missing Q's.
        def adj(U, b):
            return np.column_stack((b[:, 0], np.einsum("bij,bj->bi", U, b[:, 1:])))

        Y = adj(O[k].transpose(0, 2, 1), A)
        Z = adj(O[i].transpose(0, 2, 1), B)
        W = mul(mul(mul(mul(inv(T), Y), R), Z), inv(P))
        return adj(O[j], W)

    return evaluate, Q


def derivative(evaluate, L):
    h = 1e-5

    def output(d):
        return evaluate(rotate(mul(expq(d.reshape(4, 3)), L)))

    ref = output(np.zeros(12))
    return np.stack(
        [
            mul(output(d * h) - output(-d * h), inv(ref))[:, 1:].ravel() / (2 * h)
            for d in np.eye(12)
        ],
        axis=1,
    )


def cube(U, w):
    F = np.zeros((4, 3, 4, 3))

    def matrix(i, j, k):
        x = shift(w, k)
        a = mul(U[shift(x, j), i], U[x, j])
        b = mul(U[shift(x, i), j], U[x, i])
        c, d = rotate(np.array([a, b]))
        return c - d

    for m, (i, j, k) in enumerate(TRIPLES):
        F[m, :, i] = matrix(j, k, i)
        F[m, :, j] = -matrix(i, k, j)
        F[m, :, k] = matrix(i, j, k)
    return F.reshape((12, 12))


def candidate(U, w, rng):
    evaluate, Q = data(U, w)
    L = np.stack([U[w, i] for i in range(4)])
    err = np.max(abs(evaluate(rotate(L)) - Q))
    assert err < 1e-13
    det = np.linalg.det(derivative(evaluate, L))
    rel = abs(abs(np.linalg.det(cube(U, w)) / det) - 1)
    assert rel < 1e-6

    def residual(x):
        return (evaluate(Rotation.from_rotvec(x.reshape(4, 3)).as_matrix()) - Q).ravel()

    for _trial in range(80):
        initial = Rotation.random(4, random_state=rng).as_rotvec()
        opt = least_squares(residual, initial.ravel(), method="lm", max_nfev=85)
        if np.linalg.norm(opt.fun) > 1e-10:
            continue
        alt = expq(opt.x.reshape(4, 3) / 2)
        det2 = np.linalg.det(derivative(evaluate, alt))
        if det * det2 < 0:
            contrast = np.linalg.norm(rotate(alt) - rotate(L))
            print(
                f"face error {err:.1e}, Jacobian discrepancy {rel:.1e}, signed determinants {det:+.5g}, {det2:+.5g}, rotation distance {contrast:.3f}"
            )
            return (L, alt)
    raise RuntimeError("opposite sign not found in the initializations")


def remaining(U, v, star):
    mat = np.zeros((6, 4, 4, 4))
    for n, (i, j) in enumerate(PAIRS):
        R = mul(inv(star[j][i]), star[i][j])
        mat[n, :, i] = mul(R, BASIS).T
        mat[n, :, j] = -mul(BASIS, face(U, v, i, j)).T
    _, s, Vh = np.linalg.svd(mat.reshape(-1, 16), full_matrices=False)
    return s, Vh[-1]


def main():
    rng = np.random.default_rng(202612)

    def draw():
        q = rng.normal(size=4)
        return q / np.linalg.norm(q)

    U = defaultdict(draw)
    v = (0, 0, 0, 0)
    for i in range(4):
        _ = U[v, i]
    lists = [candidate(U, shift(v, i), rng) for i in range(4)]
    true = np.stack([U[v, i] for i in range(4)])
    bad = []
    for mask, star in enumerate(product(*lists)):
        s, l = remaining(U, v, star)
        if mask == 0:
            assert s[-1] < 1e-12 and s[-2] > 1e-5
            answer = 2 * l.reshape(4, 4)
            err = np.max(abs(rotate(answer) - rotate(true)))
            print(
                f"consistent singular values at bottom {s[-2]:.5g}, {s[-1]:.5g}, adjoint reconstruction error {err:.1e}"
            )
            assert err < 1e-11
        else:
            bad.append(s[-1])
    print(f"{len(bad)} wrong combinations, smallest singular value {min(bad):.6g}")
    assert min(bad) > 1e-5


if __name__ == "__main__":
    main()
