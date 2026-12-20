"""Direct tests of the Wilson path brackets in shift-link-groups.md.

Compute the bracket in the original three independent link variables.
Test the contraction, mixed face derivatives, projections, and incidence.
The full signed estimates are analytic.
"""

from itertools import combinations

import numpy as np
from scipy.linalg import block_diag, expm
from shifted_information import basis_su


def adj(x):
    return np.swapaxes(x.conj(), -1, -2)


def comm(a, b):
    return a @ b - b @ a


def norm2(a):
    return np.sum(abs(a) ** 2, axis=(-1, -2)) / a.shape[-1]


def standardize(g):
    g = np.array(g, complex)
    gram = np.einsum("aij,bij->ab", g.conj(), g).real / g.shape[-1]
    return np.linalg.solve(np.linalg.cholesky(gram), g.reshape(len(g), -1)).reshape(
        g.shape
    )


def adjoint(g):
    return np.einsum("aij,kbij->kab", g.conj(), comm(g[:, None], g)).real / g.shape[-1]


def models():
    for n in range(2, 7):
        yield f"SU({n})", basis_su(n)
    s = basis_su(2)
    a = adjoint(s)
    yield "SO(3)", a
    yield "SU(2) rep 2+3+1", [block_diag(x, y, 0) for x, y in zip(s, a)]
    # Lie algebra sp(2) in complex dimension 4.
    A = list(basis_su(2)) + [1j * np.eye(2)]
    S = [
        np.array([[1, 0], [0, 0]]),
        np.array([[0, 1], [1, 0]]),
        np.array([[0, 0], [0, 1]]),
    ]
    su = [block_diag(x, x.conj()) for x in A]
    for b in S:
        for t in (b, 1j * b):
            su.append(np.block([[np.zeros_like(t), t], [-t.conj(), np.zeros_like(t)]]))
    yield "Sp(2)", su


def three(g, rng):
    g = standardize(g)
    n = g.shape[-1]
    matrix = np.reshape(np.eye(n * n), (-1, n, n)) * np.sqrt(n)
    matrix = np.concatenate([matrix, 1j * matrix])

    def random_color():
        a = rng.normal(size=len(g))
        return np.einsum("i,ijk->jk", a / np.linalg.norm(a), g)

    def coordinates(h):
        return np.einsum("...ij,aij->...a", h, g.conj()).real / n

    def project(h):
        return np.einsum("...a,aij->...ij", coordinates(h), g)

    a = random_color()
    op = norm2(a @ g).sum()
    c = norm2(comm(a, g)).sum()
    assert c < 4 * op
    r = np.arange(1, 4)
    weights = 6 * r * op - r**2 * c / 2
    assert (
        min(
            max(abs(weights[0] - weights[2]), abs(weights[1] - weights[2])),
            abs(weights[0] - weights[1]),
        )
        > 1e-8
    )
    u = np.array([expm(random_color()) for _ in range(3)])

    # Directional derivative against each of the three left velocities.
    def field(v, u):
        x, y, z = np.moveaxis(u, -3, 0)
        return np.stack(
            [
                project(v @ adj(x @ y @ z)),
                project(adj(x) @ v @ adj(y @ z)),
                project(adj(x @ y) @ v @ adj(z)),
            ],
            axis=-3,
        )

    def move(v, w):
        step = 3e-6
        tangent = field(v, u) @ u
        return (field(w, u + step * tangent) - field(w, u - step * tangent)) / (
            2 * step
        )

    v, w = matrix, a @ matrix
    # Invariant fields with left velocities contribute a minus sign.
    bracket = (move(v, w) - move(w, v) - comm(field(v, u), field(w, u))).sum(0)
    x, y, _ = u
    p, q, r = bracket
    observed = np.array(
        [p, p + x @ q @ adj(x), p + x @ q @ adj(x) + (x @ y) @ r @ adj(x @ y)]
    )
    expected = weights[:, None, None] * a
    error = np.max(abs(expected - observed))
    assert error < 3e-7
    # Rank of all mixed readings across the face. First and second
    # derivatives can fail for a reducible representation. Include more.
    basis = g
    rank = 0
    p, q = expm(random_color()), expm(random_color())
    for k in range(1, 6):
        lhs = basis[:, None] @ g @ p
        rhs = basis @ q
        x1 = np.einsum("auij,bji->abu", lhs, rhs).real / n
        x2 = np.einsum("aij,buji->abu", basis @ p, basis[:, None] @ g @ q).real / n
        d = np.concatenate([x1, x2], axis=2).reshape(-1, 2 * len(g))
        rank = np.linalg.matrix_rank(d, tol=1e-9)
        if rank == 2 * len(g):
            break
        words = np.concatenate([basis, (basis[:, None] @ g).reshape(-1, n, n)])
        out = np.c_[
            words.real.reshape(len(words), -1), words.imag.reshape(len(words), -1)
        ]
        _, s, h = np.linalg.svd(out, full_matrices=False)
        h = h[s > 1e-10]
        basis = (h[:, : n * n] + 1j * h[:, n * n :]).reshape(-1, n, n)
    assert rank == 2 * len(g)
    return weights, error, rank, k


def incidence(n):
    def offset(x, i):
        u = np.array(x)
        u[abs(i) - 1] += np.sign(i)
        return tuple(u % n)

    def edge(x, i):
        return (x, i) if i > 0 else (offset(x, i), -i)

    dirs = [s * i for i in range(1, 5) for s in (-1, 1)]
    x = (0, 0, 0, 0)
    # Check all signs and all orientations of the shared edge, including
    # translated stencils that wrap through the coordinate cut.
    count = 0
    for d in dirs:
        y = offset(x, d)
        steps = [m for m in dirs if abs(m) != abs(d)]
        tri = {m: (edge(x, m), edge(offset(x, m), d), edge(y, m)) for m in steps}
        assert len({e for t in tri.values() for e in t}) == 18

        def faces(e):
            p, i = e
            return {
                frozenset([e, edge(p, j), edge(offset(p, i), j), edge(offset(p, j), i)])
                for j in dirs
                if abs(i) != abs(j)
            }

        for m, l in combinations(steps, 2):
            if abs(m) == abs(l):
                continue
            left = set.union(*(faces(e) for e in tri[m][:2]))
            right = set.union(*(faces(e) for e in tri[l][:2]))
            assert len(left & right) == 1
            face = next(iter(left & right))
            assert face == {
                edge(x, m),
                edge(x, l),
                edge(offset(x, m), l),
                edge(offset(x, l), m),
            }
            count += 1
    print(f"L={n} crossing faces {count} of {count}")


def main():
    rng = np.random.default_rng(2160)
    for n in (4, 5, 8):
        incidence(n)
    print("group             weights                      max error    rank depth")
    for name, g in models():
        weights, err, rank, k = three(g, rng)
        print(
            f"{name:17s} "
            + " ".join(f"{x:8.3f}" for x in weights)
            + f"    {err:9.2e}    {rank:3d} {k:3d}"
        )


if __name__ == "__main__":
    main()
