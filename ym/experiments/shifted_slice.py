"""The spatial curl in shift-slice.md, with independent exact and numeric checks.

Use three group generators in the principal SU(2) subalgebra and the
full adjoint representation on SU(k), then compare a literal spatial
curl with all two-sublattice Fourier blocks on a four-cube in space.
"""

from itertools import product

import numpy as np
import sympy as sp
from scipy.linalg import block_diag, expm, null_space, svdvals
from shifted_information import basis_su


def spin(k):
    j = np.arange(1, k)
    e = np.diag(np.sqrt(j * (k - j)), 1)
    f = e.T
    h = e @ f - f @ e
    t = np.array([e - f, 1j * (e + f), 1j * h]) / 2
    b = basis_su(k)
    ad = np.einsum("aij,mbij->mab", b.conj(), t[:, None] @ b - b @ t[:, None]).real / k
    x, y, z = ad
    np.testing.assert_allclose(x @ y - y @ x, z, atol=1e-12)
    return x, y, z


def cross(b):
    x, y, z = b
    zero = 0 * x
    return np.block([[zero, -z, y], [z, zero, -x], [-y, x, zero]])


def modes(u, v, p):
    def one(j, k, a):
        return cross([a[i] * (u[i] if j == k else v[i]) for i in range(3)])

    return np.block([[one(j, k, (1 - 2 * k) * p) for k in range(2)] for j in range(2)])


def exact():
    e = sp.Matrix([1, 1, 0])
    f = sp.Matrix([0, 0, 1])
    p = sp.Matrix([-1, -1, 1])
    u = sp.Matrix([1, 0, 0])

    def mat(a, b):
        m = p.multiply_elementwise(a).hat()
        n = p.multiply_elementwise(b).hat()
        return m.row_join(-n).col_join(n.row_join(-m))

    proj = sp.diag(e, f)
    pinv = sp.diag(e.hat() / 4, f.hat() / 2)
    a = mat(u, f)
    b = mat(u * 0, u)
    off = sp.Matrix([[0, 1], [1, 0]])
    assert proj.T * a * proj == sp.zeros(2)
    assert proj.T * b * proj == -off
    assert proj.T * a * pinv * a * proj == -off / 2
    assert proj.T * mat(u + f, u * 0) * proj == sp.zeros(2)
    print("parity coefficients checked exactly")


def constant(js, roots):
    x, y, z = js
    n = len(x)
    ker = null_space(z)
    i, j, k = roots
    a = i - 1
    r = (j - 1) / a
    s = (k - 1) / a
    g = (z / i, (x + r * z) / j, (y + s * z) / k)

    def block(t):
        A, B, C = [w * expm(t * v) - np.eye(n) for w, v in zip(roots, g)]
        return B @ np.linalg.solve(A, C) - C @ np.linalg.solve(A, B)

    t = 0.0007
    value = ker.T @ (block(t) - block(-t)) @ ker / (2 * t**3)
    predicted = (1 / j + 1 / k) / a**2 * ker.T @ x @ x @ ker
    return np.linalg.norm(value - predicted) / np.linalg.norm(predicted)


def schur(M, W):
    F = null_space(W.T)
    return W.T @ (M - M @ F @ np.linalg.solve(F.T @ M @ F, F.T @ M)) @ W


def parity(js):
    x, _, z = js
    n = len(x)
    ker = null_space(z)
    p = np.array([-1, -1, 1])
    e = np.kron(np.array([[1], [1], [0]]), np.eye(n))
    f = np.kron(np.array([[0], [0], [1]]), np.eye(n))
    W = block_diag(e, f)

    def block(t):
        r = (expm(t * (x + z)), np.eye(n), expm(t * x))
        s = (expm(t * (x - z)), np.eye(n), expm(-t * x))
        u = [(a + b) / 2 for a, b in zip(r, s)]
        v = [(a - b) / 2 for a, b in zip(r, s)]
        return modes(u, v, p) - block_diag(*2 * [cross([np.eye(n)] * 3)])

    t = 0.0001
    M = schur(block(t), W)
    N = schur(block(-t), W)
    first = np.kron([[0, -1], [-1, 0]], z)
    second = np.kron([[0, 0.5], [0.5, 0]], ker.T @ x @ x @ ker)
    H = block_diag(ker, ker)
    r = H.T @ (M + N) @ H / (2 * t**2)
    return max(
        np.linalg.norm((M - N) / (2 * t) - first) / np.linalg.norm(first),
        np.linalg.norm(r - second) / np.linalg.norm(second),
    )


def literal(rng):
    x, y, z = spin(2)
    n = 4
    m = 3 * n**3
    I = np.eye(3)
    g = np.arange(n**3).reshape((n, n, n))
    odd = np.sum(np.indices(g.shape), axis=0).ravel() % 2
    rot = np.array(
        [
            [expm(a * x + b * y + c * z) for a, b, c in rng.normal(size=(3, 3))]
            for j in range(2)
        ]
    )
    D = []
    for i in range(3):
        block = -np.eye(m)
        for t, j in enumerate(np.roll(g, -1, axis=i).ravel()):
            block[3 * t : 3 * t + 3, 3 * j : 3 * j + 3] += rot[odd[t], i]
        D.append(block)
    s = svdvals(cross(D))
    B = block_diag(*2 * [cross([I, I, I])])
    blocks = []
    for a in product(range(n // 2), range(n), range(n)):
        p = np.exp(2j * np.pi * np.array(a) / n)
        blocks.extend(svdvals(modes(rot.mean(axis=0), (rot[0] - rot[1]) / 2, p) - B))
    err = max(abs(np.sort(blocks) - np.sort(s)))
    print(
        f"literal {n}^3 matrix of size {len(s)}, minimum singular value {min(s):.7f}, Fourier error {err:.1e}"
    )
    assert err < 2e-12 and min(s) > 1e-8


def main():
    exact()
    for k in range(2, 7):
        js = spin(k)
        roots = [np.exp(1j * np.array([1.2, 0.8, -1.7])), (-1, 1, 1), (1j, 1j, 1)]
        error = max(constant(js, r) for r in roots)
        q = parity(js)
        s = min(svdvals(cross(js)))
        print(
            f"SU({k}) minimum at zero {s:.6f}, relative errors {error:.1e} (ordinary), {q:.1e} (parity)"
        )
        assert s > 0.5 and q < 1e-4 and error < 1e-4
    literal(np.random.default_rng(42))


if __name__ == "__main__":
    main()
