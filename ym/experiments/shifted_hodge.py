"""Numerical checks of shift-hodge.md. The decay bounds are on paper.

Check the incoming cube signs against direct covariant differences and the
derivatives of actual SU(2) plaquettes. Also examine a principal triple in
several matrix sizes and the determinant response to two separated cuts.
"""

from itertools import combinations

import numpy as np
from scipy.linalg import cho_solve, cholesky
from shifted_information import basis_su
from shifted_logarithm import multiply
from shifted_walls import expq, inv, rotate


def principal(n):
    k = np.arange(1, n)
    e = np.diag(np.sqrt(k * (n - k)), 1)
    f = e.T
    h = e @ f - f @ e
    t = np.array([e - f, 1j * (e + f), 1j * h]) / 2
    b = basis_su(n)
    ad = np.einsum("aij,mbij->mab", b.conj(), t[:, None] @ b - b @ t[:, None]).real / n
    p, q, r = ad
    zero = np.zeros_like(p)
    a = np.block(
        [[zero, -p, -q, -r], [p, zero, -r, q], [q, r, zero, -p], [r, -q, p, zero]]
    )
    err = np.max(np.abs(a @ a - a + np.kron(np.eye(4), p @ p + q @ q + r @ r)))
    spectrum = np.linalg.eigvalsh(a)
    predicted = np.sort(
        [
            x
            for j in range(1, n)
            for x, mult in ((-j, 4 * (j + 1)), (j + 1, 4 * j))
            for _ in range(mult)
        ]
    )
    np.testing.assert_allclose(spectrum, predicted, atol=1e-12)
    assert err < 1e-12
    print(
        f"SU({n}) dimension {len(a):3d} minimum magnitude {min(abs(spectrum)):.8f} "
        f"square error {err:.1e}"
    )
    return a


def grid(n):
    g = np.arange(n**4).reshape([n] * 4)
    return tuple(
        np.array([np.roll(g, step, axis=i).ravel() for i in range(4)])
        for step in (-1, 1)
    )


def pencil(U, plus, minus):
    """Four blocks at each site. This constructs no discrete derivatives."""
    a = np.zeros((plus.shape[1], 4, 3, 4, 3))

    def turn(i, j, x):
        return U[i, x] @ U[j, plus[i, x]] - U[j, x] @ U[i, plus[j, x]]

    for m in range(4):
        i, j, k = [x for x in range(4) if x != m]
        x = minus[k, minus[j, minus[i]]]
        a[:, m, :, i] = (-1) ** m * turn(j, k, x)
        a[:, m, :, j] = (-1) ** (m + 1) * turn(i, k, x)
        a[:, m, :, k] = (-1) ** m * turn(i, j, x)
    return a.reshape(-1, 12, 12)


def differential(n, rng):
    plus, minus = grid(n)
    sites = n**4
    q = rng.normal(size=(4 * sites, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    U = rotate(q).reshape(4, sites, 3, 3)
    h = rng.normal(size=(4, sites, 3))

    def diff(i, v):
        return np.einsum("nab,nb->na", U[i], v[plus[i]]) - v

    def plaquette(u, i, j):
        u = u.reshape(4, sites, 4)
        p = multiply(u[i], u[j, plus[i]])
        r = multiply(u[j], u[i, plus[j]])
        return multiply(inv(p), r), p

    dt = 1e-5
    qp, qm = (multiply(expq(t * h.reshape(-1, 3)), q) for t in (dt, -dt))
    first = {}
    err = 0.0
    for i, j in combinations(range(4), 2):
        v, p = plaquette(q, i, j)
        dv = (plaquette(qp, i, j)[0] - plaquette(qm, i, j)[0]) / (2 * dt)
        curl = -np.einsum("nab,nb->na", rotate(p), multiply(dv, inv(v))[:, 1:])
        first[i, j] = diff(i, h[j]) - diff(j, h[i])
        err = max(err, np.max(abs(curl - first[i, j])))
    second = []
    for m in range(4):
        i, j, k = [x for x in range(4) if x != m]
        out = diff(i, first[j, k]) - diff(j, first[i, k]) + diff(k, first[i, j])
        second.append((-1) ** m * out[minus[k, minus[j, minus[i]]]])
    y = np.stack(second, axis=1).reshape(sites, -1)
    x = np.stack([h[i, minus[i]] for i in range(4)], axis=1).reshape(sites, -1)
    a = pencil(U, plus, minus)
    residual = np.max(abs(y - np.einsum("nij,nj->ni", a, x)))
    recovery = np.max(abs(np.linalg.solve(a, y[..., None])[..., 0] - x))
    assert err < 2e-8 and residual < 5e-14 and recovery < 1e-7
    print(
        f"L={n} first derivative error {err:.1e} cube error {residual:.1e} "
        f"recovery error {recovery:.1e}"
    )
    return U, plus, minus


def flat(a):
    plus, minus = grid(3)
    xyz = np.indices([3] * 4).reshape(4, -1)
    # P = i sigma_2/2, Q = i sigma_1/2, R = i sigma_3/2 in basis_su(2).
    p, q, r = np.eye(3) / 2
    t = (xyz == 1)[:, :, None].astype(float)
    g = np.stack(
        [t[0] * p * 0, t[0] * p + t[3] * q, t[0] * q + t[1] * r, t[0] * r + t[2] * p]
    )

    def at(s):
        u = rotate(expq(s * g.reshape(-1, 3))).reshape(4, 81, 3, 3)
        return pencil(u, plus, minus)[40]

    dt = 1e-5
    err = np.max(abs((at(dt) - at(-dt)) / (2 * dt) + a))
    assert err < 1e-8
    print(f"flat witness derivative sign and block error {err:.1e}")


def cuts(U, plus, minus, n):
    """Compare two distant differentiated cuts to a single finite twist."""
    sites = n**4
    m = 3 * sites
    ind = np.arange(sites)
    ii = (3 * ind[:, None] + np.arange(3))[:, :, None]
    b = np.zeros((4, m, m))
    for j in range(4):
        b[j, ii, (3 * plus[j, :, None] + np.arange(3))[:, None, :]] = U[j]
    h = np.zeros((4, m, 4, m))
    for j in range(4):
        h[j, :, j] = 8 * np.eye(m) - b.sum(0) - b.sum(0).T
        for k in range(j):
            c = b[j] @ b[k].T - b[k].T @ b[j]
            h[j, :, k], h[k, :, j] = c, c.T
    h = h.reshape(4 * m, 4 * m)
    # Each incoming vertex, rather than the tail of a link, defines its time.
    ends = np.repeat(plus.reshape(-1) % n, 3)

    def forward(t):
        return np.where((ends[:, None] == t) & (ends == (t + 1) % n), h, 0)

    d, e = forward(n - 1), forward(n // 2 - 1)
    c = cholesky(h)

    def deriv(x):
        return cho_solve((c, False), x - x.T)

    analytic = np.einsum("ij,ji", deriv(d), deriv(e))

    def angle(t):
        v = (np.exp(1j * t) - 1) * d
        return (
            2
            * np.log(
                (cholesky(h + v + v.conj().T).diagonal() / c.diagonal()).real
            ).sum()
        )

    delta = 0.025
    estimate = 2 * (16 * angle(delta / 2) - angle(delta)) / (3 * delta**2)
    assert abs(estimate - analytic) < 2e-7
    print(f"mixed cut trace {analytic:.8f} single cut finite difference {estimate:.8f}")


if __name__ == "__main__":
    flat(principal(2))
    for k in range(3, 7):
        principal(k)
    rng = np.random.default_rng(41110)
    cuts(*differential(3, rng), 3)
    for k in (4, 6):
        differential(k, rng)
