"""Nine finite-amplitude readings in shift-running.md.

Tests the bare Wilson action and a manufactured gauge-invariant path
action with longer transports and two-, three- and four-slot terms.
The second test is a check of the cancellation for the algebraic
class, not an implementation of the published RG trajectory.
"""

from itertools import combinations

import numpy as np


def star(a):
    return a.conj().swapaxes(-2, -1)


def trace(a):
    return np.trace(a, axis1=-2, axis2=-1) / a.shape[-1]


def pair(a, b):
    return np.real(np.conj(a) * b).sum(axis=(-1, -2)) / a.shape[-1]


def algebra(a):
    a = (a - star(a)) / 2
    return a - np.eye(a.shape[-1]) * trace(a)[..., None, None]


def expm(a):
    values, q = np.linalg.eigh(-1j * a)
    return (q * np.exp(1j * values)[..., None, :]) @ star(q)


def plaq(u, i, j):
    a = u[i] @ np.roll(u[j], -1, axis=i)
    b = u[j] @ np.roll(u[i], -1, axis=j)
    return a @ star(b)


def forward(v, u, i):
    return u[i] @ np.roll(v, -1, axis=i) @ star(u[i])


def densities(u, beta):
    # Return the two negative log likelihoods per site, up to constants.
    identity = np.eye(u.shape[-1])
    bare = path = loop = 0.0
    f = {}
    for i, j in combinations(range(4), 2):
        p = plaq(u, i, j)
        bare += np.mean(pair(p - identity, p - identity)) / 2
        q = f[i, j] = algebra(p)
        w = forward(forward(q, u, i), u, j)
        # 0.36 + (0.25 + 0.55)^2 = 1.
        t = 0.25 * q + 0.55 * w
        path += np.mean(pair(t, t) + 0.3 * pair(q, q) ** 2) / 2
        loop += np.mean(pair(w - q, w - q)) / 7
    a, b, c = f[0, 1], f[0, 2], f[1, 2]
    path += 0.13 * np.mean(pair(a @ b - b @ a, c))
    return np.array([beta * bare, beta * (0.36 * bare + path) + loop])


def gauge(u, k):
    return np.stack([k @ u[i] @ star(np.roll(k, -1, axis=i)) for i in range(4)])


def run(n, rng):
    def draw(*shape):
        s = (*shape, n, n)
        return algebra(rng.normal(size=s) + 1j * rng.normal(size=s)) / np.sqrt(n)

    x = draw(4)
    a = draw(4, 3, 3, 3, 3)
    c = 0.0
    for i, j in combinations(range(4), 2):
        v = x[i] @ x[j] - x[j] @ x[i]
        c += pair(v, v) / 2
    u, k = expm(a), expm(draw(3, 3, 3, 3))
    np.testing.assert_allclose(densities(u, 1), densities(gauge(u, k), 1), rtol=2e-13)
    # Parallel scales chosen so that B^(-1/2) falls by a factor four.
    errors = []
    print(f"SU({n}), c_X={c:.5f}")
    print("B           direct error (bare/path)      extrapolated error (bare/path)")
    for level in range(3, 8):
        scale = 16.0**level
        beta = 0.7 * scale + 1
        h = scale ** (-0.25)
        w = expm(h * h * a)
        obs = []
        for j in (1, 2, 3):
            y = np.linalg.matrix_power(w, j)
            z = np.sqrt(j) * h
            b = expm(z * x)[:, None, None, None, None]
            readings = (densities(y @ b, beta) + densities(y @ star(b), beta)) / 2
            obs.append((readings - densities(y, beta)) / (z**4 * c))
        folded = 3 * obs[0] - 3 * obs[1] + obs[2]
        errors.append(abs(folded - beta))
        print(f"{scale:10.0f}   {obs[0][0]-beta:11.4e} {obs[0][1]-beta:11.4e}"
              f"         {folded[0]-beta:11.4e} {folded[1]-beta:11.4e}")
    # Leading residual may cross zero. Compare in the asymptotic range.
    assert np.all(errors[-1] < errors[-3] / 10)
    assert np.all(errors[-1] < 2e-2)


if __name__ == "__main__":
    rng = np.random.default_rng(81453367)
    for n in (2, 3, 4, 5, 6):
        run(n, rng)

