"""Check the exact single-link construction of shift-bracket.md in SU(2).

All fields live on a periodic four-dimensional lattice. The checks include
the density along every intermediate segment, with the cyclic ordering
chosen from the initial energy derivatives and corrected by conjugation.
"""

from itertools import combinations

import numpy as np
from shifted_hodge import grid
from shifted_logarithm import multiply
from shifted_walls import expq, inv, rotate


def product(x, y, *rest):
    x, y = np.broadcast_arrays(x, y)
    v = multiply(x.reshape(-1, 4), y.reshape(-1, 4)).reshape(x.shape)
    return product(v, *rest) if rest else v


def exp(a):
    return expq(a[None])[0]


def face(plus, m, i, j, v):
    x = m[j, v]
    return (i, x), (j, x), (j, plus[i, x]), (i, v)


def arc(u, p, a, t):
    A, B, C, E = p
    g = exp(t * a)
    k = product(u[B], g, inv(u[B]))
    out = u.copy()
    out[A] = product(k, u[A])
    out[B] = product(u[B], inv(g))
    out[C] = product(inv(u[A]), k, u[A], u[C])
    out[E] = product(inv(g), u[E])
    return out


def energy(u):
    return sum(
        np.sum(1 - product(u[i], u[j, plus[i]], inv(u[i, plus[j]]), inv(u[j]))[:, 0])
        for i, j in combinations(range(4), 2)
    )


def test(u, p, q, a, b, t, correct):
    g, h = exp(t * a), exp(t * b)
    k = product(h, g, inv(h), inv(g))
    moves = [(p, a), (q, b), (p, -a), (q, -b)]
    dt = 1e-5
    ds = [
        (energy(arc(u, r, w, dt)) - energy(arc(u, r, w, -dt))) / (2 * dt)
        for r, w in moves[:2]
    ]
    # Highest predicted action then traverse the same cycle from there.
    start = int(np.argmax([0, ds[0], sum(ds), ds[1]])) if correct else 0
    prefix = np.array([1.0, 0, 0, 0])
    for _, w in moves[:start]:
        prefix = product(exp(-t * w), prefix)
    change = rotate(inv(prefix)[None])[0]
    v = u.copy()
    largest = 0.0
    init = energy(u)
    for r, w in moves[start:] + moves[:start]:
        for s in np.linspace(t / 8, t, 8):
            tmp = arc(v, r, change @ w, s)
            largest = max(largest, energy(tmp) - init)
        v = tmp
    expected = u.copy()
    expected[p[3]] = product(k, u[p[3]])
    return np.max(abs(v - expected)), largest / t**2, start


def generators(u, p, a):
    A, B, C, E = p

    def R(x):
        return rotate(u[x][None])[0]

    h = np.zeros(u.shape[:-1] + (3,))
    h[A], h[B], h[C], h[E] = R(B) @ a, -R(B) @ a, R(A).T @ R(B) @ a, -a
    return h


if __name__ == "__main__":
    rng = np.random.default_rng(41130)
    plus, minus = grid(3)
    U = rng.normal(size=(4, 81, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    colors = rng.normal(size=(12, 3))
    colors /= np.linalg.norm(colors, axis=1, keepdims=True)
    p, q = (face(plus, minus, 0, j, 4) for j in (1, 2))
    t = 1e-5
    H = rng.normal(size=(4, 81, 3))
    err = 0.0
    for a in colors:
        X = generators(U, p, a)
        dv = (arc(U, p, a, t) - arc(U, p, a, -t)) / (2 * t)
        vel = product(dv, inv(U))[..., 1:]
        err = max(err, np.max(abs(vel - X)))
        A, B, C, E = p

        def rot(x):
            return rotate(U[x][None])[0]

        curl = H[A] - H[B] + rot(A) @ H[C] - rot(B) @ H[E]
        assert abs(np.sum(X * H) - curl @ rot(B) @ a) < 1e-12
    assert err < 1e-9
    print(f"velocity error {err:.1e} curl duality passed")
    print(
        "step    max endpoint error   max rise/step^2 original   corrected   orderings"
    )
    for t in (0.1, 0.02, 0.004, 0.0008):
        out = np.array(
            [
                [test(U, p, q, a, b, t, flag) for flag in (False, True)]
                for a, b in zip(colors, np.roll(colors, 1, axis=0))
            ]
        )
        raw, fixed = out[..., 1].max(0)
        err = out[..., 0].max()
        choices = len(set(out[:, 1, 2]))
        assert err < 1e-12 and fixed < 100 and choices == 4
        print(
            f"{t:.4f}        {err:.2e}                {raw:10.4f}          {fixed:8.4f}       {choices}"
        )
