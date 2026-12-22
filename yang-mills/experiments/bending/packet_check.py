from itertools import combinations, product
from math import exp, pi, sqrt

import numpy as np
from scipy.special import ive

from weak_box import adj, group, inv, mul, word

rng = np.random.default_rng(128130)


def patch(r):
    sites = list(product(range(r + 1), repeat=3))

    def move(x, i):
        return tuple(v + int(j == i) for j, v in enumerate(x))

    links = [(x, i) for x in sites for i in range(3) if x[i] < r]
    idx = {e: i for i, e in enumerate(links)}
    pth = {}
    tree = set()
    for x in sites:
        p = np.zeros(len(links))
        y = (0, 0, 0)
        for i, k in enumerate(x):
            for _ in range(k):
                j = idx[y, i]
                tree.add(j)
                p[j] += 1
                y = move(y, i)
        pth[x] = p
    chords = [i for i in range(len(links)) if i not in tree]
    t = []
    for k in chords:
        x, i = links[k]
        row = pth[x] - pth[move(x, i)]
        row[k] += 1
        t.append(row)
    t = np.array(t)
    faces = []
    for x in sites:
        for i, j in combinations(range(3), 2):
            if max(x[i], x[j]) >= r:
                continue
            row = np.zeros(len(links))
            row[idx[x, i]] = row[idx[move(x, i), j]] = 1
            row[idx[x, j]] = row[idx[move(x, j), i]] = -1
            faces.append(row)
    curl = np.array(faces)
    ell = t @ np.linalg.pinv(curl, rcond=1e-10)
    err = np.max(np.abs(ell @ curl - t))
    assert err < 1e-12
    np.testing.assert_array_equal(t[:, chords], np.eye(len(chords)))
    singular = np.linalg.svd(curl, compute_uv=False)
    assert np.count_nonzero(singular > 1e-10) == len(chords)
    gap = min(singular[singular > 1e-10])
    np.testing.assert_allclose(gap, 2 * sqrt(2) * np.sin(pi / (2 * r + 2)))
    print(
        f"  r={r} chords={len(chords):3} min positive curl={gap:.6f} filling error={err:.2e}"
    )


def packet(r):
    n = 2 * r
    u = np.arange(n) / r
    v = 4 * (u - 0.5)
    y = np.zeros_like(u)
    ok = np.abs(v) < 1
    y[ok] = np.exp(-1 / (1 - v[ok] ** 2))
    face = y[:, None, None] * y[None, :, None] * y
    jx = np.roll(face, 1, 1) - face
    jy = face - np.roll(face, 1, 0)
    norm = np.sqrt(np.sum(jx**2 + jy**2))
    x = np.fft.fftn(jx / norm, norm="ortho")
    y = np.fft.fftn(jy / norm, norm="ortho")
    d = np.exp(2j * pi * np.fft.fftfreq(n)) - 1
    dx = d[:, None, None]
    dy = d[None, :, None]
    dz = d[None, None, :]
    assert np.max(np.abs(dx.conj() * x + dy.conj() * y)) < 1e-13
    density = np.abs(x) ** 2 + np.abs(y) ** 2
    assert abs(density.sum() - 1) < 1e-12
    omega = np.sqrt((np.abs(dx) ** 2 + np.abs(dy) ** 2 + np.abs(dz) ** 2) / 8)
    normj = np.sqrt(np.sum(omega**2 * density))
    omega[0, 0, 0] = np.inf
    variance = np.sum(density / omega) / 16
    assert variance >= 1 / (16 * normj)
    print(
        f"  r={r:2}  r*|J_0 v|={r * normj:.6f}  sigma^2/r={variance / r:.7f}  "
        f"lower/r={1 / (16 * normj * r):.7f}"
    )


def bridge():
    coords = [group(v) for v in rng.normal(size=(11, 3))]
    x, y = rng.normal(size=(2, 3))

    def obs(seq):
        return x @ adj(word([u if i % 2 else inv * u for i, u in enumerate(seq)])) @ y

    target = (x @ x) * (y @ y) - obs(coords) ** 2
    err = 0
    dt = 2e-5
    for i, c in enumerate(coords):
        deriv = []
        for axis in np.eye(3):
            pair = []
            for sign in [1, -1]:
                v = coords.copy()
                v[i] = mul(group(sign * dt * axis), c)
                pair.append(obs(v))
            deriv.append((pair[0] - pair[1]) / (2 * dt))
        err = max(err, abs(np.dot(deriv, deriv) - target))
    assert err < 2e-8
    print(f"  max derivative-square error, both orientations: {err:.2e}")
    beta = 48.0
    t = np.arange(1, 250) * pi / 250
    w = np.exp(beta * (np.cos(t) - 1)) * np.sin(t) ** 2
    w /= w.sum()
    modes = []
    for j in [1, 2]:
        mode = w @ (np.sin((2 * j + 1) * t) / np.sin(t)) / (2 * j + 1)
        np.testing.assert_allclose(
            mode, ive(2 * j + 1, beta) / ive(1, beta), atol=1e-13
        )
        assert 0 < mode < (1 + j * (j + 1) / (beta / 4)) ** -0.5
        modes.append(mode)
    print("  m, true derivative cost/(kappa*m) for parallel ends, lower bound")
    for m in [1, 8, 32, 128, 512]:
        zeta = (1 + 6 / (beta / 4)) ** (-m / 2)
        exact = 2 * (1 - modes[1] ** m) / (1 + 2 * modes[1] ** m)
        lower = 2 * (1 - zeta) / (1 + 2 * zeta)
        assert lower <= exact + 1e-13
        print(f"  {m:3} {exact:.8f} {lower:.8f}")


def balance():
    from scipy.integrate import quad

    val, err = quad(
        lambda u: sqrt(2 / pi) * u**4 * exp(-u * u / 2) / (0.25 + u * u),
        0,
        np.inf,
        epsabs=1e-13,
        epsrel=1e-13,
    )
    assert err < 1e-11 and 0.75 < val < 1
    v = 3 ** (-1.5) - 1 / 8
    assert 8 * v > 0.5
    one = val**2 / 3
    assert 8 * one > 1
    print(f"  one-cube variance {v:.7f}, signed sum variance {8 * v:.7f}")
    print(f"  one-bridge variance {one:.7f}, signed sum variance {8 * one:.7f}")


if __name__ == "__main__":
    print("Tree and face comparison")
    for r in range(1, 6):
        patch(r)
    print("Compact current")
    for r in [8, 12, 16, 24, 32, 48]:
        packet(r)
    print("Adjoint transport")
    bridge()
    print("Eight half-period translates in the independent Gaussian limit")
    balance()
