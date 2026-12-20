"""Cross-check the spin and contact sign by direct SU(2) differentiation.

This numerical test uses a different tree in the interior, chosen so that
the determinant factors for the first 16 cells are actual submatrices.
Run like wilson_second.py. The exact inequality does not depend on this test.
"""

from itertools import product

import numpy as np
from scipy.linalg import cholesky
from wilson_filling import geometry, step
from wilson_second import main as certify


def multiply(a, b):
    x, y, z, t = a.T
    r, s, v, w = b.T
    return np.array(
        [
            x * r - y * s - z * v - t * w,
            x * s + y * r + z * w - t * v,
            x * v - y * w + z * r + t * s,
            x * w + y * v - z * s + t * r,
        ]
    ).T


def axial(active):
    _, free, _ = geometry(4)
    for x in product((1, 2, 3), repeat=3):
        free.remove((x + (3,), 3))
        free.remove((step(x + (2,), 0, -1), 0))
        free.extend(((x + (1,), 3), (x + (2,), 3)))
    ids = {e: k for k, e in enumerate(free)}
    centers = set(product((1, 3), repeat=4))
    stars = [ids[e] for e in ids if e[0] in centers or step(*e) in centers]
    assert len(stars) == 16 * 7
    interior = set(product(range(1, 4), repeat=4))
    incidence = np.zeros((len(active), len(free)))
    idx = np.full((len(active), 4), -1, dtype=int)
    wall = np.zeros_like(idx)
    for k, face in enumerate(active):
        for j, (e, s) in enumerate(zip(face, (1, 1, -1, -1))):
            if e in ids:
                idx[k, j] = ids[e]
                incidence[k, ids[e]] = s
            elif (
                e[0] not in interior and step(*e) not in interior and not wall[k].any()
            ):
                wall[k, j] = s
    return incidence, idx, wall, [3 * k + l for k in stars for l in range(3)]


def half_logdet(t, data, twist, lift):
    incidence, idx, wall, si = data
    angle = t * lift
    for _ in range(3):
        fx = t * twist + incidence @ angle
        angle -= np.linalg.solve(
            incidence.T @ (np.cos(fx)[:, None] * incidence), incidence.T @ np.sin(fx)
        )
    assert np.linalg.norm(incidence.T @ np.sin(t * twist + incidence @ angle)) < 1e-10
    angles = t * wall * twist[:, None]
    angles[idx >= 0] = angle[idx[idx >= 0]]
    fac = np.stack(
        [np.cos(angles), np.sin(angles), np.zeros_like(angles), np.zeros_like(angles)],
        axis=-1,
    )
    der = np.stack(
        [
            [multiply(np.tile(a, (len(idx), 1)), fac[:, j]) for j in range(4)]
            for a in np.eye(4)[1:]
        ]
    )
    fac[:, 2:, 1:] *= -1
    der[:, 2:, :, 1:] *= -1

    def trace(ls):
        return multiply(multiply(ls[0], ls[1]), multiply(ls[2], ls[3]))[:, 0]

    h = np.zeros((3 * len(lift),) * 2)
    vals = trace(fac.transpose(1, 0, 2))
    for j in range(4):
        mask = idx[:, j] >= 0
        for z in range(3):
            ind = 3 * idx[mask, j] + z
            np.add.at(h, (ind, ind), vals[mask])
        for m in range(j + 1, 4):
            mask = (idx[:, j] >= 0) & (idx[:, m] >= 0)
            for z in range(3):
                for l in range(3):
                    val = -trace(
                        [
                            der[z, i] if i == j else der[l, i] if i == m else fac[:, i]
                            for i in range(4)
                        ]
                    )
                    ii = 3 * idx[mask, j] + z
                    jj = 3 * idx[mask, m] + l
                    np.add.at(h, (ii, jj), val[mask])
                    np.add.at(h, (jj, ii), val[mask])
    return (
        np.log(np.diag(cholesky(h))).sum()
        - np.log(np.diag(cholesky(h[np.ix_(si, si)]))).sum()
    )


def main():
    active, rows, f, d, p, hit, increment = certify()
    data = axial(active)
    a = data[0]
    b = np.random.default_rng(16).normal(size=len(rows))
    b /= np.linalg.norm(f @ b / d)
    twist = np.zeros(len(active))
    twist[rows] = b
    lift = -np.linalg.solve(a.T @ a, a.T @ twist)
    assert np.allclose(f @ b / d, a @ lift + twist)
    spin = np.array(increment.tolist(), float) / float(d**4)
    predicted = b @ spin @ b + 1.5 * ((f @ b / d) ** 2) @ (p / d - 7 * hit / 24)
    print(f"SU(2) predicted second gain {predicted:.10f}")
    base = half_logdet(0, data, twist, lift)
    for t in [0.1, 0.05, 0.025, 0.0125]:
        est = 2 * (base - half_logdet(t, data, twist, lift)) / t**2
        print(f"t={t:.4f}  direct {est:.10f}  difference {est - predicted:.3g}")
    assert abs(est - predicted) < 1e-5


if __name__ == "__main__":
    main()
