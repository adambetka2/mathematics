"""Constant-flux Wilson box calculation, see shift-logarithm.md.

Uses two different gauges. First differentiate the literal quaternion
products with one axial tree pinned, then compare with a mode sum using
the full covariant gauge Hessian and the scalar gauge determinant.
"""
from functools import lru_cache
from itertools import combinations, product
from math import log, pi

import numpy as np
from scipy.linalg import cholesky


def multiply(a, b):
    scalar = a[:, 0]*b[:, 0]-np.sum(a[:, 1:]*b[:, 1:], axis=1)
    vector = (a[:, :1]*b[:, 1:]+b[:, :1]*a[:, 1:]
              + np.cross(a[:, 1:], b[:, 1:]))
    return np.column_stack((scalar, vector))


def step(x, i):
    return tuple(v + int(j == i) for j, v in enumerate(x))


def direct(R):
    ids, faces = {}, []
    for x in product(range(R+1), repeat=4):
        for i in range(4):
            if (x[i] < R and all(0 < x[j] < R for j in range(4) if j != i)
                    and (i != 3 or x[i] == R-1)):
                ids[x, i] = len(ids)
        for i, j in combinations(range(4), 2):
            if x[i] < R and x[j] < R:
                faces.append(((x, i), (step(x, i), j), (step(x, j), i), (x, j)))
    faces = [f for f in faces if any(e in ids for e in f)]
    idx = np.array([[ids.get(e, -1) for e in f] for f in faces])
    angles = np.array([[x[0] if i == 1 else 0 for x, i in f] for f in faces])
    assert len(ids) == (3*R+1)*(R-1)**3
    assert np.sum((angles @ np.array([1, 1, -1, -1]))**2) == R**2*(R-1)**2

    def halfdet(t):
        values = t*angles
        base = np.stack((np.cos(values), np.sin(values),
                         np.zeros_like(values), np.zeros_like(values)), axis=-1)
        # Second derivatives on a single link give minus itself.
        der = np.array([[multiply(np.tile(z, (len(faces), 1)), u)
                         for u in base.transpose(1, 0, 2)] for z in np.eye(4)[1:]])
        base[:, 2:, 1:] *= -1
        der[:, 2:, :, 1:] *= -1
        base = base.transpose(1, 0, 2)

        def real(word):
            return multiply(multiply(word[0], word[1]), multiply(word[2], word[3]))[:, 0]

        weight = real(base)
        L = np.zeros((3*len(ids), 3*len(ids)))
        for i in range(4):
            hit = idx[:, i] >= 0
            for z in range(3):
                j = 3*idx[hit, i]+z
                np.add.at(L, (j, j), weight[hit])
        for i, j in combinations(range(4), 2):
            hit = (idx[:, i] >= 0) & (idx[:, j] >= 0)
            for u, v in product(range(3), repeat=2):
                w = list(base)
                w[i], w[j] = der[u, i], der[v, j]
                z = -real(w)[hit]
                a, b = 3*idx[hit, i]+u, 3*idx[hit, j]+v
                np.add.at(L, (a, b), z)
                np.add.at(L, (b, a), z)
        return np.log(np.diag(cholesky(L))).sum()
    ref = halfdet(0.)
    def estimate(t):
        return 2*(halfdet(t)-ref)/t**2/R**4
    a, b, c = [estimate(x) for x in (.02, .01, .005)]
    return (64*c-20*b+a)/45


@lru_cache(maxsize=32)
def modes(R, normal):
    if normal:
        k = np.arange(R)
        x = k + .5
        u = np.sqrt(2/R)*np.cos(np.outer(x, k)*pi/R)
        u[:, 0] /= np.sqrt(2)
    else:
        k = np.arange(1, R)
        x = k.astype(float)
        u = np.sqrt(2/R)*np.sin(np.outer(x, k)*pi/R)
    w = np.diag(np.ones(len(k)-1), 1)
    lam = (2*np.sin(k*pi/(2*R)))**2
    P = u.T @ (w-w.T) @ u
    Q = u.T @ (w+w.T) @ u
    X = u.T @ ((x-R/2)[:, None]*u)
    np.testing.assert_allclose(abs(P), abs(X*(lam[:, None]-lam[None, :])), atol=3e-12)
    return lam, u, P, Q, X


def orbital(R, kind):
    lam, u, D, _, X = modes(R, kind == 1)
    z, v, P, C, _ = modes(R, False)
    transverse = np.add.outer(modes(R, kind == 3)[0], z).ravel()
    # Adjacency sum for the opposite-link spin block.
    B = np.eye(R, R-1)+np.eye(R, R-1, -1)
    W = (u.T @ B @ v)**2 if kind == 1 else None
    d = (X @ X).diagonal()[:, None]*C.diagonal()[None, :]
    leading, transition, spin, contact, positive = 0., 0., 0., 0., 0.
    XX, PP = X*X, P*P
    for i in range(0, len(transverse), 75):
        c = transverse[i:i+75, None, None]
        g = 1/(c+lam[None, :, None]+z[None, None, :])
        leading += np.sum(g*d)
        transition += np.sum(g*(XX @ g @ PP))
        if kind == 1:
            spin += np.sum(g*(W @ np.swapaxes(g, 1, 2) @ W))
            contact += np.sum(g*(-6 + C.diagonal()))
        if R <= 8:
            for z0 in g:
                h = z0[:, None, :]*z0[None, :, :]
                positive += np.sum(((h @ PP)*h).sum(axis=-1)*(D*D))/2
    if R <= 8:
        np.testing.assert_allclose(leading-transition, positive, atol=1e-10)
    return np.array([leading-transition, spin, contact])/R**4


def coefficients(R):
    # SU(2) unit quaternions, C_A=8 and b_pi=3.
    a, b, c = [orbital(R, j) for j in (0, 1, 3)]
    result = np.array([8*(b[0]+c[0]-a[0]), -2*b[1], b[2]])
    return np.append(result, result.sum())


def main():
    slope = -11*8/(24*pi*pi)
    print("axial SU(2) half log determinant / R^4 vs separated covariant modes")
    for R in [2, 3, 4]:
        a, b = direct(R), coefficients(R)[-1]
        print(f"R {R} direct {a:.10f} modes {b:.10f} difference {a-b:.4g}")
        np.testing.assert_allclose(a, b, rtol=2e-7, atol=1e-8)
    print(f"target successive slope {slope:.10f}")
    print(" R      orbital          spin       contact      combined     remainder    slope R/2:R")
    rows = {}
    for R in (2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128):
        vec = coefficients(R)
        rows[R] = vec
        rem = vec[-1]-slope*log(R)
        diff = f"{(vec[-1]-rows[R//2][-1])/log(2):14.8f}" if R//2 in rows else "             -"
        print(f"{R:2d} " + "".join(f"{z:14.8f}" for z in vec) + f"{rem:14.8f}{diff}", flush=True)


if __name__ == "__main__":
    main()
