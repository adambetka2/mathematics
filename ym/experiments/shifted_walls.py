"""Numerical cross-check of the interacting box calculation, see shift-walls.md.

Unit quaternions. Solve the nonlinear stationarity equations in all colors.
Independently compare the axial, covariant and logarithmic-slice determinants.
This checks finite identities and normalizations, not uniform error estimates.
"""
from functools import lru_cache
from itertools import combinations, product

import numpy as np
from scipy.linalg import cholesky, solve
from shifted_logarithm import coefficients, multiply, step


def expq(v):
    r = np.linalg.norm(v, axis=1)
    return np.column_stack((np.cos(r), np.sinc(r[:, None]/np.pi)*v))


def skew(x):
    return np.cross(x[:, None, :], np.eye(3)).transpose(0, 2, 1)


def rotate(q):
    k = skew(q[:, 1:])
    return np.eye(3) + 2*(q[:, :1, None]*k + k @ k)


def inv(q):
    return q*np.array([1., -1., -1., -1.])


def logdet(a):
    return 2*np.log(np.diag(cholesky(a, check_finite=False))).sum()


@lru_cache(maxsize=8)
def grid(n):
    corners = list(product(range(n+1), repeat=4))
    cells = {x: i for i, x in enumerate(product(range(1, n), repeat=4))}
    bonds, free, faces = {}, [], []
    for x in corners:
        for i in range(4):
            if x[i] == n:
                continue
            if x in cells or step(x, i) in cells:
                free.append(len(bonds))
            bonds[x, i] = len(bonds)
    for x in corners:
        for i, j in combinations(range(4), 2):
            if x[i] < n and x[j] < n:
                faces.append([bonds[x, i], bonds[step(x, i), j],
                              bonds[step(x, j), i], bonds[x, j]])
    ids = np.full(len(bonds), -1, dtype=int)
    ids[free] = np.arange(len(free))
    active = np.array(faces)
    active = active[np.any(ids[active] >= 0, axis=1)]
    return cells, bonds, np.array(free), active, ids


def variations(n, u):
    cells, bonds, free, faces, ids = grid(n)
    idx = ids[faces]
    word = u[faces].transpose(1, 0, 2).copy()
    dw = np.array([[multiply(np.broadcast_to(e, f.shape), f) for e in np.eye(4)[1:]]
                   for f in word])
    word[2:] = inv(word[2:])
    dw[2:] = inv(dw[2:])

    def cost(w):
        return -multiply(multiply(w[0], w[1]), multiply(w[2], w[3]))[:, 0]

    g = np.zeros(3*len(free))
    h = np.zeros((g.size, g.size))
    diag = -cost(word)
    for i in range(4):
        hit = idx[:, i] >= 0
        for a in range(3):
            ii = 3*idx[hit, i]+a
            w = list(word)
            w[i] = dw[i, a]
            np.add.at(g, ii, cost(w)[hit])
            np.add.at(h, (ii, ii), diag[hit])
        for j in range(i+1, 4):
            hit2 = hit & (idx[:, j] >= 0)
            for a, b in product(range(3), repeat=2):
                ii, jj = 3*idx[hit2, i]+a, 3*idx[hit2, j]+b
                w = list(word)
                w[i], w[j] = dw[i, a], dw[j, b]
                v = cost(w)[hit2]
                np.add.at(h, (ii, jj), v)
                np.add.at(h, (jj, ii), v)
    d = np.zeros((len(free), 3, len(cells), 3))
    d0 = np.zeros_like(d)
    R = rotate(u)
    for (x, i), e in bonds.items():
        p = ids[e]
        if p < 0:
            continue
        if x in cells:
            d[p, :, cells[x]] = d0[p, :, cells[x]] = np.eye(3)
        y = step(x, i)
        if y in cells:
            d[p, :, cells[y]] = -R[e]
            d0[p, :, cells[y]] = -np.eye(3)
    d = d.reshape(len(g), -1)
    assert np.linalg.norm(g @ d) < 3e-12
    return g, h, d, d0.reshape(d.shape), h + d @ d.T


def check_magnetic(n, u):
    # Test the quadratic face bound on equal directions independently
    # of whether the group field solves the classical equations.
    _, _, _, _, q = variations(n, u)
    cells, bonds, free, faces, ids = grid(n)
    K = np.zeros((len(free), 3, len(free), 3))
    same = np.zeros_like(K)
    direction = np.array([i for (x, i), e in bonds.items() if ids[e] >= 0])
    R = rotate(u)
    for (x, i), e in bonds.items():
        p = ids[e]
        if p < 0:
            continue
        K[p, :, p] = (6+int(x in cells)+int(step(x, i) in cells))*np.eye(3)
        for j in range(4):
            y = step(x, j)
            if (y, i) not in bonds:
                continue
            f = bonds[y, i]
            t = ids[f]
            if t < 0:
                continue
            z = R[bonds[x, j]]
            if i != j:
                longer = R[e] @ R[bonds[step(x, i), j]] @ R[f].T
                z = (z+longer)/2
            K[p, :, t] = -z
            K[t, :, p] = -z.T
    word = u[faces].transpose(1, 0, 2)
    face_hol = multiply(multiply(word[0], word[1]), inv(multiply(word[3], word[2])))
    chords = np.linalg.norm(face_hol-np.eye(4)[0], axis=1)
    for i, j in product(range(4), repeat=2):
        hit = (ids[faces[:, i]] >= 0) & (ids[faces[:, j]] >= 0)
        x, y = ids[faces[hit, i]], ids[faces[hit, j]]
        val = chords[hit]**(1+(direction[x] == direction[y]).astype(int))
        np.add.at(same, (x, slice(None), y), val[:, None, None])
    E = np.abs(q.reshape(K.shape)-K)
    assert np.all(E <= 2*same + 3e-13)
    return np.max(E/(same+1e-10))


def stationary(n, seed):
    u = seed.copy()
    free = grid(n)[2]
    for _ in range(8):
        g, _, d, _, q = variations(n, u)
        if np.linalg.norm(g) < 2e-12:
            return u
        delta = solve(q, -g, assume_a='pos', check_finite=False).reshape(-1, 3)
        u[free] = multiply(expq(delta), u[free])
    raise ArithmeticError('Newton iteration failed')


def determinant(n, u, compare=False):
    g, L, d, d0, Q = variations(n, u)
    assert np.linalg.norm(g) < 4e-12
    full = .5*logdet(Q)-logdet(d.T @ d)
    if not compare:
        return full
    cells, bonds, free, _, ids = grid(n)
    keep = [ids[e] for (x, i), e in bonds.items()
            if ids[e] >= 0 and (i != 3 or x[3] == n-1)]
    k = (3*np.array(keep)[:, None]+np.arange(3)).ravel()
    axial = .5*logdet(L[np.ix_(k, k)])
    # Differential of exp in left-increment coordinates. Haar and gauge
    # factors are retained even on translated affine Coulomb slices.
    r = np.arccos(np.clip(u[free, 0], -1, 1))
    v = u[free, 1:]/np.sinc(r[:, None]/np.pi)
    b = 2*skew(v)
    jac = np.broadcast_to(np.eye(3), b.shape).copy()
    for i in range(14, 1, -1):
        jac = np.eye(3) + (b @ jac)/i
    D = np.linalg.solve(jac, d.reshape(len(free), 3, -1)).reshape(d.shape)
    sign, logC = np.linalg.slogdet(d0.T @ D)
    assert sign == 1
    J = np.zeros_like(Q).reshape(len(free), 3, len(free), 3)
    t = np.arange(len(free))
    J[t, :, t, :] = jac
    J = J.reshape(Q.shape)
    logJ = np.linalg.slogdet(jac)[1].sum()
    np.testing.assert_allclose(logJ, 2*np.log(np.sinc(r/np.pi)).sum(), atol=1e-12)
    coulomb = .5*logdet(J.T @ L @ J + d0 @ d0.T)-logC-logJ
    np.testing.assert_allclose([axial, coulomb], full, atol=3e-10, rtol=0.)
    print(f"side {n} axial {axial:.11f} covariant {full:.11f} slice {coulomb:.11f}"
          f" |grad| {np.linalg.norm(g):.3g} |L D| {np.linalg.norm(L @ d):.3g}")
    return full


def difference(n, u):
    assert n % 2 == 0
    half = n//2
    bonds = grid(n)[1]
    sub = grid(half)[1]
    total = -determinant(n, u)
    for offset in product((0, half), repeat=4):
        small = [bonds[tuple(a+b for a, b in zip(x, offset)), i] for x, i in sub]
        total += determinant(half, u[small])
    return total


def main():
    rng = np.random.default_rng(349)
    for n in (2, 3, 4):
        bonds = grid(n)[1]
        a = rng.normal(size=(len(bonds), 3))*.11/n
        seed = expq(a)
        print(f"side {n} off-shell max entry / local chord bound {check_magnetic(n, seed):.8f}")
        u = stationary(n, seed)
        determinant(n, u, compare=True)
    colors = np.zeros((4, 4, 3))
    for i, j in combinations(range(4), 2):
        colors[i, j] = rng.normal(size=3)
    colors /= np.linalg.norm(colors)
    direction = np.array([np.array(x) @ colors[:, i] for x, i in bonds])/n**2
    exact = coefficients(n//2)[-1]-coefficients(n)[-1]
    print(f"constant-flux prediction for {n//2} to {n} gain {exact:.10f}")
    for strength in (1., .3, .1, 0.):
        def measured(t):
            return difference(n, stationary(n, multiply(expq(t*direction), expq(strength*a))))
        z = measured(0.)
        ratios = [(measured(t)+measured(-t)-2*z)/t**2 for t in (.04, .02)]
        rich = (4*ratios[1]-ratios[0])/3
        print(f"rough amplitude {strength:.2f} all-color curvature {rich:.10f}"
              f" difference from flat {rich-exact:+.4g}")
    assert abs(rich-exact) < 2e-6


if __name__ == '__main__':
    main()
