"""Check the tree, triangular plaquettes and the signed SU(2) cell response.

Run with Python, NumPy and SciPy. The response experiment uses the full R=2
box and self-normalized importance sampling. It does not estimate a mass.
"""
from itertools import product, combinations

import numpy as np
from scipy.linalg import eigh


def step(x, i, amount=1):
    return x[:i] + (x[i] + amount,) + x[i + 1:]


def geometry(r):
    vertices = list(product(range(r + 1), repeat=4))
    edges = [(x, i) for x in vertices for i in range(4) if x[i] < r]
    wall = {(x, i) for x, i in edges
            if any(x[j] in (0, r) for j in range(4) if j != i)}
    tree = set()
    for x in vertices[1:]:
        if 0 in x:
            j = max(k for k in range(4) if x[k])
        elif r in x:
            j = max(k for k in range(4) if any(x[l] == r for l in range(4) if l != k))
        else:
            j = 3
        tree.add((step(x, j, -1), j))
    assert len(tree) == len(vertices) - 1
    assert len(tree & wall) == len(vertices) - (r - 1)**4 - 1
    interior = set(edges) - tree - wall
    faces = {}
    for x in vertices:
        for i, j in combinations(range(4), 2):
            if x[i] < r and x[j] < r:
                faces[x, i, j] = [(x, i), (step(x, i), j), (step(x, j), i), (x, j)]
    remaining = interior.copy()
    for x, i in sorted(interior, key=lambda e: (e[1] == 3, e[0][3], e[0][0])):
        key = (step(x, 3, -1), i, 3) if i < 3 else (step(x, 0, -1), 0, 3)
        assert remaining.intersection(faces[key]) == {(x, i)}
        remaining.remove((x, i))
    assert not remaining
    print(f'R={r}   tree={len(tree)}   free={len(interior)}   triangular check passed')
    return sorted(wall - tree), sorted(interior), list(faces.values())


def star():
    # Orient all inner links outwards. For this one cell each interacting face
    # then has the form Re(q_i exp(t h_p e1) q_j^{-1}), with q_0 fixed to 1.
    wall, free, faces = geometry(2)
    center = (1, 1, 1, 1)
    inner = [(step(center, 3, -1), 3)] + free
    columns = {e: k for k, e in enumerate(wall)}
    a = np.zeros((len(faces), len(wall)))
    b = np.zeros((len(faces), 8))
    for p, face in enumerate(faces):
        for e, sign in zip(face, [1, 1, -1, -1]):
            if e in columns:
                a[p, columns[e]] = sign
            if e in inner:
                b[p, inner.index(e)] = sign if e[0] == center else -sign
    active = np.any(b != 0, axis=1)
    assert active.sum() == 24 and (b.sum(axis=1) == 0).all()
    pairs = b[active].argmax(axis=1), b[active].argmin(axis=1)
    d = b[:, 1:]
    stiffness = d.T @ d
    lift = -np.linalg.solve(stiffness, d.T @ a)
    relaxed = a + d @ lift
    # Strongest linear screening in this boundary gauge. Normalize to unit
    # filled stiffness, then use exactly the same direction in both integrals.
    _, v = eigh(a.T @ a, relaxed.T @ relaxed)
    fixed = a @ v[:, -1]
    moved = relaxed @ v[:, -1]
    assert np.linalg.norm(d.T @ moved) < 1e-10
    assert np.isclose(moved @ moved, 1)
    print(f'flat curvature before filling={fixed @ fixed:.6f}  after={moved @ moved:.6f}')
    return stiffness, pairs, np.stack((fixed[active], moved[active])), fixed[~active] @ fixed[~active]


def batch(rng, beta, cell, count=4096):
    stiffness, (i, j), directions, wall_cost = cell
    normal = rng.normal(size=(count, 7, 3))
    inv = np.linalg.inv(np.linalg.cholesky(beta * stiffness).T)
    logs = inv @ normal
    angle = np.linalg.norm(logs, axis=-1)
    sinc = np.sinc(angle / np.pi)
    q = np.empty((count, 8, 4))
    q[:, 0] = (1, 0, 0, 0)
    q[:, 1:, 0] = np.cos(angle)
    q[:, 1:, 1:] = logs * sinc[:, :, None]
    left, right = q[:, i], q[:, j]
    dot = (left * right).sum(axis=-1)
    left_e1 = left[..., [1, 0, 3, 2]] * np.array([-1, 1, 1, -1])
    score = -(left_e1 * right).sum(axis=-1) @ directions.T
    contact = dot @ (directions**2).T + wall_cost
    logw = (0.5 * (normal**2).sum(axis=(1, 2)) - beta * (1 - dot).sum(axis=1)
            + 2 * np.log(np.abs(sinc)).sum(axis=1))
    w = np.exp(logw - logw.max()) * (angle < np.pi).all(axis=1)
    w /= w.sum()
    # Mean score is exactly zero at identity by simultaneous conjugation.
    variance = beta * (w @ (score**2))
    return np.r_[w @ contact - variance, variance, 1/(count * (w @ w))]


if __name__ == '__main__':
    for side in [3, 4, 5, 8]:
        geometry(side)
    cell = star()
    rng = np.random.default_rng(81471)
    active_cost = np.linalg.norm(cell[2][1])**2
    assert np.isclose(active_cost + cell[3], 1)
    print(f'# curvature on interacting faces={active_cost:.7f}')
    i, j = cell[1]
    skew = np.zeros((8, 8))
    skew[i, j] = cell[2][1]
    skew -= skew.T.copy()
    assert np.linalg.norm(skew.sum(axis=1)) < 1e-10
    cov = np.linalg.inv(cell[0])
    skew = skew[1:, 1:]
    wick = np.trace(cov @ skew @ cov @ skew.T) / active_cost
    print(f'# harmonic prediction for variance ratio at infinity={wick:.7f}')
    print('beta    direct      moved   beta*Var(direct)  beta*Var(moved)  ESS/n  paired error +/- SE')
    lower_ratios = []
    for beta in [8, 32, 128, 512]:
        data = np.stack([batch(rng, beta, cell) for _ in range(32)])
        diff = data[:, 0] - data[:, 1]
        se = diff.std(ddof=1) / np.sqrt(len(data))
        direct, moved, first, second, ess = data.mean(axis=0)
        print(f'{beta:4}  {direct:9.5f}  {moved:9.5f}  {first:13.6f}   {second:13.6f}  '
              f'{ess:6.3f}  {diff.mean():+.5f} +/- {se:.5f}')
        assert abs(diff.mean()) < 5 * se and second < first
        # Apply (16) at t=0 to exp(s*a_e), then divide by s^2 and take s->0.
        # D/s^2 tends to active_cost/2. U/s is the negative moved score.
        sample = beta * data[:, 3] / active_cost
        lower_ratios.append((beta, sample.mean(), sample.std(ddof=1) / np.sqrt(len(data))))
    print(f'flat beta^2 Var(moved score) / active curvature, bound >= {1/9660:.8f}')
    for beta, mean, se in lower_ratios:
        print(f'{beta:4}  {mean:.7f} +/- {se:.7f}')
        assert mean - 5 * se > 1/9660
    assert abs(mean - wick) < 5 * se
    assert abs(beta * (1 - moved) / active_cost - (7/16 + wick)) < 0.01
