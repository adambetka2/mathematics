from itertools import combinations, product
from math import exp, expm1, log

import numpy as np


def shift(x, i):
    return tuple(v + int(j == i) for j, v in enumerate(x))


def wall(x, i):
    return any(x[j] != 1 for j in range(3) if j != i)


def kernels(n, beta, seed):
    rng = np.random.default_rng(seed)
    verts = list(product(range(3), repeat=3))
    edges = [(x, i) for x in verts for i in range(3) if x[i] < 2]
    internal = [e for e in edges if not wall(*e)]
    faces = []
    for x in verts:
        for i, j in combinations(range(3), 2):
            if max(x[i], x[j]) < 2:
                f = ((x, i), (shift(x, j), i), (x, j), (shift(x, i), j))
                if any(e in internal for e in f):
                    assert sum(e in internal for e in f) == 2
                    faces.append(f)
    assert len(edges) == 54 and len(internal) == 6 and len(faces) == 12
    states = np.array(list(product((-1, 1), repeat=6)), dtype=float)
    variable = {e: states[:, i] for i, e in enumerate(internal)}
    cost, readings, temporal = [], [], []
    for _ in range(n):
        fixed = {e: rng.choice((-1, 1)) for e in edges if e not in variable}
        links = fixed | variable
        plaquettes = [links[a] * links[b] * links[c] * links[d] for a, b, c, d in faces]
        cost.append(len(faces) - sum(plaquettes))
        readings.append(plaquettes[0])
        time_links = {x: rng.choice((-1, 1)) for x in verts if x != (1, 1, 1)}
        signs = np.array([time_links.get(x, 1) * time_links.get(shift(x, i), 1)
                          for x, i in internal])
        score = (states * signs) @ states.T
        temporal.append(exp(-6 * beta) * np.cosh(beta * score))
    steps = []
    for i in range(n):
        spatial = np.exp(-beta * (cost[i][:, None] + cost[(i + 1) % n][None, :]) / 2)
        steps.append(spatial * temporal[i] / len(states))
    return steps, readings


def chain(arrays):
    out = arrays[0]
    for a in arrays[1:]:
        out = out @ a
    return out


def diameter(a):
    logs = np.log(a)
    return np.ptp(logs[None, :, :] - logs[:, None, :], axis=2).max()


def trial(steps, readings, h):
    n = len(steps)
    assert 2 * h + 3 < n
    reset = np.ones_like(steps[0]) / len(steps[0])
    current = [reset] * n
    exact = np.log(np.trace(chain(steps)))
    lower = upper = 0.0
    old = 0.0
    for i, k in enumerate(steps):
        a = chain([current[t % n] for t in range(i - h, i)])
        b = chain([current[t % n] for t in range(i + 1, i + 1 + h)])
        log_ratio = np.log(a @ k @ b) - np.log(a @ reset @ b)
        current[i] = k
        new = np.log(np.trace(chain(current)))
        assert log_ratio.min() - 1e-10 <= new - old <= log_ratio.max() + 1e-10
        assert np.ptp(log_ratio) <= diameter(a) + diameter(b) + 1e-10
        old = new
        lower += log_ratio.min()
        upper += log_ratio.max()
    assert lower - 1e-10 <= exact <= upper + 1e-10

    a, b = chain(steps[:h]), chain(steps[h:2*h])
    weights = a @ b
    numerator = (a * readings[h]) @ b
    free = numerator.sum() / weights.sum()
    pin_error = np.max(np.abs(numerator / weights - free))
    bound = expm1(diameter(a) + diameter(b))
    assert pin_error <= bound + 1e-10
    print(f"{h:2d} {exact:13.6f} {exact-lower:16.7g} {upper-exact:16.7g}"
          f" {pin_error:16.7g} {bound:16.7g}")


def pin_angle(steps, h):
    data = steps[:2*h]
    left = chain(data[:h])
    right = chain(data[h:])
    joint = left * right.T
    joint /= joint.sum()
    product_law = np.outer(joint.sum(axis=1), joint.sum(axis=0))
    density_error = np.max(np.abs(joint / product_law - 1))
    corr = np.linalg.svd(joint / np.sqrt(product_law), compute_uv=False)[1]
    upper = expm1(diameter(left) + diameter(right))
    assert corr <= density_error + 1e-12
    assert density_error <= upper + 1e-12
    print(f"{h:2d} {corr:16.7g} {density_error:16.7g} {upper:16.7g}")


def pin_filter():
    radius = 8
    sites = np.arange(-radius, radius+1)
    codes = np.arange(2**len(sites))[:, None]
    bits = (codes >> np.arange(len(sites))) & 1
    spins = 2 * bits - 1
    law = np.exp(0.94 * (spins[:, 1:] * spins[:, :-1]).sum(axis=1)
                 + 0.13 * spins.sum(axis=1))
    law /= law.sum()

    def projection(mask):
        labels = bits[:, mask] @ (1 << np.arange(mask.sum()))
        denom = np.bincount(labels, weights=law)

        def average(f):
            return (np.bincount(labels, weights=law*f)/denom)[labels]
        return average

    ends = np.abs(sites) == radius
    endpoint = projection(ends)
    even = projection((sites % 2 == 0) | ends)
    odd = projection((sites % 2 == 1) | ends)
    global_even = projection(sites % 2 == 0)
    global_odd = projection(sites % 2 == 1)
    f = (spins[:, radius+1] - spins[:, radius-1]) / 2
    assert np.abs(f).max() == 1
    scale = 0.35

    def shifted(g):
        y = even(g) + odd(g) - g
        z = global_even(g) + global_odd(g) - g
        assert np.max(np.abs(y-z)) < 1e-10
        return y

    previous, term = None, f
    total = f.copy()
    for degree in range(1, 7):
        if degree > 1:
            nxt = shifted(term)
            if previous is not None:
                nxt = 2*nxt - previous
            previous, term = term, nxt
            total += 2*term
        uncut = total/(2*degree-1)
        clipped = np.clip(uncut, -scale, scale)
        mean_error = np.max(np.abs(endpoint(uncut-f)))
        assert mean_error < 1e-10
        assert np.max(endpoint(uncut**2 - f**2)) < 1e-10
        clip_error = np.max(np.abs(endpoint(clipped-f)))
        assert clip_error <= 1/(4*scale) + 1e-10
        loss = lambda z: sum((law * (z-e(z))**2).sum() for e in (even, odd))
        bound = 2*(law*f**2).sum()/(2*degree-1)**2
        assert loss(clipped) <= loss(uncut) + 1e-10
        assert loss(uncut) <= bound + 1e-10
        print(f"{degree:2d} {mean_error:14.3g} {clip_error:14.6g}"
              f" {loss(clipped):14.6g} {loss(uncut):14.6g} {bound:14.6g}")


if __name__ == "__main__":
    print("Z2 Wilson cell, n=20, beta=0.65, 64 interior spatial states")
    print(" h      log Z_B      log Z/lower      log upper/Z        pin error       mean bound")
    data = kernels(20, 0.65, seed=1443)
    for width in (1, 2, 4, 6, 8):
        trial(*data, width)
    print("Z2 Wilson cell, two pin slices on a circle of 2h steps")
    print(" h      correlation    density error   diameter bound")
    for width in (2, 4, 6, 8, 10):
        pin_angle(data[0], width)
    print("Ising chain, 17 sites, four endpoint assignments, clip at 0.35")
    print(" d     mean error     clip error   clipped loss     uncut loss     loss bound")
    pin_filter()
