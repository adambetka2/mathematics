from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import log, pi, sin

import numpy as np


def constants():
    def majorant(b, u, denom):
        assert 0 < u < denom
        assert (1-u)**2 < 1-F(16, 3)*b
        return u*u*(F(1, 2)+1/(denom-u))

    b = F(1, 800)
    assert majorant(F(1, 16), F(184, 1000), F(1, 3)) < F(1, 4)
    assert majorant(F(1, 25), F(114, 1000), F(2, 9)) < F(13, 100)
    assert majorant(F(1, 20), F(144, 1000), F(2, 9)) < F(1, 3)
    assert F(1, 6)-F(13, 100) > F(1, 30)
    assert F(1, 6)+F(13, 100) < F(1, 3)
    assert 30**3*F(2, 9) < 19**3
    assert F(71, 420)+7220*b**2 < 1
    assert F(2, 9)*(F(1, 12)/F(1, 4))**2 < F(1, 12)
    assert (1-F(1, 12))**2 < 1-F(16, 3)*b
    penalty = (F(128, 9) + F(183808, 81))*b*b + F(9, 4)*16**6*b**4
    assert penalty < F(1, 252)
    print("Maximum penalty divided by b^2", float(penalty), "<", float(F(1, 252)))
    q = 16*b
    for n in (6, 8, 10, 12):
        print(f"N={n:2d}  first possible order {2*n-2:2d}  remaining log loss <= "
              f"{float(q**(2*n-2)/(1-q**4)):.10e}")


def geometry(n):
    edges, masks, byedge = {}, [], defaultdict(set)
    index = {}
    for x in product(range(n), repeat=3):
        for normal in range(3):
            i, j = (normal+1) % 3, (normal+2) % 3
            f = len(masks)
            index[x, normal] = f
            m = 0
            for axis, offset in ((i, j), (j, i)):
                y = list(x)
                y[offset] = (y[offset]+1) % n
                for v in (x, tuple(y)):
                    e = edges.setdefault((v, axis), len(edges))
                    byedge[e].add(f)
                    m |= 1 << e
            assert m.bit_count() == 4
            masks.append(m)
    adjacent = [set() for _ in masks]
    for faces in byedge.values():
        assert len(faces) == 4
        for f in faces:
            adjacent[f].update(faces-{f})
    assert all(len(a) == 12 for a in adjacent)
    return masks, adjacent, index, edges


def connected(n):
    masks, adjacent, index, edges = geometry(n)
    out = {m: f for f, m in enumerate(masks)}
    root = index[(0, 0, 0), 2]
    near = adjacent[root]
    two = set.union(*(adjacent[f] for f in near)) - near - {root}
    layer = {()}
    census = {}
    for k in range(1, 5):
        new = set()
        for item in layer:
            allowed = near | {root}
            for p in item:
                allowed.update(adjacent[p])
            for p in allowed:
                new.add(tuple(sorted((*item, p))))
        layer = new
        counts = Counter()
        for item in layer:
            mask = masks[root]
            for p in item:
                mask ^= masks[p]
            if mask not in out:
                continue
            t = out[mask]
            d = 0 if t == root else 1 if t in near else 2 if t in two else 3
            assert k % 2 == 0 and d <= k//2
            counts[d] += 1
        census[k] = len(layer), tuple(counts[i] for i in range(3))
    row = [index[(i, 0, 0), 2] for i in range(n)]*2
    assert len(row)-2 == 2*n-2
    used = Counter()
    for f in row:
        m = masks[f]
        while m:
            low = m & -m
            used[low.bit_length()-1] += 1
            m ^= low
    assert all(v % 2 == 0 for v in used.values())
    cuts = Counter()
    for (x, direction), e in edges.items():
        if direction == 0:
            cuts[x[0]] += used[e]
    assert all(cuts[i] == 4 for i in range(n))
    print("N =", n, "connected insertion multisets and outputs at distance 0,1,2", census)
    return census


def band(n):
    x = np.arange(n)*2*pi/n
    p = np.stack(np.meshgrid(x, x, x, indexing="ij"), axis=-1).reshape(-1, 3)
    half = np.cos(p/2)
    a = 4*half[:, :, None]*half[:, None, :]
    c = np.cos(p)
    j = np.arange(3)
    a[:, j, j] = 2*(c.sum(axis=1)[:, None]-c)
    d = (7/60-12/84)*np.eye(3)-a/84
    values = np.linalg.eigvalsh(d)
    assert abs(values[0, 0]+71/420) < 1e-14
    assert np.argmin(values) == 0
    separation = np.partition(values.flatten(), 1)[1]-values[0, 0]
    print(f"N={n:2d}  minimum at zero momentum, second-order splitting times N^2 "
          f"{separation*n*n:.8f}")


def counterexamples():
    for last in (64, 256, 1024, 4096):
        omega = [2*sin(pi/n) for n in range(6, last+1, 2)]
        drops = sum(max(log(x/y), 0) for x, y in zip(omega, omega[1:]))
        assert abs(drops-log(omega[0]/omega[-1])) < 1e-12
        f = [(-1)**k/(4*(1+pi*(k+0.5))) for k in range(last)]
        oscillating = sum(max(x-y, 0) for x, y in zip(f, f[1:]))
        print(f"cutoff {last:4d}  acoustic log loss {drops:.6f}  "
              f"oscillatory lower bound {oscillating:.6f}")


def feedback():
    m, b = 1.0, 3.0
    print("Two directions: strength, log length, energy, trace ratio, cumulative log loss")
    for gamma in (0.9, 1.0):
        for u in (10, 1000, 100000):
            ratio = u/(1+u)
            weight = gamma*m*b*ratio
            disc = ((b-m)**2 + 4*weight)**0.5
            energy = 2*m*b*((1-gamma)+gamma/(1+u))/(m+b+disc)
            derivative = -gamma*m*b/((1+u)**2*disc)
            exact = np.linalg.eigvalsh([[m, weight**0.5], [weight**0.5, b]])[0]
            assert abs(energy-exact) < 1e-14
            z = 1+weight/(b-energy)**2
            assert abs(derivative*z+gamma*m*b/((1+u)**2*(b-energy))) < 1e-15
            print(f"{gamma:.1f} {u:6d}  {energy:.9f} {1+derivative/energy:.9f} "
                  f"{log(m/energy):.8f}")


if __name__ == "__main__":
    constants()
    c6, c8 = connected(6), connected(8)
    assert c6 == c8
    for size in (6, 12, 24, 48):
        band(size)
    counterexamples()
    feedback()
