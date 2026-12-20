"""Finite cross-checks for the Wilson slice exchange calculation.

Run from the root with OPENBLAS_NUM_THREADS=1 uv run python -B ym/experiments/slice_swap.py
The cube integration and parity enumeration use exact arithmetic. The Fourier
and open-projection checks use double precision and do not prove a limit.
"""
from fractions import Fraction
from itertools import combinations, product
import numpy as np


def move(x, i, step=1):
    return tuple(c + (step if j == i else 0) for j, c in enumerate(x))


def face_edges(p):
    x, i, j = p
    return ((x, i), (move(x, i), j), (move(x, j), i), (x, j))


def incident(edge):
    x, i = edge
    for j in range(4):
        if i != j:
            for y in (x, move(x, j, -1)):
                yield y, min(i, j), max(i, j)


def completions(seed, limit=6):
    """Complete distinct prescribed faces to a mod-2 cycle on Z^4."""
    seen, cycles = set(), set()

    def rec(faces, odd):
        if faces in seen:
            return
        seen.add(faces)
        if not odd:
            cycles.add(faces)
            return
        if len(odd) > 4 * (limit - len(faces)):
            return
        for p in incident(min(odd)):
            if p not in faces:
                rec(faces | {p}, odd.symmetric_difference(face_edges(p)))

    boundary = set()
    for p in seed:
        boundary.symmetric_difference_update(face_edges(p))
    rec(frozenset(seed), boundary)
    return cycles


def quat_mul(x, y):
    """Signed quaternion basis units, numbered ±1, ±2, ±3, ±4."""
    table = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    return table[abs(x)-1][abs(y)-1] * (1 if x*y > 0 else -1)


def cube_integral(faces):
    """Tree gauge. Every surviving quaternion appears exactly twice."""
    edges = [e for p in faces for e in face_edges(p)]
    assert len(set(edges)) == 12 and all(edges.count(e) == 2 for e in edges)
    parent, tree, free = {}, {}, []

    def root(x):
        while x in parent:
            x = parent[x]
        return x

    for e in sorted(set(edges)):
        x, i = e
        a, b = root(x), root(move(x, i))
        if a != b:
            parent[a], tree[e] = b, 1
        else:
            free.append(e)
    assert len(tree) == 7 and len(free) == 5
    total = 0
    for values in product(range(1, 5), repeat=5):
        links = tree | dict(zip(free, values))
        value = 1
        for p in faces:
            q = 1
            for j, e in enumerate(face_edges(p)):
                u = links[e]
                q = quat_mul(q, -u if j >= 2 and u != 1 else u)
            value *= q if abs(q) == 1 else 0
        total += value
    return Fraction(total, 4**5)


def exact():
    x = (0, 0, 0, 0)
    a, b = (x, 0, 1), (move(x, 3), 0, 1)
    assert not completions([a], 5)
    assert not completions([a, b], 5)
    cycles = completions([a, b])
    expected = frozenset((y, i, j) for i, j, k in
                         [(0, 1, 3), (0, 3, 1), (1, 3, 0)] for y in (x, move(x, k)))
    assert cycles == {expected}
    value = cube_integral(expected)
    assert value == Fraction(1, 1024)
    print("Distinct mod-2 completions through degree four:", len(cycles))
    print("Exact normalized SU(2) cube integral:", value)


def fourier(b):
    h = np.arange(b)
    s = 2 - 2*np.cos(2*np.pi*h/b)
    a = s[:, None] + s[None, :]
    # Do not allocate a four-dimensional mesh for the larger checks.
    k = 0.
    for u in s:
        for v in s:
            k += np.sum(np.divide(a, a+u+v, out=np.zeros_like(a),
                                  where=(a+u+v) > 0)) * (1-v/2)
    k /= b**4
    assert k >= 1/49 - 1e-12
    print(f"Periodic side {b:2d}   adjacent covariance {k:.10f}")


def open_cube(b):
    vertices = list(product(range(b), repeat=4))
    # Fix the path from the low corner that increments axes in order.
    ed = [(x, i) for x in vertices for i in range(4)
          if x[i]+1 < b and any(x[j] for j in range(i+1, 4))]
    index = {e: k for k, e in enumerate(ed)}
    faces = [(x, i, j) for x in vertices for i, j in combinations(range(4), 2)
             if max(x[i], x[j])+1 < b]
    d = np.zeros((len(faces), len(ed)))
    for row, face in enumerate(faces):
        for j, edge in enumerate(face_edges(face)):
            if edge in index:
                d[row, index[edge]] = 1 if j < 2 else -1
    assert len(ed) == 4*(b-1)*b**3-b**4+1
    u, r = np.linalg.qr(d, mode="reduced")
    assert np.min(np.abs(np.diag(r))) > 1e-9
    rows = {p: k for k, p in enumerate(faces)}
    pair = [(row, rows[(move(x, 3), i, j)]) for (x, i, j), row in rows.items()
            if i == 0 and j == 1 and x[3]+1 < b]
    q = np.array([u[i] @ u[j] for i, j in pair])
    assert len(q) == (b-1)**3*b
    assert (q @ q) / b**4 > 1/(2*49**2)
    print(f"Open side {b:2d}       pairs {len(q):4d}   sum(k^2)/b^4 {(q @ q)/b**4:.10f}")


def signs(n):
    k = np.array([[.8, .2], [.2, .8]])
    p = np.ones((1, 1))
    for _ in range(n):
        p = np.kron(p, k)
    eig = np.linalg.eigvalsh(p)
    h = np.sqrt(p)
    assert np.isclose(eig[-2], .6)
    assert np.isclose(np.mean(h @ h.T), .9**n)
    print(f"Signs {n:2d}           second eigenvalue {eig[-2]:.6f}   mean affinity {.9**n:.9f}")


if __name__ == "__main__":
    exact()
    for b in (4, 8, 16, 32, 64):
        fourier(b)
    for b in (2, 3, 4):
        open_cube(b)
    for n in (1, 3, 6):
        signs(n)
