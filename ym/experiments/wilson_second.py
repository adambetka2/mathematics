"""Exact certificate for eliminating the internal walls of a 4^4 Wilson cell.

Run with Python, numpy, scipy and python-flint. Floating point proposes an
inverse numerator and two changes of basis. All conclusions are checked using
integer arithmetic. Do not run with assertions disabled.
"""

from itertools import product

import numpy as np
from flint import fmpz_mat
from scipy.linalg import qr
from wilson_filling import geometry, step


def Z(array):
    return fmpz_mat(array.tolist())


def cell():
    # Keep one spoke at the root fixed and fix a tree on the 81 inner sites.
    _, free, faces = geometry(4)
    inside = set(product(range(1, 4), repeat=4))
    root = ((0, 1, 1, 1), 0)
    tree = {root}
    for x in inside:
        if max(x) > 1:
            k = max(i for i in range(4) if x[i] > 1)
            tree.add((step(x, k, -1), k))
    edges = {e for face in faces for e in face if e[0] in inside or step(*e) in inside}
    active = [face for face in faces if any(e in edges for e in face)]
    index = {e: k for k, e in enumerate(sorted(edges - tree))}
    assert len(index) == len(free) == 351 and len(active) == 864
    spokes = [
        k for e, k in index.items() if e[0] not in inside or step(*e) not in inside
    ]
    a = np.zeros((len(active), len(index)), dtype=np.int64)
    words, outer = [], []
    for p, face in enumerate(active):
        # Record the signed free factors and the position of the boundary twist.
        slots = [j for j, e in enumerate(face) if e not in edges]
        if slots:
            assert len(slots) == 1 or (
                len(slots) == 2 and (slots[1] - slots[0]) % 2 == 1
            )
            outer.append(p)
        word = []
        for j, (e, sign) in enumerate(zip(face, (1, 1, -1, -1))):
            if e in index:
                a[p, index[e]] = sign
                word.append((index[e], sign))
            elif slots and j == slots[0]:
                word.append((-1, 1))
        words.append(word)
    # Choose removed twists by pivoting. A unimodular minor proves this is
    # a full section for the changes of frame at the outer ends of the spokes.
    assert len(outer) == 648 and len(spokes) == 215
    incidence = a[outer][:, spokes]
    assert np.count_nonzero(a[:, spokes]) == np.count_nonzero(incidence)
    piv = qr(incidence.T.astype(float), mode="economic", pivoting=True)[2][
        : len(spokes)
    ]
    assert abs(Z(incidence[piv]).det()) == 1
    rows = np.array(sorted(set(outer) - set(np.array(outer)[piv])))
    return active, a, words, rows


def fill(a, words, rows):
    # All arrays used in the phase sums are integers with denominator d.
    # Gram entries are at most 864. The inverse numerator is checked exactly.
    d = 260649984
    gram = a.T @ a
    c = np.rint(np.linalg.inv(gram.astype(float)) * d).astype(np.int64)
    assert c.min() >= -500000000 and c.max() <= 500000000
    assert Z(gram) * Z(c) == d * Z(np.eye(len(c), dtype=np.int64))
    u = -c @ a[rows].T
    f = a @ u
    f[rows, np.arange(len(rows))] += d
    assert not np.any(a.T @ f)
    pairs, omega = [], []
    tw = {p: k for k, p in enumerate(rows)}
    for p, word in enumerate(words):
        s = np.zeros(len(rows), dtype=np.int64)
        old = []
        for k, sign in word:
            if k == -1:
                if p in tw:
                    s[tw[p]] += d
                continue
            if sign < 0:
                s -= u[k]
            for i, di, si in old:
                pairs.append((i, k, di * sign, p))
                omega.append((f[p] + 2 * (si - s)) * (di * sign))
            old.append((k, sign, s.copy()))
            if sign > 0:
                s += u[k]
        assert np.array_equal(s, f[p])
    assert len(pairs) == 1742
    print(f"active faces={len(f)}, free links={len(c)}, twist directions={len(rows)}")
    print(f"checked exact inverse, denominator={d}, ordered face pairs={len(pairs)}")
    return d, c, f, np.array(pairs).T, np.array(omega)


def spin4(c, f, pairs, omega, d):
    # Return d^4 times the spin form. The only products of two large
    # integers before conversion to FLINT use |c| <= 5e8, hence fit int64.
    i, j, signs, face = pairs
    w = Z(omega)
    z = Z(f)
    weights = 2 * c[i, j] * signs
    per_face = np.zeros(len(f), dtype=np.int64)
    np.add.at(per_face, face, weights)
    direct = d * (
        w.transpose() * (Z(np.diag(weights)) * w)
        - z.transpose() * (Z(np.diag(per_face)) * z)
    )
    kernel = 2 * (
        c[i[:, None], i] * c[j[:, None], j] - c[i[:, None], j] * c[j[:, None], i]
    )
    return direct + w.transpose() * (Z(kernel) * w)


def stars(active, f, d):
    # For the graph K_{2,2,2,2}, use the Moore-Penrose inverse times 192.
    same_pair = np.kron(np.eye(4, dtype=np.int64), np.ones((2, 2), dtype=np.int64))
    eye = np.eye(8, dtype=np.int64)
    all_ones = np.ones((8, 8), dtype=np.int64)
    lap = 6 * eye - all_ones + same_pair
    # Eigenvalues 6 on antisymmetric pairs, 8 on centered pair means.
    g = 32 * eye - 4 * same_pair - 3 * all_ones  # 192 times inverse
    assert not np.any(g.sum(axis=1))
    assert np.array_equal(g @ lap, 192 * eye - 24 * all_ones)
    assert d % 192 == 0
    hit = np.zeros(len(active), dtype=np.int64)
    total = fmpz_mat(len(f.T), len(f.T))
    for center in product((1, 3), repeat=4):
        skew = np.zeros((8, 8, len(f.T)), dtype=np.int64)
        for p, face in enumerate(active):
            ends = []
            for e, sign in zip(face, (1, 1, -1, -1)):
                if e[0] == center:
                    ends.append((2 * e[1], sign))
                if step(*e) == center:
                    ends.append((2 * e[1] + 1, -sign))
            if ends:
                (i, sign), (j, other) = ends
                assert sign == -other
                hit[p] += 1
                skew[i, j] = sign * f[p]
                skew[j, i] = -sign * f[p]
        assert not np.any(skew.sum(axis=1))
        w = Z(skew.reshape(64, -1))
        total += w.transpose() * (Z(np.kron(g, g)) * w)
    assert hit.max() == 1 and hit.sum() == 384
    return (d // 192) ** 2 * total, hit


def positive(matrix, name):
    assert matrix == matrix.transpose()
    floating = np.array(matrix.tolist(), dtype=float)
    floating /= np.max(np.abs(floating))
    basis = np.rint(2**24 * np.linalg.inv(np.linalg.cholesky(floating))).astype(
        np.int64
    )
    b = Z(basis)
    h = (b * matrix * b.transpose()).tolist()
    # Strictly positive diagonal dominance after exact integer congruence
    # proves positive definiteness and simultaneously certifies full rank.
    margin = min(2 * row[i] - sum(map(abs, row)) for i, row in enumerate(h))
    assert margin > 0
    print(f"{name}: exact positive diagonal dominance, size={len(h)}")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    active, a, words, rows = cell()
    d, c, f, pairs, omega = fill(a, words, rows)
    # Diagonal of the face-space projector. Both contractions are safe:
    # each row of a has at most four nonzero entries, all unit.
    p = ((a @ c) * a).sum(axis=1)
    first, hit = stars(active, f, d)
    assert np.all(50 * (24 * p - 7 * d * hit) > 24 * d)
    print("16 first cells, contact gain > 1/50 on every active face")
    increment = spin4(c, f, pairs, omega, d) - first
    q = d**2 * (Z(f).transpose() * Z(f))
    positive(q, "active curvature")
    positive(160 * increment - q, "second spin gain > 1/160")
    return active, rows, f, d, p, hit, increment


if __name__ == "__main__":
    main()
