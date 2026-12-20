"""Reproduce the exact Gram and Macaulay calculations using SymPy.

Run from any directory. This compares the integer quartic witnesses with the
checked Lean source without writing files. Lean does not call this script.
"""
from itertools import combinations, combinations_with_replacement
from pathlib import Path

import sympy as sp
from sympy.polys.matrices import DomainMatrix


def gram_data():
    pairs = list(combinations_with_replacement(range(4), 2))
    vertices = [(0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 0, 1), (0, 2, 1, 1),
                (1, 0, 0, 1), (1, 0, 2, 1), (2, 1, 0, 1), (1, 1, 1, 0)]
    evaluations = sp.Matrix([[v[i]*v[j] for i, j in pairs] for v in vertices])
    seed = evaluations.T * sp.diag(792, 396, 396, 12, 396, 12, 12, -11) * evaluations
    mixed = [i for i, (a, b) in enumerate(pairs) if a != b]
    metric = seed.extract(mixed, mixed)
    basis = metric.inv() * seed.extract(mixed, range(10))
    assert seed == basis.T * metric * basis and seed.rank() == 6
    assert (metric-sp.eye(6)).is_positive_definite
    coords = x, y, z, w = sp.symbols("x y z w")
    forms = sp.Matrix([x*(x-y-w), y*(y-z-w), z*(z-x-w),
                       w*w-2*w*(x+y+z)+8*(x*y+y*z+z*x)])
    quadrics = sp.Matrix([[sp.expand(q).coeff(coords[i]*coords[j]) for i, j in pairs]
                          for q in forms])
    assert quadrics * seed == sp.zeros(4, 10) and quadrics.rank() == 4

    def b(a, i, j):
        return basis[a, pairs.index(tuple(sorted((i, j))))]

    def cross(a, c, i, j, k, l):
        return b(a, i, k)*b(c, j, l) - b(a, i, l)*b(c, j, k)

    rows = list(combinations_with_replacement(combinations(range(4), 2), 2))
    rows.remove(((0, 3), (1, 2)))
    cols = list(combinations_with_replacement(range(6), 2))
    gauss = sp.Matrix([[cross(a, c, i, j, k, l) +
                        (cross(c, a, i, j, k, l) if a != c else 0)
                        for a, c in cols] for (i, j), (k, l) in rows])
    assert gauss * sp.Matrix([metric[a, c] for a, c in cols]) == sp.zeros(20, 1)
    right = sp.zeros(1, 20).col_join(1221 * gauss[:, 1:].inv())
    assert all(v.is_Integer for v in right) and gauss * right == 1221 * sp.eye(20)
    return forms.jacobian(coords).det().expand(), coords


def exponents(d):
    return [(x, y, z, d-x-y-z) for x in range(d+1)
            for y in range(d+1-x) for z in range(d+1-x-y)]


def encode(poly, d=4):
    if d == 0:
        return str(poly.get((), 0))
    n = 1 + max((k[0] for k in poly), default=-1)
    return "[" + ",".join(encode({k[1:]: v for k, v in poly.items() if k[0] == i}, d-1)
                          for i in range(n)) + "]"


def check_certificates():
    source = Path(__file__).parent / "lean/local_embedding/macaulay.lean".read_text()

    def check(name, terms):
        assert f"def {name} : Poly :=\n  {encode(terms)}\n" in source, name

    f, coords = gram_data()
    high, low = exponents(9), exponents(6)
    count = len(low)
    matrix = sp.zeros(len(high), 4*count)
    for i, x in enumerate(coords):
        partial = sp.Poly(f.diff(x), coords)
        check(f"g{i}", partial.as_dict())
        for j, t in enumerate(low):
            for m, a in partial.terms():
                row = high.index(tuple(u+v for u, v in zip(m, t)))
                matrix[row, i*count+j] = a
    pivots = matrix.rref()[1]
    assert len(pivots) == 220
    square = matrix[:, pivots]
    powers = [tuple(9 if j == i else 0 for j in range(4)) for i in (0, 3)]
    targets = sp.eye(220).extract(range(220), [high.index(t) for t in powers])
    solution, denominator = DomainMatrix.from_Matrix(square).solve_den(
        DomainMatrix.from_Matrix(targets))
    solution = solution.to_Matrix()
    assert square * solution == denominator * targets
    for i, t in enumerate(powers):
        divisor = sp.igcd(int(denominator), *map(int, solution.col(i)))
        terms = [{} for _ in range(4)]
        for idx, v in zip(pivots, solution.col(i)):
            if v:
                terms[idx//count][low[idx % count]] = int(v)//divisor
        for j, values in enumerate(terms):
            check(f"u{i}{j}", values)
        check(f"r{i}", {t: -int(denominator)//divisor})
    print("Gram identities and both Macaulay certificates verified.")


if __name__ == "__main__":
    check_certificates()
