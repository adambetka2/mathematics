from collections import deque
from itertools import product

from sympy import I, Matrix, Rational, eye, kronecker_product, sqrt, zeros

Id = eye(2)
X = Matrix([[0, 1], [1, 0]])
Y = Matrix([[0, -I], [I, 0]])
Z = Matrix.diag(1, -1)
pauli = dict(I=Id, X=X, Y=Y, Z=Z)
basis = {
    a + b: kronecker_product(pauli[a], pauli[b])
    for a, b in product(pauli, repeat=2)
    if a + b != "II"
}
probes = ("XI", "YI", "ZI")
commands = {
    "H": kronecker_product((X + Z) / sqrt(2), Id),
    "S": kronecker_product(Matrix.diag(1, I), Id),
    "swap": eye(4)[[0, 2, 1, 3], :],
    "CNOT": eye(4)[[0, 1, 3, 2], :],
}


def coordinates(h):
    assert h == h.H and h.trace() == 0
    return Matrix([[(h * b).trace() / 4 for b in basis.values()]])


def design(gates):
    for u in gates.values():
        assert u.H * u == eye(4)
    rows = zeros(0, 15)
    queue = deque(((), probe, basis[probe]) for probe in probes)
    kept = []
    while queue:
        word, probe, h = queue.popleft()
        extended = rows.col_join(coordinates(h))
        if extended.rank() == rows.rows:
            continue
        rows = extended
        kept.append((word, probe, h))
        for name, u in gates.items():
            queue.append(((name,) + word, probe, u.H * h * u))
    for word, probe, h in kept:
        u = eye(4)
        for name in word:
            u = gates[name] * u
        assert h == u.H * basis[probe] * u
        for g in gates.values():
            assert rows.col_join(coordinates(g.H * h * g)).rank() == rows.rows
    nullity = 15 - len(probes)
    settings = {w for w, _, _ in kept if w}
    assert len(settings) <= nullity and max(map(len, settings), default=0) <= nullity
    return rows, kept


def compare():
    family = [(eye(4) + sign * basis["ZZ"]) / 4 for sign in (-1, 1)]
    for rho in family:
        assert rho.trace() == 1 and rho.is_positive_semidefinite
    for n, rank in ((2, 3), (3, 6), (4, 15)):
        gates = dict(list(commands.items())[:n])
        rows, kept = design(gates)
        assert rows.rows == rank
        profile = [sum(len(w) <= j for w, _, _ in kept)
                   for j in range(1 + max(len(w) for w, _, _ in kept))]
        print(", ".join(gates), "  ranks by depth", profile, "  blind", 15 - rows.rows)
        if rank < 15:
            assert all((h * (family[1] - family[0])).trace() == 0 for _, _, h in kept)
            continue
        decoder = coordinates(basis["ZZ"]) * rows.inv()
        reconstructed = sum((c * h for c, (_, _, h) in zip(decoder, kept)), zeros(4))
        assert reconstructed == basis["ZZ"]
        print("  ZZ =", [(c, *word, "read " + probe)
                            for c, (word, probe, _) in zip(decoder, kept) if c])
        assert [(reconstructed * rho).trace() for rho in family] == [-1, 1]


def conditioning():
    a = Rational(1, 1000)
    u = (eye(4) - I * a * basis["YZ"]) / sqrt(1 + a**2)
    assert u.H * u == eye(4)
    c, s = (1 - a**2) / (1 + a**2), 2 * a / (1 + a**2)
    assert (u.H * basis["XI"] * u).applyfunc(lambda z: z.expand()) == (
        c * basis["XI"] + s * basis["ZZ"])
    assert (u.H * basis["ZZ"] * u).applyfunc(lambda z: z.expand()) == (
        -s * basis["XI"] + c * basis["ZZ"])
    noise = Rational(1, 1000)
    x, z = 1, 0
    print("Depth   ZZ response   exact minimax error (rounded)")
    for depth in range(1, 101):
        x, z = c * x - s * z, s * x + c * z
        if depth in (1, 10, 100):
            assert x**2 + z**2 == 1 and z > 0
            error = min(1, noise / z)
            assert abs(z * error) <= noise
            print(f"{depth:5d}   {float(z):11.8f}   {float(error):.8f}")


if __name__ == "__main__":
    compare()
    conditioning()
