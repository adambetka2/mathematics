"""Independent coefficient tests for shift-band.md.

Compute LF from all incident plaquettes, sample Fourier series on a
four-link circle and compare the highest mode. Separately test the
least singular value of multiplication on the two-spinor factors.
"""

from itertools import product

import numpy as np
from scipy.linalg import expm
from shifted_information import basis_su

ZERO = (0,) * 4


def move(x, i, sign=1):
    return tuple(a + sign * (i == j) for j, a in enumerate(x))


def face(x, i, j):
    return (((x, i), 1), ((move(x, i), j), 1),
            ((move(x, j), i), -1), ((x, j), -1))


def touching(edges):
    out = set()
    for x, i in edges:
        for j in range(4):
            if i != j:
                for y in (x, move(x, j, -1)):
                    out.add(face(y, min(i, j), max(i, j)))
    return sorted(out)


def adj(x):
    return x.conj().swapaxes(-1, -2)


def trace(x):
    return np.trace(x, axis1=-1, axis2=-2).real / x.shape[-1]


def jet(square, field, selected, generators):
    path = [(field[e] if s > 0 else adj(field[e])) for e, s in square]
    n = path[0].shape[-1]
    result = np.zeros((len(path[0]), len(selected), len(generators)))
    for i, (e, sign) in enumerate(square):
        if e not in selected:
            continue
        j = i if sign > 0 else (i + 1) % 4
        loop = np.eye(n)
        for u in path[j:] + path[:j]:
            loop = loop @ u
        result[:, selected.index(e)] += sign * np.einsum(
            "tij,aji->ta", loop, generators
        ).real / n
    return trace(path[0] @ path[1] @ path[2] @ path[3]), result


def fourier(a, j):
    return np.fft.fft(a)[j] / len(a)


def check_force(n, beta, power, rng):
    p = face(ZERO, 0, 1)
    w = face(move(ZERO, 2), 0, 1)
    selected = [e for e, s in p + w]
    action = touching(selected)
    assert len(action) == 38
    mult = {e: s for e, s in p}
    basis = basis_su(n)
    t = np.arange(256) * 2 * np.pi / 256
    h = np.array([n - 1] + [-1] * (n - 1))
    u = {}
    for e in sorted({e for s in action for e, _ in s}):
        a = rng.normal(size=len(basis)) * (0.32 / n)
        x = expm(np.einsum("a,aij->ij", a, basis))
        u[e] = np.exp(1j * mult.get(e, 0) * t[:, None] * h)[:, :, None] * x

    f, df = jet(p, u, selected, basis)
    g, dg = jet(w, u, selected, basis)
    score = sum(jet(sq, u, selected, basis)[1] for sq in action)
    z = f**power * g
    dz = (power * f**(power-1) * g)[:, None, None] * df + f[:, None, None]**power * dg
    # The unweighted Laplacian uses all three or n^2 - 1 axes.
    lap = 4 * (n*n - 1) * (power+1) * z
    if power > 1:
        lap -= power * (power-1) * f**(power-2) * g * np.sum(df**2, axis=(1, 2))
    value = lap - beta * np.sum(score * dz, axis=(1, 2))
    freq = 4 * (n - 1)
    top = freq * power
    prediction = beta * top * fourier(f, freq) * fourier(z, top)
    assert abs(prediction) > 1e-8
    err = abs(fourier(value, top + freq) / prediction - 1)
    assert err < 2e-8
    return err


def spinor(n):
    k = np.arange(n+1)
    a = np.zeros((2, n+2, n+1))
    a[0, k, k] = np.sqrt(n+1-k)
    a[1, k+1, k] = np.sqrt(k+1)
    return a


def contraction(n, m):
    return sum(np.kron(a, b) for a, b in zip(spinor(n), spinor(m)))


def fock():
    errors = []
    for n, m in product(range(10), repeat=2):
        u = contraction(n, m)
        v = (n + m + 2) * np.eye(u.shape[1])
        if n*m:
            prev = contraction(n-1, m-1)
            v += prev @ prev.T
        errors += [np.max(abs(u.T @ u - v)),
                   abs(np.linalg.eigvalsh(u.T @ u)[0] - (n+m+2))]
    assert max(errors) < 1e-10
    print(f"Fischer commutator and minimum at 100 degree pairs, maximum error {max(errors):.3g}")


if __name__ == "__main__":
    fock()
    rng = np.random.default_rng(8143)
    for n in range(2, 7):
        err = max(check_force(n, b, d, rng)
                  for b, d in product((0.3, 3.2, 31.7), (1, 2, 3)))
        print(f"SU({n}) full Wilson drift, 38 incident faces, 9 tests, max relative error {err:.3g}")

