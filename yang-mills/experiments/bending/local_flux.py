from itertools import product
from math import pi, sqrt

import numpy as np
from scipy.linalg import expm
from scipy.stats import binom

rng = np.random.default_rng(20261216)


def holonomy(u, start, steps):
    x = np.asarray(start).copy()
    mat = np.eye(2)
    for step in steps:
        axis = abs(step) - 1
        if step < 0:
            x[axis] = (x[axis] - 1) % u.shape[axis]
        v = u[tuple(x) + (axis,)]
        mat = mat @ (v if step > 0 else v.conj().T)
        if step > 0:
            x[axis] = (x[axis] + 1) % u.shape[axis]
    assert np.array_equal(x, start)
    assert abs(mat.trace().imag) < 1e-12
    return mat.trace().real / 2


def lattice():
    n = 6
    q = rng.normal(size=(n, n, n, 4, 4, 4))
    q /= np.linalg.norm(q, axis=-1, keepdims=True)
    a, b, c, d = np.moveaxis(q, -1, 0)
    z, w = a + 1j * b, c + 1j * d
    u = np.stack([z, w, -w.conj(), z.conj()], axis=-1).reshape(q.shape[:-1] + (2, 2))

    def readings(v):
        unmarked, marked = [], []
        line = [1] * n
        detour = [2, 1, -2] + [1] * (n - 1)
        for j in range(n):
            other = holonomy(v, (j, 2, 0, 0), line)
            unmarked.append(holonomy(v, (j, 0, 0, 0), line) * other)
            marked.append(holonomy(v, (j, 0, 0, 0), detour) * other)
        return np.array([unmarked, marked])

    raw = readings(u)
    assert np.ptp(raw[0]) < 1e-14 and np.ptp(raw[1]) > 1e-3
    x = (n - 1, n - 1, n - 1, 1)
    loops = [[i, j, -i, -j] for i in range(1, 4) for j in range(i + 1, 5)]
    plaquettes = [holonomy(u, x, loop) for loop in loops]
    wound = [holonomy(u, x, [i] * n) for i in range(1, 4)]
    for signs in product([-1, 1], repeat=3):
        v = u.copy()
        for i, sign in enumerate(signs):
            index = [slice(None)] * 4 + [i]
            index[i] = n - 1
            v[tuple(index)] *= sign
        np.testing.assert_allclose(readings(v), raw, atol=1e-14, rtol=0)
        np.testing.assert_allclose([holonomy(v, x, l) for l in loops], plaquettes)
        np.testing.assert_allclose(
            [holonomy(v, x, [i] * n) for i in range(1, 4)], np.multiply(signs, wound)
        )

        def vertex(lift, signs=signs):
            return np.prod([signs[i] ** (lift[i] // n) for i in range(3)])

        for y in product(range(n - 1, n + 2), repeat=3):
            lift = list(y) + [1]
            for i in range(4):
                end = lift.copy()
                end[i] += 1
                e = tuple(t % n for t in lift) + (i,)
                np.testing.assert_allclose(v[e], vertex(lift) * vertex(end) * u[e])
    print("All 8 center operations, including temporal faces and a 3-seam patch, pass.")
    print(
        "Longitudinal ranges of a neutral pair, straight / marked:",
        f"{np.ptp(raw[0]):.3e} / {np.ptp(raw[1]):.6f}",
    )


def residual():
    states = list(product([-1, 1], repeat=2))
    z, sign = np.array(states, dtype=float).T
    r = 0.3
    print("Slow sign test: delta, d_1, centered norm, normalized overlap with z")
    for delta in [1e-2, 1e-4, 1e-6]:
        generator = np.zeros((4, 4))
        for i, (x, y) in enumerate(states):
            generator[i, states.index((-x, y))] = r
            generator[i, states.index((x, -y))] = delta * (1 + x / 2)
            generator[i, i] = -generator[i].sum()
        tr = expm(generator)
        assert np.allclose(tr, tr.T)
        np.testing.assert_allclose(tr @ z, np.exp(-2 * r) * z)
        pair = sign * (tr @ sign)
        d1 = 1 - pair.mean()
        remainder = pair - pair.mean()
        sd = np.sqrt(np.mean(remainder**2))
        overlap = np.mean(remainder * z) / sd
        assert np.isclose(overlap, -1.0, atol=1e-12, rtol=0)
        assert 0 < sd < d1 < 2 * delta
        error = tr @ (z * sign) - sign * (tr @ z)
        assert np.mean(error**2) <= 2 * d1
        print(f"  {delta:.0e}  {d1:.4e}  {sd:.4e}  {overlap:.9f}")


def reflection():
    half = 128
    rates = np.array([0, 0.003, 0.025, 0.09, 0.31])
    amps = rng.normal(size=10) + 1j * rng.normal(size=10)

    def v(q):
        return amps * np.r_[np.exp(-rates * q), np.exp(-rates * (half - q))]

    def diff(q, s):
        return v(q - s) + v(q + s) - 2 * v(q)

    def norm2(x):
        return np.vdot(x, x).real

    b = max(norm2(v(0)), norm2(v(half)))
    err = 0
    cases = 0
    for s in range(2, 34, 2):
        for q in range(2 * s, half - 2 * s + 1):
            w = diff(q, s)
            left = np.vdot(w, diff(q, 2 * s)).real
            right = 4 * norm2(w) + norm2(diff(q + s // 2, s) - diff(q - s // 2, s))
            err = max(err, abs(left - right))
            assert 4 * np.linalg.norm(w) <= np.linalg.norm(diff(q, 2 * s)) + 1e-13
            assert np.linalg.norm(w) * min(q, half - q) ** 2 <= 16 * sqrt(b) * s**2
            cases += 1
    assert err < 1e-13
    print(f"Torus reflection identity: {cases} cases, maximum error {err:.2e}")


def free_counts():
    cutoff, k = 2.0, 1.0
    for m in (0.0, 0.8):
        ball = (cutoff**2 - m**2) ** 1.5 / (6 * pi**2)
        disk = (cutoff**2 - m**2 - k**2) / (4 * pi)
        print(f"Free scalar m={m}, M=2, k=1: j, K/L^3, K(k)/L^2, min E(k)")
        for j in (4, 8, 16, 32, 64):
            length = 2 * pi * j
            a = length / (4 * j**2)
            mass = m or 1 / length
            cap = cutoff**2 - mass**2
            nmax = int(pi * cutoff * j / 2) + 1
            assert nmax < 2 * j**2
            points = np.arange(-nmax, nmax + 1) / j
            squares = (2 * np.sin(points * a / 2) / a) ** 2
            jk = (2 * np.sin(k * a / 2) / a) ** 2
            xy = squares[:, None] + squares[None, :]
            count3 = np.searchsorted(np.sort(squares), cap - xy).sum()
            count2 = np.count_nonzero(xy < cap - jk)
            b, d = count3 / length**3, count2 / length**2
            limit = sqrt(mass**2 + jk)
            print(f"  {j:2d}  {b:.7f}  {d:.7f}  {limit:.7f}")
        assert abs(b / ball - 1) < 0.002
        assert abs(d / disk - 1) < 0.002
        print(f"  inf {ball:.7f}  {disk:.7f}  {sqrt(k * k + m * m):.7f}")


def fourier():
    print("Free Fourier test: N, L^3 times weight at (1,1,1), weight of plane p1=0")
    for j in (2, 3, 4, 5, 6):
        n = 4 * j**2
        length = 2 * pi * j
        a = length / n
        p2 = (2 * np.sin(pi * np.fft.fftfreq(n)) / a) ** 2
        energy = np.sqrt(p2[:, None, None] + p2[None, :, None] + p2 + length**-2)
        density = np.exp(-energy) / (2 * energy)
        cov = np.fft.ifftn(density).real / a**3
        plane = cov[:, 0, 0].mean() / cov[0, 0, 0]
        s = 2 * j
        for axis in range(3):
            for _ in range(2):
                cov = np.roll(cov, s, axis) + np.roll(cov, -s, axis) - 2 * cov
        res = a**3 * np.fft.fftn(cov)[j, j, j]
        expected = 4**6 * density[j, j, j]
        assert abs(res - expected) < 2e-10
        assert abs(cov[:, 0, 0].mean()) < 2e-13
        print(f"  {n:3d}  {res.real:.6f}  {plane:.6f}")
    print(f"  inf  {4**6 * np.exp(-sqrt(3)) / (2 * sqrt(3)):.6f}  0")


def balanced():
    c = 0.9
    target = np.arccos(c) / pi
    print(
        "Random hyperplane test with iid spins: N, mean balance along one axis, mean q"
    )
    for n in (5, 17, 67, 257, 1031, 4099):
        assert all(n % d for d in range(2, int(sqrt(n)) + 1))
        k = np.arange(n + 1)
        discord = np.arccos(1 - 2 * k / n) / pi
        same_shift = (1 - 2 * discord)[::2] @ (2 * binom.pmf(k[::2], n, 0.5))
        balance = (1 + (n - 1) * same_shift) / n
        q = discord @ binom.pmf(k, n, (1 - c) / 2)
        assert 0 < balance < 2 / n and 0 < q <= target
        print(f"  {n:4}  {balance:.7f}  {q:.7f}")
    print(f"   inf  0          {target:.7f}")
    assert abs(q - target) < 1e-4


if __name__ == "__main__":
    lattice()
    residual()
    reflection()
    balanced()
    free_counts()
    fourier()
