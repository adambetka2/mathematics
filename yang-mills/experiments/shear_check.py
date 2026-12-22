from functools import cache
from itertools import product
from math import exp, expm1, pi, prod, sqrt

import numpy as np


def constants():
    delta = 1e-27
    floor = 2**-54 / 80**5
    low, high = 9 * delta, 9 * delta * (16 + 512 * 1e12)
    assert low < floor and high < 2**60 * floor
    print(f"descent  {low:.6g} < {floor:.6g}   {high:.6g} < {2**60 * floor:.6g}")
    print(f"one Maxwell field   point norm >= {sqrt(2) / pi**2:.9g}")

    q = exp(-128)
    c = 288 * 81 * q / (16 * pi**2 * (1 - q))
    psi = 4 * q * (1 + 2 / expm1(pi / (2 * sqrt(3)))) ** 3
    scalar = c * prod(range(1, 32, 2)) ** (1 / 16) * exp(15 * psi / 16)
    assert c < 4e-54 and psi < 2e-54 and scalar < 5e-53
    print(f"scalar mL=256   image <= {c:.8g}   Psi <= {psi:.8g}   D <= {scalar:.8g}")

    v = expm1(1e-4) * (32 / 31) ** 21
    tree = v / (1 - 400 * v)
    assert 400 * v < 1 and tree < 1 / 32 and 32 / 31 * (1 + tree) < 1.05
    length = 1024
    psi = (192 * length**4 / 31) * 2 ** (1 - length // 4)
    root = length**4 * 1.05 ** (6144 / 16) * 2 ** ((1 - 4 * length) / 16)
    wilson = root * exp(15 * psi / 16)
    assert psi < 1.2e-64 and wilson < 1.4e-57
    print(f"Wilson L=1024, beta=5e-5   tree <= {tree:.8g}   Psi <= {psi:.8g}   D <= {wilson:.8g}")


def check_cuts():
    field, coupling, length = 0.13, 1.6, 4
    spins = np.array([-1, 1])
    transfer = np.exp(coupling * np.outer(spins, spins) +
                      field * (spins[:, None] + spins[None, :]) / 2)
    spectrum = np.linalg.eigvalsh(transfer)
    z1, z2 = (sum(spectrum**k) for k in (length, 2 * length))
    swap = 0.0
    for row in product((-1, 1), repeat=2 * length):
        action = sum(row[i - 1] * x for i, x in enumerate(row))
        delta = (row[-1] - row[length - 1]) * (row[length] - row[0])
        swap += exp(coupling * (action + delta) + field * sum(row))
    assert abs(swap / z1**2 - 1) < 1e-12

    cuts = np.zeros(3)
    for row in product((-1, 1), repeat=length):
        action = sum(row[i - 1] * x for i, x in enumerate(row))
        y1 = exp(-coupling * row[-1] * row[0])
        y2 = exp(-coupling * row[length // 2 - 1] * row[length // 2])
        cuts += exp(coupling * action + field * sum(row)) * np.array([1, y1, y1 * y2])
    ratio = cuts[0] * cuts[2] / cuts[1] ** 2
    top = z1 / spectrum[-1] ** length
    assert abs(cuts[0] / z1 - 1) < 1e-12
    assert 1 <= top <= ratio and top <= z1**2 / z2 <= top**2
    print(f"seams   exp(Psi)={swap/z2:.9g}   exp(X)={top:.9g}   cut ratio={ratio:.9g}")


def frequencies(length, axis, dimension):
    p = 2 * pi * np.arange(length) / length
    return p.reshape((1,) * axis + (-1,) + (1,) * (dimension - axis - 1))


def log_partition(sides, mass):
    modes = sum(4 * np.sin(frequencies(n, i, 4) / 2) ** 2 for i, n in enumerate(sides))
    return -0.5 * np.log(mass**2 + modes).sum()


def thermal_defect(length, mass):
    p = 2 * length
    modes = sum(4 * np.sin(frequencies(p, i, 3) / 2) ** 2 for i in range(3))
    decay = np.exp(-2 * length * np.arcsinh(np.sqrt(mass**2 + modes) / 2))
    psi = np.sum(np.log1p(decay) - np.log1p(-decay))
    determinant = 2 * log_partition((p, p, p, length), mass) - log_partition((p,) * 4, mass)
    assert abs(determinant - psi) < 1e-9
    return psi


def wick(matrix):
    @cache
    def recurse(bits):
        if not bits:
            return 1.0
        i = bits.bit_length() - 1
        rest = bits ^ (1 << i)
        return sum(matrix[i, j] * recurse(rest ^ (1 << j)) for j in range(i) if rest & (1 << j))

    return recurse((1 << len(matrix)) - 1)


def periodic_moment(period, length, mass, cells):
    points = length * np.array(list(product(*(range(n) for n in cells))))
    offsets = (points[:, None] - points[None, :]) % period
    assert np.all((2 * offsets[:, :, 0]) % period == 0)
    moment = 1.0
    p = [frequencies(period, i, 4) for i in range(4)]
    laplace = mass**2 + sum(4 * np.sin(x / 2) ** 2 for x in p)
    for axis in (0, 3):
        covariance = np.fft.ifftn(np.sin(p[axis]) ** 2 / laplace).real
        moment *= wick(length**4 * covariance[tuple(offsets.transpose(2, 0, 1))])
    return moment


def periodic_check(mass, length=4, period=32):
    psi = thermal_defect(length, mass)
    cube = periodic_moment(2 * length, length, mass, (2, 2, 2, 2))
    assert cube > 0
    bound = cube ** (1 / 16) * exp(15 * psi / 16)
    pressure_loss = log_partition((2 * length,) * 4, mass) / 16
    pressure_loss -= log_partition((period,) * 4, mass) / (period / length) ** 4
    assert -1e-9 <= pressure_loss <= 15 * psi / 16 + 1e-9
    rows = []
    for n in (1, 2, 4):
        z = periodic_moment(period, length, mass, (1, 2, 1, 2 * n))
        assert z > 0
        rows.append(z ** (1 / (4 * n)))
        assert rows[-1] <= cube ** (1 / 16) * exp(pressure_loss) * (1 + 1e-9)
    print(f"{mass:4.2f}  {psi:10.6g}  {pressure_loss:10.6g}  " +
          "  ".join(f"{r:10.6g}" for r in rows) + f"  {bound:10.6g}")


if __name__ == "__main__":
    constants()
    check_cuts()
    print("4D periodic lattice Gaussian, L=4, outer R=32")
    print("mass         Psi    log loss         n=1         n=2         n=4           D")
    for m in (0.35, 0.9, 1.75):
        periodic_check(m)
