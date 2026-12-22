import pathlib
import sys
import time
import unittest
from fractions import Fraction
from math import factorial

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "python"))

from ymcore.surface_gas import SurfaceGas

ORDER = 17
PLAQUETTE = {
    1: Fraction(1, 4),
    3: Fraction(-1, 96),
    5: Fraction(7, 1536),
    7: Fraction(-31, 23040),
    9: Fraction(4451, 8847360),
    11: Fraction(-264883, 1486356480),
    13: Fraction(403651, 5945425920),
    15: Fraction(-1826017873, 68491306598400),
}


def times(p, q):
    r = [Fraction(0)] * ORDER
    for i, a in enumerate(p):
        if a:
            for j in range(ORDER - i):
                r[i + j] += a * q[j]
    return r


def over(p, q):
    r = []
    for i in range(ORDER):
        r.append((p[i] - sum(r[j] * q[i - j] for j in range(i))) / q[0])
    return r


def power(p, n):
    r = [Fraction(1)] + [Fraction(0)] * (ORDER - 1)
    for _ in range(n):
        r = times(r, p)
    return r


def bessel_ratio(order):
    def shifted(k):
        r = [Fraction(0)] * ORDER
        for m in range(ORDER):
            if 2 * m + k - 1 < ORDER:
                r[2 * m + k - 1] = Fraction(1, 2 ** (2 * m + k) * factorial(m) * factorial(m + k))
        return r

    return over(shifted(order), shifted(1))


def inverse(p):
    q = [Fraction(0)] * ORDER
    q[1] = 1 / p[1]
    for k in range(2, ORDER):
        q[k] = -compose(p, q)[k] / p[1]
    return q


def compose(p, q):
    r, step = [Fraction(0)] * ORDER, power(q, 0)
    for a in p:
        r = [x + a * y for x, y in zip(r, step)]
        step = times(step, q)
    return r


def published():
    u = bessel_ratio(2)
    beta = inverse(u)
    value = compose([PLAQUETTE.get(k, Fraction(0)) for k in range(ORDER)], beta)
    slope = compose([(k + 1) * u[k + 1] if k + 1 < ORDER else Fraction(0) for k in range(ORDER)], beta)
    value[1] -= 1
    return [Fraction(0)] + over(value, slope)[:-1], compose(bessel_ratio(3), beta)


class SurfaceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gas = SurfaceGas(16)

    def test_metal_matches_processor(self):
        self.assertTrue(np.array_equal(self.gas.overlap, self.gas.count(False)))

    def test_exclusion_is_symmetric(self):
        flow = self.gas.orbit[:, None] * self.gas.overlap
        self.assertTrue(np.array_equal(flow, flow.T))

    def test_small_counts(self):
        count = self.gas.per_site()
        self.assertEqual([count[a] for a in (6, 10, 12, 14)], [4, 36, 40, 468])
        self.assertEqual(self.gas.exclusion[0, 0], 18)
        self.assertEqual(self.gas.capped, 0)
        self.assertEqual(int((self.gas.orbit * self.gas.folds)[self.gas.area == 12].sum()), 240)

    def test_published_series(self):
        gas = self.gas
        known, spin = published()
        triple = [3 * a for a in spin]
        rest = [Fraction(int(k == 0)) - a for k, a in enumerate(triple)]
        weight = []
        for c in range(gas.classes):
            z = [Fraction(0)] * ORDER
            for k in range(int(gas.chords[c]) + 1):
                b = Fraction(float(gas.su2[c, k])).limit_denominator(6561)
                if b:
                    z = [x + b * y for x, y in zip(z, times(power(triple, k), power(rest, int(gas.chords[c]) - k)))]
            sheet = [Fraction(int(k == 0)) + 3 * int(gas.folds[c]) * a for k, a in enumerate(power(spin, 2))]
            weight.append(([Fraction(0)] * int(gas.area[c]) + times(z, sheet))[:ORDER])
        free = [Fraction(0)] * ORDER
        for c in range(gas.classes):
            free = [x + int(gas.orbit[c]) * y for x, y in zip(free, weight[c])]
            for d in range(gas.classes):
                if gas.area[c] + gas.area[d] < ORDER:
                    pair = times(weight[c], weight[d])
                    free = [x - Fraction(int(gas.orbit[c] * gas.overlap[c, d]), 2) * y for x, y in zip(free, pair)]
        free = [x + 36 * y for x, y in zip(free, power(spin, 6))]
        membrane = [Fraction(0)] * 6 + power(spin, 5)[: ORDER - 6]
        free = [x + 864 * y for x, y in zip(free, membrane)]
        mine = [k * a / 6 for k, a in enumerate(free)]
        for k in range(6, ORDER, 2):
            with self.subTest(order=k):
                self.assertEqual(mine[k], known[k])

    def test_recursion_is_exact(self):
        rng = np.random.default_rng(0)
        n = 11
        meet = np.triu(rng.random((n, n)) < 0.35, 1)
        meet |= meet.T
        z = rng.uniform(-0.05, 0.6, n)

        def total(s):
            if not s:
                return 1.0
            v, left = s[0], s[1:]
            return total(left) + z[v] * total([w for w in left if not meet[v, w]])

        def ratio(v, s):
            s = [w for w in s if w != v]
            r = z[v]
            for w in [w for w in s if meet[v, w]]:
                r /= 1 + ratio(w, s)
                s.remove(w)
            return r

        everyone = list(range(1, n))
        direct = z[0] * total([w for w in everyone if not meet[0, w]]) / total(everyone)
        self.assertAlmostEqual(ratio(0, list(range(n))), direct, places=12)


if __name__ == "__main__":
    for area in (18, 20):
        start = time.time()
        gas = SurfaceGas(area)
        mid = time.time()
        gas.count(True)
        gpu = time.time() - mid
        mid = time.time()
        gas.count(False)
        cpu = time.time() - mid
        print(f"area {area}: {gas.classes} classes, {gas.surfaces} surfaces per site, total {mid - start - gpu:.2f}s, metal {gpu:.2f}s, processor {cpu:.2f}s")
    unittest.main(verbosity=2)
