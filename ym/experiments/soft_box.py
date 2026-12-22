import argparse
import itertools
import math

import numpy as np

CELL = list(itertools.product(range(2), repeat=4))
AT = {x: i for i, x in enumerate(CELL)}


def step(x, m, s=1):
    return x[:m] + (x[m] + s,) + x[m + 1:]


def terms(pin, gauge):
    out = []
    for x in CELL:
        for m in range(4):
            for n in range(m + 1, 4):
                out.append(([((x, m), 1), ((step(x, m), n), 1), ((step(x, n), m), -1), ((x, n), -1)], 1.0))
            if sum(x) == 0:
                out.append(([((x, m), 1), ((step(x, m), m), 1)], pin))
        if sum(x):
            out.append(([((x, m), 1) for m in range(4)] + [((step(x, m, -1), m), -1) for m in range(4)], gauge))
    return out


def place(link):
    x, m = link
    p = [float(c) for c in x]
    pinned = all(x[d] % 2 == 0 for d in range(4) if d != m)
    p[m] = 2 * (x[m] // 2) + 1.0 if pinned else x[m] + 0.5
    return p


def cutting(pin, gauge, width, points):
    half = width // 2
    centres = 2 * np.arange(-3 * half - 4, 3 * half + 5) + 1.0
    memo = {}

    def window(p):
        if p not in memo:
            d = p - centres
            memo[p] = np.where(np.abs(d) < width / 2, np.cos(np.pi * d / width), 0.0) * math.sqrt(2.0 / half)
        return memo[p]
    pairs = []
    every = np.zeros((64, 64))
    for items, c in terms(pin, gauge):
        for (a, s), (b, t) in itertools.product(items, items):
            i = AT[tuple(p % 2 for p in a[0])] * 4 + a[1]
            j = AT[tuple(p % 2 for p in b[0])] * 4 + b[1]
            shift = [b[0][d] // 2 - a[0][d] // 2 for d in range(4)]
            lost = 1 - math.prod(float(window(p) @ window(q)) for p, q in zip(place(a), place(b)))
            pairs.append((i, j, shift, c * s * t, lost))
            every[i, j] += abs(c * lost)
    stiffness = flat = np.inf
    for k in points:
        h = np.zeros((64, 64), complex)
        e = np.zeros((64, 64), complex)
        for i, j, shift, c, lost in pairs:
            z = c * np.exp(1j * np.dot(k, shift))
            h[i, j] += z
            e[i, j] += z * lost
        stiffness = min(stiffness, np.linalg.eigvalsh(h)[0])
        flat = min(flat, np.linalg.eigvalsh(e)[0])
    return stiffness, -flat, np.linalg.eigvalsh(every)[-1]


def momenta(count=24):
    rng = np.random.default_rng(0)
    corners = [np.array(p) * math.pi for p in itertools.product((0, 1), repeat=4)]
    return corners + [rng.uniform(-math.pi, math.pi, 4) for _ in range(count)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pins", type=float, nargs="+", default=[12.0, 40.0])
    ap.add_argument("--gauges", type=float, nargs="+", default=[1.4, 2.0])
    ap.add_argument("--widths", type=int, nargs="+", default=[6, 8, 10, 12, 16, 20])
    a = ap.parse_args()
    print("soft-edged 4D boxes, both links of a pinned pair weighted equally; all numbers in units of beta")
    print("price of cutting: on a flat field / bound valid for every field")
    for pin in a.pins:
        for gauge in a.gauges:
            rows = [(w,) + cutting(pin, gauge, w, momenta()) for w in a.widths]
            print(f"  pin {pin:4.0f} gauge term {gauge:.1f}: stiffness {rows[0][1]:.4f}   " + "   ".join(f"width {w}: {f:.3f} / {e:.3f}" for w, _, f, e in rows), flush=True)


if __name__ == "__main__":
    main()
