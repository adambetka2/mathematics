import argparse
import itertools
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from block_step import BlockStep, unit
from ymcore.slice_curvature import expo, mul


def energy(s, u):
    total = 0.0
    for m in range(4):
        for n in range(m + 1, 4):
            total = total + mx.sum(1 - mx.sum(mul(u[:, m], s.up(u[:, n], m)) * mul(u[:, n], s.up(u[:, m], n)), -1), axis=(1, 2, 3, 4))
        total = total + s.pin * mx.sum(s.corner[None] * (1 - mul(u[:, m], s.up(u[:, m], m))[..., :1]), axis=(1, 2, 3, 4, 5))
    return total


def descend(s, u, rounds, rate):
    move = mx.compile(lambda w: unit(mul(w, expo(-rate * s.force(w)))))
    for _ in range(rounds):
        u = move(u)
        mx.eval(u)
    return u


class Signs:
    def __init__(self, side, pin, gauge):
        sites = list(itertools.product(range(side), repeat=4))
        at = {x: i for i, x in enumerate(sites)}
        step = lambda x, m, k=1: x[:m] + ((x[m] + k) % side,) + x[m + 1:]
        link = lambda x, m: 4 * at[x] + m
        self.count = 4 * len(sites)
        rows, self.scale, self.members = [], [], []
        for x in sites:
            for m in range(4):
                for n in range(m + 1, 4):
                    rows.append([(link(x, m), 1), (link(step(x, m), n), 1), (link(step(x, n), m), -1), (link(x, n), -1)])
                    self.scale.append(1.0)
                if all(c % 2 == 0 for c in x):
                    rows.append([(link(x, m), 1), (link(step(x, m), m), 1)])
                    self.scale.append(pin)
        self.members = [[i for i, _ in r] for r in rows]
        self.scale = np.array(self.scale)
        self.table = np.zeros((len(rows), self.count))
        for k, r in enumerate(rows):
            for i, c in r:
                self.table[k, i] += c
        turn = np.zeros((len(sites), self.count))
        for x in sites:
            if any(c % 2 for c in x):
                for m in range(4):
                    turn[at[x], link(x, m)] += 1
                    turn[at[x], link(step(x, m, -1), m)] -= 1
        self.extra = gauge * turn.T @ turn

    def study(self, flips, share):
        signs = np.ones(self.count)
        signs[list(flips)] = -1
        face = np.array([np.prod(signs[r]) for r in self.members])
        bare = self.table.T @ ((self.scale * face)[:, None] * self.table)
        free = np.linalg.eigvalsh(bare)
        low = np.linalg.eigvalsh(bare + self.extra)[0]
        fall = -3 * free[free < -1e-9].sum()
        cost = float((self.scale * (1 - face)).sum())
        return low + share * fall, low, fall, 3 * int((free < -1e-9).sum()), cost


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--gauge", type=float, default=1.4)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--starts", type=int, default=64)
    ap.add_argument("--rounds", type=int, default=6000)
    ap.add_argument("--tries", type=int, default=400)
    ap.add_argument("--searches", type=int, default=3)
    a = ap.parse_args()
    s = BlockStep(4, a.pin, a.gauge)
    rng = np.random.default_rng(0)
    print(f"where a frozen block comes to rest, side 4, flat coarse field, pin {a.pin}", flush=True)
    for size in (0.8, 1.5):
        t = time.time()
        u = expo(mx.array((size * rng.normal(size=(a.starts,) + s.shape)).astype(np.float32)))
        before = np.array(energy(s, u))
        after = np.array(energy(s, descend(s, u, a.rounds, 0.02)))
        rough = after[after > 1e-2]
        print(f"  rolling downhill from noise {size}: energy {before.mean():.0f} at the start; {(after <= 1e-2).sum()} of {a.starts} reach the flat field; others end at {np.unique(np.round(rough, 2))}   {time.time() - t:.0f}s", flush=True)
    g = Signs(4, a.pin, a.gauge)
    report = lambda name, r: print(f"  {name}: balance {r[0]:+.3f}  (lowest stiffness {r[1]:+.3f}, {r[3]} unstable directions with total {r[2]:.2f}, energy {r[4]:.0f})", flush=True)
    print(f"sign patterns: lowest stiffness plus {a.share} times the unstable part", flush=True)
    report("flat", g.study((), a.share))
    single = [g.study((i,), a.share) for i in range(g.count)]
    report("one flipped link, worst", min(single))
    for search in range(a.searches):
        t = time.time()
        flips = set(rng.choice(g.count, size=2 + 4 * search, replace=False).tolist())
        best = g.study(flips, a.share)
        lowest = best
        for k in range(a.tries):
            new = set(flips)
            for i in rng.choice(g.count, size=rng.integers(1, 4), replace=False):
                new ^= {int(i)}
            if not new:
                continue
            r = g.study(new, a.share)
            if r[4] < 1e-9:
                continue
            if r[0] < best[0] or rng.random() < np.exp(-(r[0] - best[0]) / (3.0 * (1 - k / a.tries) + 0.01)):
                flips, best = new, r
            if r[0] < lowest[0]:
                lowest = r
        report(f"search {search}, lowest found", lowest)


if __name__ == "__main__":
    main()
