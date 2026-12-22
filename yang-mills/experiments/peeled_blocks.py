import argparse
import math
import pathlib
import sys
import time

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))
from block_landing import thermal
from ymcore.loop_langevin import LoopLangevin, expo, inv, mul

GAUGE, KEPT = -1, 9


def coords(side):
    return np.stack(np.meshgrid(*[np.arange(n) for n in side], indexing="ij"), -1).reshape(-1, 4)


def rate(eng, coef, seed, dt=0.01, span=16.0, settle=0.0, far=None):
    rng = np.random.default_rng(seed)
    free = eng.speed > 0
    if settle:
        eng.run(int(settle / dt), coef, dt, seed + 1)
    G = eng.groups
    ref = eng.links[:, 0].copy()
    axes = np.array([0, 0, 1.0]) if eng.abelian else np.ones(3)
    size = 3e-4 * math.sqrt(free.sum())
    norm = lambda d: np.sqrt(np.sum(d.reshape(G, -1) ** 2, 1)).reshape(G, 1, 1, 1)
    v = rng.normal(size=ref.shape[:-1] + (3,)) * axes * free[..., None]
    eng.links[:, 1] = mul(ref, expo(v * size / norm(v)))
    hot = ref.copy()
    hot[:, free] = eng.random(rng, (G, int(free.sum())))
    eng.links[:, 2] = hot
    every, logs, t, left, used = 20, 0.0, 0.0, 0.0, 0
    total = int(span / dt / every)
    for i in range(total):
        eng.run(every, coef, dt, seed + 2 + i)
        L = eng.links
        a = L[:, 0].astype(float)
        d = mul(inv(a), L[:, 1].astype(float))[..., 1:]
        r = norm(d)
        if i > total // 4:
            logs, t = logs + np.log(r / size), t + every * dt
        L[:, 1] = mul(a, expo(d * size / r))
        if i > 0.8 * total:
            left, used = left + np.mean(np.sum((L[:, 2] - L[:, 0]) ** 2, -1)[:, free], 1), used + 1
    return (-logs / t).ravel(), np.sqrt(left / used)


def cube_theory(beta, side, groups, seed, abelian=False):
    eng = LoopLangevin((side, side, side, 1), groups, 3, abelian)
    rng = np.random.default_rng(seed)
    one = np.array([1, 0, 0, 0], np.float32)
    U = eng.random(rng, (groups, eng.sites, 4))
    U[:, :, 3] = one
    eng.links[:] = U[:, None]
    eng.speed[:, 3] = 0
    return rate(eng, [beta], seed, settle=14.0)


def text(x):
    return f"{x.mean():+.3f}+-{x.std(ddof=1) / math.sqrt(len(x)):.3f}"


def levels(side):
    x = coords((side,) * 4)
    odd = x % 2 == 1
    out = np.full((len(x), 4), GAUGE)
    order = (3, 2, 1, 0)
    first = np.full(len(x), 4)
    for k, a in reversed(list(enumerate(order))):
        first[odd[:, a]] = k
    for k, a in enumerate(order):
        at = first == k
        for m in range(4):
            if m in order[k + 1:]:
                out[at, m] = k
    for k, a in enumerate(order):
        even = ~odd[:, a]
        later = np.full(len(x), KEPT)
        for j in range(3, k, -1):
            later[odd[:, order[j]]] = j
        clean = even.copy()
        for j in range(k):
            clean &= ~odd[:, order[j]]
        out[clean, a] = later[clean]
    return out


def run(beta, side, groups, seed, start, lev, k, r, abelian=False, dt=0.008, length=12.0):
    speed = np.zeros(lev.shape)
    for j in range(k + 1):
        speed[lev == j] = r ** j
    eng = LoopLangevin(side, groups, 3, abelian)
    eng.links[:] = start[:, None]
    eng.speed[:] = speed
    eng.fixed_sites[:] = 2
    slow = r ** k
    g, left = rate(eng, [beta], seed, dt=dt, span=length / slow, settle=2.0)
    return g / slow, left


def speeds(side, steps, r):
    lev = levels(side).copy()
    n = np.arange(len(lev)).reshape((side,) * 4)
    for m in range(4):
        prev = np.roll(n, 1, axis=m).ravel()
        g = lev[:, m] == GAUGE
        lev[g, m] = lev[prev[g], m]
    lev[lev == KEPT] = 4
    return r ** np.minimum(lev, steps).astype(float)


def whole(beta, side, groups, seed, start, steps, r, abelian=False, length=8.0):
    eng = LoopLangevin(side, groups, 3, abelian)
    eng.links[:] = start[:, None]
    eng.speed[:] = speeds(side, steps, r)
    slow = r ** steps
    g, left = rate(eng, [beta], seed, dt=0.01, span=length / slow, settle=2.0)
    return g / slow, left


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("test", choices=["level", "whole", "cube"])
    ap.add_argument("--beta", type=float, nargs="+", default=[1.7, 2.0, 2.3, 2.6])
    ap.add_argument("--steps", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--side", type=int, default=8)
    ap.add_argument("--groups", type=int, default=4)
    ap.add_argument("--ratio", type=float, default=0.125)
    ap.add_argument("--length", type=float, default=8.0)
    ap.add_argument("--abelian", action="store_true")
    args = ap.parse_args()
    lev, t0 = levels(args.side), time.time()
    name = "U(1) " if args.abelian else "SU(2)"
    for beta in args.beta:
        seed = int(1000 * beta) + 5
        if args.test == "cube":
            g, left = cube_theory(beta, args.side, args.groups, seed, args.abelian)
            print(f"{name} beta {beta:.2f} three-dimensional theory, side {args.side}: {text(g)} left {left.mean():.3f} [{time.time() - t0:.0f}s]", flush=True)
            continue
        start = thermal(beta, args.side, args.groups, seed, args.abelian).astype(np.float32)
        for k in args.steps:
            if args.test == "level":
                g, left = run(beta, args.side, args.groups, seed + 4, start, lev, k, args.ratio, args.abelian, length=args.length)
                what = f"level {k + 1}, later links held"
            else:
                g, left = whole(beta, args.side, args.groups, seed + 4 + k, start, k, args.ratio, args.abelian, args.length)
                what = f"nothing held, {k} levels peeled"
            print(f"{name} beta {beta:.2f} side {args.side} {what}: {text(g)} left {left.mean():.3f} [{time.time() - t0:.0f}s]", flush=True)
