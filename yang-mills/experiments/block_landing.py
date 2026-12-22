import argparse
import math
import pathlib
import sys
import time

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))
import ymcore
from ymcore.loop_langevin import SPREAD, LoopLangevin, expo, inv, mul, solve, unit

LAT = {}


def lattice(side):
    if side not in LAT:
        LAT[side] = ymcore.Lattice4D(side)
    return LAT[side]


def thermal(beta, side, count, seed, abelian=False, first=300, gap=60):
    lat, out = lattice(side), []
    if abelian:
        x = lat.u1_cold() if beta > 1.01 else lat.u1_hot(seed)
        for i in range(count):
            lat.u1_metropolis(x, beta, n_sweeps=(first if i == 0 else gap) * 2, seed=seed + 7 * i)
            z = np.zeros_like(x)
            out.append(np.stack([np.cos(x), z, z, np.sin(x)], -1))
    else:
        U = lat.su2_hot(seed)
        for i in range(count):
            lat.su2_heatbath(U, beta, n_hb=first if i == 0 else gap, n_or=2, seed=seed + 7 * i, use_metal=side >= 8)
            out.append(U.copy())
    return np.array(out).reshape(count, side ** 4, 4, 4)


def soften(V, k, rng, abelian=False):
    if abelian:
        t = rng.vonmises(0, k, V.shape[:-1])
        z = np.zeros_like(t)
        return mul(V, np.stack([np.cos(t), z, z, np.sin(t)], -1)).astype(np.float32)
    n = int(np.prod(V.shape[:-1]))
    x, todo = np.empty(n), np.arange(n)
    while len(todo):
        r = rng.random((4, len(todo)))
        d = -(np.log(r[0]) + np.log(r[2]) * np.cos(2 * math.pi * r[1]) ** 2) / (2 * k)
        ok = (d <= 1) & (r[3] ** 2 <= 1 - d)
        x[todo[ok]] = 1 - 2 * d[ok]
        todo = todo[~ok]
    v = unit(rng.normal(size=(n, 3))) * np.sqrt(np.maximum(0, 1 - x * x))[:, None]
    return unit(mul(V, np.concatenate([x[:, None], v], 1).reshape(V.shape))).astype(np.float32)


def landing(beta, smears, alpha, pin, side=16, count=48, seed=1, abelian=False):
    rng = np.random.default_rng(seed)
    fine = LoopLangevin(side, abelian=abelian)
    half = LoopLangevin(side // 2, groups=count, abelian=abelian)
    for i, U in enumerate(thermal(beta, side, count, seed, abelian)):
        fine.links[:] = U
        half.links[i, 0] = soften(fine.blocked(smears, alpha)[0, 0].astype(float), pin, rng, abelian)
    gram, right, value = half.couplings()
    c, err = solve(gram[:, 0], right[:, 0])
    return c, err, value[0].mean() / (6 * half.sites)


def shell(side, size=2):
    a = np.arange(side)
    d = np.where(a < size, 0, np.minimum(a - size + 1, side - a))
    return np.max(np.meshgrid(d, d, d, d, indexing="ij"), axis=0).ravel()


def rough(apart, side, limit=0.1, size=3):
    bad = (apart > limit).reshape((-1,) + (side,) * 4)
    near = bad
    for axis in range(1, 5):
        near = np.any([np.roll(near, -k, axis) for k in range(size)], 0)
    return bad.mean(), near.mean()


def settle(coef, side, groups, seed, start=None, pin=0.0, smears=0, alpha=0.0, blocks=None, abelian=False, time_span=16.0, dt=None):
    rng = np.random.default_rng(seed)
    eng = LoopLangevin(side, groups, 4, abelian)
    dt = dt or min(0.01, 0.35 / (2 * pin + 16 * abs(np.atleast_1d(coef)[0])))
    base = eng.random(rng, (groups, side ** 4, 4)) if start is None else start
    eng.links[:] = base[:, None]
    if blocks is not None:
        eng.blocks[:] = blocks[:, None]
    go = lambda n, s: eng.run(n, coef, dt, s, pin, smears, alpha)
    go(int((12 if start is None else 4) / dt), seed + 1)
    ref = eng.links[:, 0].copy()
    links = side ** 4 * 4
    size = 3e-4 * math.sqrt(links)
    axes = np.array([0, 0, 1.0]) if abelian else np.ones(3)
    v = rng.normal(size=ref.shape[:-1] + (3,)) * axes
    norm = lambda d: np.sqrt(np.sum(d.reshape(groups, -1) ** 2, 1)).reshape(groups, 1, 1, 1)
    eng.links[:, 1] = mul(ref, expo(v * size / norm(v)))
    eng.links[:, 2] = eng.random(rng, ref.shape[:-1])
    eng.links[:, 3] = ref
    q = shell(side)
    cell = q == 0
    every, logs, t = 20, 0.0, 0.0
    total = int(time_span / dt / every)
    prof, hot, sites, used = 0.0, 0.0, 0.0, 0
    for i in range(total):
        eng.links[:, 3][:, cell] = eng.random(rng, (groups, int(cell.sum()), 4))
        go(every, seed + 2 + i)
        L = eng.links
        a = L[:, 0].astype(float)
        d = mul(inv(a), L[:, 1].astype(float))[..., 1:]
        r = norm(d)
        if i * every * dt > 0.25 * time_span:
            logs, t = logs + np.log(r / size), t + every * dt
        L[:, 1] = mul(a, expo(d * size / r))
        if i > 0.7 * total:
            gap = np.sum((L[:, 3] - L[:, 0]) ** 2, -1).mean(-1)
            prof = prof + np.stack([gap[:, q == k].mean(1) for k in range(q.max() + 1)], 1)
            apart = np.sum((L[:, 2] - L[:, 0]) ** 2, -1).mean(-1)
            hot, sites = hot + apart.mean(-1), sites + apart
            used += 1
    rate = (-logs / t).ravel()
    return rate, np.sqrt(hot / used), np.sqrt(prof / used), rough(np.sqrt(sites / used), side)


def show(x, digits=2):
    x = np.asarray(x)
    return f"{x.mean():+.{digits}f}+-{x.std(ddof=1) / math.sqrt(len(x)):.{digits}f}"


def report(beta, smears, alpha, ratio, side, groups, small, count, abelian=False):
    k = ratio * beta
    fine = thermal(beta, side, groups, 21, abelian)
    eng = LoopLangevin(side, groups=groups, abelian=abelian)
    eng.links[:] = fine[:, None]
    V = soften(eng.blocked(smears, alpha)[:, 0].astype(float), k, np.random.default_rng(5), abelian)
    a = settle([beta], side, groups, 31, fine.astype(np.float32), k, smears, alpha, V, abelian)
    prof = np.sqrt((a[2] ** 2).mean(0))
    c, err, _ = landing(beta, smears, alpha, k, count=count, seed=11, abelian=abelian)
    b = settle(c, small, groups, 41, abelian=abelian)
    extra = 100 * np.sum(SPREAD[1:] * np.abs(c[1:])) / c[0]
    reach = " ".join(f"{100 * x:.2f}%" for x in prof[1:6])
    return (f"{'U(1) ' if abelian else 'SU(2)'} start {beta:.2f} APE{smears}({alpha:.2f}) pin {ratio:.0f} side {side} | fine links {show(a[0])} left {a[1].mean():.3f} "
            f"error by distance {reach}, rough sites {100 * a[3][0]:.3f}%, blocks of 3^4 with one {100 * a[3][1]:.2f}% | lands {c[0]:.3f}+-{err[0]:.3f} rectangle {c[1] / c[0]:+.3f} extra {extra:.0f}% | alone on side {small} {show(b[0])} left {b[1].mean():.3f}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=float, nargs="+", default=[2.35, 2.45, 2.60])
    ap.add_argument("--smears", type=int, default=1)
    ap.add_argument("--alpha", type=float, default=0.25)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--side", type=int, default=8)
    ap.add_argument("--small", type=int, default=6)
    ap.add_argument("--groups", type=int, default=4)
    ap.add_argument("--count", type=int, default=24)
    ap.add_argument("--abelian", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    for beta in args.beta:
        print(report(beta, args.smears, args.alpha, args.pin, args.side, args.groups, args.small, args.count, args.abelian), f"[{time.time() - t0:.0f}s]", flush=True)
