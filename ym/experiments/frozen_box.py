import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from block_step import BlockStep, unit
from coarse_fields import HeldStep, roughness
from soft_box import cutting, momenta
from ymcore.colour_response import thermal_links
from ymcore.slice_curvature import FLIP, arrange, dot, expo, lowest, mul, pure


def layout(side, width, collar):
    centre = 2 * (side // 4) + 1.0
    grid = np.indices((side,) * 4).astype(np.float64)
    carried, moving = [], []
    for m in range(4):
        others = [d for d in range(4) if d != m]
        pinned = np.all([grid[d] % 2 == 0 for d in others], axis=0)
        across = np.max([np.abs(grid[d] - centre) for d in others], axis=0)
        middle = grid[m] + 0.5
        shared = np.where(pinned, 2 * (grid[m] // 2) + 1, middle)
        carried.append(np.maximum(across, np.abs(shared - centre)) < width / 2 - 1e-9)
        moving.append(np.maximum(across, np.abs(middle - centre)) < width / 2 + collar - 1e-9)
    ready = lambda f: mx.array(np.stack(f).astype(np.float32))[..., None]
    return ready(carried), ready(moving)


def surroundings(kind, side, rng):
    grid = np.indices((side,) * 4)
    u = np.zeros((4,) + (side,) * 4 + (4,), np.float32)
    u[..., 0] = 1
    if kind == "random":
        u = rng.normal(size=u.shape).astype(np.float32)
        u /= np.linalg.norm(u, axis=-1, keepdims=True)
    elif kind in ("half-flux", "quarter-flux"):
        angle = math.pi / (2 if kind == "half-flux" else 4)
        for m, n in ((0, 1), (2, 3)):
            u[n, ..., 0] = np.cos(angle * grid[m])
            u[n, ..., 3] = np.sin(angle * grid[m])
    elif kind == "signs":
        u[..., 0] = rng.choice([-1.0, 1.0], size=u.shape[:-1])
    elif kind == "sheets":
        for m in range(4):
            u[m, ..., 0] = np.where(grid[(m + 1) % 4] % 4 == 1, -1.0, 1.0)
    return mx.array(u[None])


def rate(s, carried, moving, u, v, beta, share, span, step, key, block=10):
    copies = u.shape[0]
    wide = lambda x: x.reshape((-1,) + (1,) * 6)
    dt = step / beta

    def move(u, v, z):
        v = v - dt * carried * (0.5 * beta * s.turn(u, v) + 2 * (1 - share) * v)
        d = moving * (-share * dt * beta * s.force(u) + math.sqrt(2 * share * dt) * z)
        half = expo(-0.5 * d)
        v = mul(mul(half, pure(v)), half * FLIP)[..., 1:] * carried
        return unit(mul(u, expo(d))), v
    move = mx.compile(move)
    logs = []
    for _ in range(int(span / step) // block):
        for _ in range(block):
            key, kk = mx.random.split(key)
            u, v = move(u, v, mx.random.normal(v.shape, key=kk))
            mx.eval(u, v)
        size = mx.sqrt(dot(v, v))
        w = np.array(size).astype(np.float64)
        logs.append(math.log(w.mean()))
        key, kk = mx.random.split(key)
        pick = np.searchsorted(np.cumsum(w) / w.sum(), (np.arange(copies) + float(mx.random.uniform(key=kk))) / copies)
        pick = mx.array(pick.clip(0, copies - 1).astype(np.int32))
        u, v = u[pick], v[pick] / wide(size[pick])
    return -np.array(logs) / (block * dt)


def real_run(a, side, carried, moving, beta, every):
    plain = BlockStep(side, a.pin, a.gauge)
    for number, (lattice, links) in enumerate(thermal_links(side, beta, a.fields)):
        t = time.time()
        rng = np.random.default_rng(number)
        real = mx.array(arrange(lattice, links).astype(np.float32))[None]
        noise = expo(mx.array((rng.normal(size=(1,) + plain.shape) / math.sqrt(a.pin * beta)).astype(np.float32)))
        pairs = mx.stack([mul(real[:, m], plain.up(real[:, m], m)) for m in range(4)], axis=1)
        s = HeldStep(side, a.pin, a.gauge, unit(mul(pairs, noise)))
        rough = roughness(s, s.coarse)
        u = unit(mx.repeat(real, a.copies, axis=0) * moving + surroundings("random", side, rng) * (1 - moving))
        v = carried * mx.array(rng.normal(size=(a.copies,) + s.shape).astype(np.float32))
        v = v / mx.sqrt(dot(v, v)).reshape((-1,) + (1,) * 6)
        r = rate(s, carried, moving, u, v, beta, a.share, a.span, a.step, mx.random.key(number))
        k = len(r) // 8
        parts = [r[i * k:(i + 1) * k].mean() for i in range(8)]
        print(f"  beta {beta:5.2f} coarse field from a thermal field, defect mean {rough.mean():.3f} largest {rough.max():.2f}, outside random: rate by eighth {np.round(parts, 2)}   left after the price for every field {parts[-1] - every * beta:+.2f}   {time.time() - t:.0f}s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fields", type=int, default=0)
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0])
    ap.add_argument("--width", type=int, default=12)
    ap.add_argument("--collar", type=int, default=2)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--gauge", type=float, default=1.4)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--copies", type=int, default=3)
    ap.add_argument("--span", type=float, default=5.0)
    ap.add_argument("--step", type=float, default=0.02)
    ap.add_argument("--outside", nargs="+", default=["smooth", "random"])
    ap.add_argument("--starts", nargs="+", default=["calm"])
    a = ap.parse_args()
    side = a.width + 2 * a.collar + 2
    side += side % 2
    s = BlockStep(side, a.pin, a.gauge)
    carried, moving = layout(side, a.width, a.collar)
    flat = expo(mx.zeros((1,) + s.shape))
    mode, low, left = lowest(mx.compile(lambda x: 0.5 * s.turn(flat, x * carried) * carried + 60.0 * x * (1 - carried)), (1,) + s.shape, rounds=600, tol=3e-3)
    _, usual, every = cutting(a.pin, a.gauge, a.width, momenta())
    print(f"4D box of width {a.width}: {int(carried.sum())} links in the box, {int(moving.sum())} free, everything else frozen, {a.collar} protective layers", flush=True)
    print(f"  in units of beta: flat stiffness {low:.4f} (error {left:.0e}), price of cutting {usual:.3f} on a flat field, {every:.3f} valid for every field", flush=True)
    for beta in a.betas:
        if a.fields:
            real_run(a, side, carried, moving, beta, every)
            continue
        for kind in a.outside:
            for begin in a.starts:
                t = time.time()
                rng = np.random.default_rng(1)
                out = surroundings(kind, side, rng)
                size = 1.5 if begin == "hot" else 0.1
                inner = expo(mx.array((size * rng.normal(size=(a.copies,) + s.shape)).astype(np.float32)))
                if begin == "same":
                    inner = mul(mx.repeat(out, a.copies, axis=0), inner)
                u = unit(inner * moving + out * (1 - moving))
                v = mx.repeat(mode * carried, a.copies, axis=0) + 0.002 * carried * mx.array(rng.normal(size=(a.copies,) + s.shape).astype(np.float32))
                v = v / mx.sqrt(dot(v, v)).reshape((-1,) + (1,) * 6)
                r = rate(s, carried, moving, u, v, beta, a.share, a.span, a.step, mx.random.key(2))
                k = len(r) // 4
                parts = [r[i * k:(i + 1) * k].mean() for i in range(4)]
                print(f"  beta {beta:5.2f} outside {kind:7s} start {begin:4s}: rate by quarter {np.round(parts, 2)}   left after the price: flat {parts[-1] - usual * beta:+.2f}, every field {parts[-1] - every * beta:+.2f}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
