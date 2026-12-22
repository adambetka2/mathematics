import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.slice_curvature import FLIP, SliceCurvature, expo, mul, pure


def box(side, low, high):
    mask = np.zeros((1, 3, side, side, side, 1), np.float32)
    mask[:, :, low:high, low:high, low:high] = 1
    return mx.array(mask)


def rate(s, u, moving, carried, share, span, step, key, block=10):
    copies = u.shape[0]
    k0, key = mx.random.split(key)
    axes = (1, 2, 3, 4, 5)
    v = mx.random.normal((copies,) + s.shape, key=k0) * carried
    v = v / mx.sqrt(mx.sum(v * v, axis=axes, keepdims=True))
    dt = step / s.beta
    noise = math.sqrt(2 * share * dt)

    def move(u, v, z):
        v = v - dt * carried * (0.5 * s.beta * s.turn(u, v) + 2 * (1 - share) * v)
        d = moving * (-share * dt * s.beta * s.force(u) + noise * z)
        half = expo(-0.5 * d)
        v = mul(mul(half, pure(v)), half * FLIP)[..., 1:] * carried
        u = mul(u, expo(d))
        return u / mx.sqrt(mx.sum(u * u, -1, keepdims=True)), v
    move = mx.compile(move)
    logs = []
    for _ in range(int(span / step) // block):
        for _ in range(block):
            key, kk = mx.random.split(key)
            u, v = move(u, v, mx.random.normal(v.shape, key=kk))
        size = mx.sqrt(mx.sum(v * v, axis=axes))
        mx.eval(u, v, size)
        w = np.array(size).astype(np.float64)
        logs.append(math.log(w.mean()))
        key, kk = mx.random.split(key)
        pick = np.searchsorted(np.cumsum(w) / w.sum(), (np.arange(copies) + float(mx.random.uniform(key=kk))) / copies).clip(0, copies - 1)
        pick = mx.array(pick.astype(np.int32))
        u, v = u[pick], v[pick] / size[pick].reshape((-1,) + (1,) * 5)
    return -np.array(logs) / (block * dt), u


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 3.85])
    ap.add_argument("--inner", type=int, default=2)
    ap.add_argument("--collars", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--worlds", type=int, default=8)
    ap.add_argument("--copies", type=int, default=64)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--span", type=float, default=16.0)
    a = ap.parse_args()
    side = a.inner + 2 * max(a.collars) + 2
    print(f"perturbation on the inner {a.inner}^3 sites, field free on a collar around it, spatial links outside random, neighbour slices agree", flush=True)
    print("  lowest shrink rate over the random surroundings, second half of the run", flush=True)
    outer = np.zeros((3, side, side, side, 4), np.float32)
    outer[..., 0] = 2
    for beta in a.betas:
        s = SliceCurvature(mx.array(outer), beta, 0.0)
        for collar in a.collars:
            t = time.time()
            start = 1 + max(a.collars)
            carried = box(side, start, start + a.inner)
            moving = box(side, start - collar, start + a.inner + collar)
            mask = np.array(moving)[0, ..., 0] > 0
            found = []
            for world in range(a.worlds):
                rng = np.random.default_rng(500 + world)

                def draw(shape):
                    q = rng.normal(size=shape + (4,))
                    return (q / np.linalg.norm(q, axis=-1, keepdims=True)).astype(np.float32)
                u = np.broadcast_to(draw((3, side, side, side)), (a.copies, 3, side, side, side, 4)).copy()
                u[:, mask] = draw((a.copies, int(mask.sum())))
                r, _ = rate(s, mx.array(u), moving, carried, a.share, a.span, 0.02, mx.random.key(world))
                found.append(r[len(r) // 2:].mean())
            print(f"  beta {beta:5.2f} collar {collar}: lowest {min(found):+8.2f}   middle {np.median(found):+8.2f}   "
                  f"negative in {sum(x < 0 for x in found)} of {len(found)}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
