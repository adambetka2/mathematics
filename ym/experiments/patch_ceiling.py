import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.slice_curvature import FLIP, SliceCurvature, expo, mul, pure


def rate(s, u, free, share, span, step, key, block=10):
    copies = u.shape[0]
    k0, key = mx.random.split(key)
    axes = (1, 2, 3, 4, 5)
    v = mx.random.normal((copies,) + s.shape, key=k0) * free
    v = v / mx.sqrt(mx.sum(v * v, axis=axes, keepdims=True))
    dt = step / s.beta
    noise = math.sqrt(2 * share * dt)

    def move(u, v, z):
        v = v - dt * free * (0.5 * s.beta * s.turn(u, v) + 2 * (1 - share) * v)
        d = free * (-share * dt * s.beta * s.force(u) + noise * z)
        half = expo(-0.5 * d)
        v = mul(mul(half, pure(v)), half * FLIP)[..., 1:] * free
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
    return -np.array(logs) / (block * dt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 3.85])
    ap.add_argument("--patches", type=int, nargs="+", default=[1, 2, 3])
    ap.add_argument("--worlds", type=int, default=12)
    ap.add_argument("--copies", type=int, default=64)
    ap.add_argument("--share", type=float, default=0.8)
    a = ap.parse_args()
    side = 6
    print("free patch of k^3 sites inside a 6^3 slice; everything outside frozen at random; lowest shrink rate", flush=True)
    print("  outside: smooth = neighbours agree and links near 1; random = every frozen link and neighbour uniformly random", flush=True)
    for beta in a.betas:
        for k in a.patches:
            free = np.zeros((1, 3, side, side, side, 1), np.float32)
            free[:, :, 1:1 + k, 1:1 + k, 1:1 + k] = 1
            free = mx.array(free)
            for kind in ("smooth", "random"):
                t = time.time()
                found = []
                for world in range(a.worlds if kind == "random" else 2):
                    rng = np.random.default_rng(100 * k + world)

                    def draw(shape):
                        q = rng.normal(size=shape + (4,))
                        return (q / np.linalg.norm(q, axis=-1, keepdims=True)).astype(np.float32)
                    if kind == "random":
                        outer = draw((3, side, side, side)) + draw((3, side, side, side))
                        base = draw((3, side, side, side))
                    else:
                        outer = np.zeros((3, side, side, side, 4), np.float32)
                        outer[..., 0] = 2
                        base = np.zeros((3, side, side, side, 4), np.float32)
                        base[..., 0] = 1
                    s = SliceCurvature(mx.array(outer), beta, 0.0)
                    u = np.broadcast_to(base, (a.copies,) + base.shape).copy()
                    if kind == "random":
                        mask = np.array(free)[0, ..., 0] > 0
                        u[:, mask] = draw((a.copies, int(mask.sum())))
                    r = rate(s, mx.array(u), free, a.share, 10.0, 0.02, mx.random.key(world))
                    found.append(r[len(r) // 2:].mean())
                print(f"  beta {beta:5.2f} patch {k}^3 outside {kind:6s}: lowest {min(found):+8.2f}   middle {np.median(found):+8.2f}   "
                      f"negative in {sum(x < 0 for x in found)} of {len(found)}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
