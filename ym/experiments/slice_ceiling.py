import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.colour_response import thermal_links
from ymcore.slice_curvature import FLIP, SliceCurvature, expo, mul, pure, slices


def rate(s, u, share, copies, span, step, key, block=10):
    k0, key = mx.random.split(key)
    axes = (1, 2, 3, 4, 5)
    v = mx.random.normal((copies,) + s.shape, key=k0)
    v = v / mx.sqrt(mx.sum(v * v, axis=axes, keepdims=True))
    dt = step / s.beta
    noise = math.sqrt(2 * share * dt)

    def move(u, v, z):
        v = v - dt * (0.5 * s.beta * s.turn(u, v) + 2 * (1 - share) * v)
        d = -share * dt * s.beta * s.force(u) + noise * z
        half = expo(-0.5 * d)
        v = mul(mul(half, pure(v)), half * FLIP)[..., 1:]
        u = mul(u, expo(d))
        return u / mx.sqrt(mx.sum(u * u, -1, keepdims=True)), v
    move = mx.compile(move)
    logs = []
    for k in range(int(span / step) // block):
        for _ in range(block):
            key, kk = mx.random.split(key)
            u, v = move(u, v, mx.random.normal(v.shape, key=kk))
        size = mx.sqrt(mx.sum(v * v, axis=axes))
        mx.eval(u, v, size)
        w = np.array(size).astype(np.float64)
        logs.append(math.log(w.mean()))
        key, kk = mx.random.split(key)
        shift = float(mx.random.uniform(key=kk))
        pick = np.searchsorted(np.cumsum(w) / w.sum(), (np.arange(copies) + shift) / copies).clip(0, copies - 1)
        pick = mx.array(pick.astype(np.int32))
        u, v = u[pick], v[pick] / size[pick].reshape((-1,) + (1,) * 5)
    return -np.array(logs) / (block * dt), u


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 5.0, 3.85, 3.0])
    ap.add_argument("--shares", type=float, nargs="+", default=[0.8, 0.95])
    ap.add_argument("--copies", type=int, default=96)
    ap.add_argument("--span", type=float, default=12.0)
    ap.add_argument("--step", type=float, default=0.02)
    ap.add_argument("--side", type=int, default=4)
    ap.add_argument("--runs", type=int, default=3)
    a = ap.parse_args()
    print(f"lowest rate at which a perturbation shrinks, noise slowed to a share; {a.copies} copies bred by size, slice {a.side}^3", flush=True)
    print("  positive = a winning choice exists for that slice; time in units of 1/beta", flush=True)
    for beta in a.betas:
        for lattice, links in thermal_links(a.side, beta, 1):
            outer, u = next(slices(lattice, links, [1]))
        s = SliceCurvature(outer, beta, 0.0)
        for share in a.shares:
            for kind in ("thermal", "flipped"):
                t = time.time()
                late, early = [], []
                for run in range(a.runs):
                    w = np.broadcast_to(np.array(u), (a.copies,) + u.shape[1:]).copy()
                    if kind == "flipped":
                        rng = np.random.default_rng(run)
                        for c in range(a.copies):
                            for _ in range(1 + c % 4):
                                x = (c, rng.integers(3)) + tuple(rng.integers(0, a.side, 3))
                                w[x] = -w[x]
                    r, _ = rate(s, mx.array(w), share, a.copies, a.span, a.step, mx.random.key(10 * run + 1))
                    early.append(r[:3].mean())
                    late.append(r[len(r) // 2:].mean())
                print(f"  beta {beta:5.2f} share {share:.2f} from {kind:8s}: first moments {np.mean(early):+8.2f}   long run {np.mean(late):+7.2f} +- "
                      f"{np.std(late, ddof=1) / math.sqrt(a.runs):.2f}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
