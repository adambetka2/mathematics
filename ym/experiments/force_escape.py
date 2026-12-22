import argparse
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.colour_response import thermal_links
from ymcore.force_escape import ForceEscape
from ymcore.slice_curvature import expo, lowest, slices


def least(s, u, probes, start=None, seed=9):
    z = s.signs(mx.random.key(seed), probes)
    g = s.gain(u, z)[..., None]
    mx.eval(g)
    form = lambda v: 2 * (1 - s.share) * mx.sum(v * v) + s.beta * mx.sum(s.bend(u, v)) + s.share * mx.sum(g * v * v)
    v, low, _ = lowest(mx.compile(lambda v: 0.5 * mx.grad(form)(v)), (1,) + s.shape, rounds=300, start=start)
    return v, low, g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0])
    ap.add_argument("--side", type=int, default=4)
    ap.add_argument("--rounds", type=int, default=500)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--start", type=float, default=1.4)
    ap.add_argument("--spread", type=float, default=3.0)
    ap.add_argument("--turn", type=float, default=1.0)
    ap.add_argument("--steep", type=float, default=0.4)
    ap.add_argument("--thermal", type=int, default=16)
    ap.add_argument("--flip", type=float, default=1.5)
    ap.add_argument("--sharp", type=float, default=0.4)
    ap.add_argument("--size", type=float, default=0.9)
    a = ap.parse_args()
    flat = mx.zeros((3, a.side, a.side, a.side, 4)) + mx.array([2.0, 0.0, 0.0, 0.0])
    options = dict(share=a.share, start=a.start, spread=a.spread, turn=a.turn, steep=a.steep,
                   flip=a.flip, sharp=a.sharp, size=a.size)
    print("whole inequality, no corrector:", options, flush=True)
    for beta in a.betas:
        if a.thermal:
            for lattice, links in thermal_links(a.thermal, beta, 1):
                for outer, u in slices(lattice, links, [1, 3]):
                    s = ForceEscape(outer, beta, **options)
                    _, low, _ = least(s, u, 64)
                    print(f"  beta {beta:5.2f} thermal field {a.thermal}^3: lowest value {low:+8.2f}", flush=True)
        s = ForceEscape(flat, beta, **options)
        for kind in ("small", "medium", "hot", "lined up", "flipped link", "flipped pair", "flipped plaquette"):
            t = time.time()
            k0, k1, key = mx.random.split(mx.random.key(len(kind)), 3)
            y = np.array({"small": 0.1, "medium": 0.4, "hot": 1.5}.get(kind, 0.03) * mx.random.normal((1,) + s.shape, key=k0))
            if kind == "lined up":
                y += 0.4 * np.random.default_rng(2).normal(size=(1, 3, 1, 1, 1, 3))
            elif kind == "flipped link":
                y[0, 0, 1, 1, 1] = [3.0, 0, 0]
            elif kind == "flipped pair":
                y[0, 0, 1, 1, 1], y[0, 0, 1, 2, 1] = [3.0, 0, 0], [0, 3.0, 0]
            elif kind == "flipped plaquette":
                y[0, 0, 1, 1, 1], y[0, 1, 2, 1, 1] = [0.8, 0, 0], [0.8, 0, 0]
                y[0, 0, 1, 2, 1], y[0, 1, 1, 1, 1] = [-0.8, 0, 0], [-0.8, 0, 0]
            y = mx.array(y.astype(np.float32))
            v, first, _ = least(s, expo(y), 32)

            def value(y, v, z):
                v = v / mx.sqrt(mx.sum(v * v))
                return s.total(expo(y), v, z)
            step = mx.compile(mx.value_and_grad(value, argnums=(0, 1)))
            m, q = [mx.zeros_like(y), mx.zeros_like(v)], [mx.zeros_like(y), mx.zeros_like(v)]
            for k, kk in enumerate(mx.random.split(key, a.rounds)):
                rate = 0.02 * (1 - 0.95 * k / a.rounds)
                _, g = step(y, v, s.signs(kk, 16))
                sizes = [mx.sqrt(mx.sum(h * h)) for h in g]
                if not all(np.isfinite(float(x)) for x in sizes):
                    break
                g = [h / mx.maximum(x / 100.0, 1.0) for h, x in zip(g, sizes)]
                m = [0.9 * p + 0.1 * h for p, h in zip(m, g)]
                q = [0.99 * p + 0.01 * h * h for p, h in zip(q, g)]
                y, v = (p - rate * f * mm / (mx.sqrt(qq) + 1e-8) for p, f, mm, qq in zip((y, v), (1.0, 0.1), m, q))
                v = v / mx.sqrt(mx.sum(v * v))
                mx.eval(y, v, m, q)
            u = expo(y)
            v, low, g = least(s, u, 512, start=v)
            along, _, _ = s.local(u)
            worst = max(float(mx.max(d)) for d in s.defects(u).values())
            print(f"  beta {beta:5.2f} attack from {kind:18s}: first {first:+9.2f}  worst found {low:+8.2f}  "
                  f"(stiffness part {float(mx.sum(s.bend(u, v))) * beta:+7.1f}, gain {float(mx.sum(g * v * v)):+7.1f})  "
                  f"largest defect {worst:.2f}  weakest link {float(mx.min(along)):+.2f}  force level {float(mx.max(s.heat(u))):.2f}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
