import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.slice_curvature import SliceCurvature, expo


def excess(s, u, eps):
    total = mx.sum(mx.square(mx.maximum((1 - u[..., 0]) - eps, 0.0)))
    top = mx.max(1 - u[..., 0])
    for d in s.defects(u).values():
        total = total + mx.sum(mx.square(mx.maximum(d - eps, 0.0)))
        top = mx.maximum(top, mx.max(d))
    return total, top


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limits", type=float, nargs="+", default=[0.1, 0.2, 0.35, 0.5, 0.8])
    ap.add_argument("--strengths", type=float, nargs="+", default=[0.0, 0.1])
    ap.add_argument("--side", type=int, default=4)
    ap.add_argument("--rounds", type=int, default=350)
    ap.add_argument("--starts", type=int, default=3)
    a = ap.parse_args()
    outer = mx.zeros((3, a.side, a.side, a.side, 4)) + mx.array([2.0, 0.0, 0.0, 0.0])
    print(f"worst field with every plaquette defect at most eps, slice {a.side}^3, neighbours in agreement", flush=True)
    print("  curvature = beta * K + rest; needed beta is where the worst found becomes positive", flush=True)
    for c in a.strengths:
        for eps in a.limits:
            rows = []
            t = time.time()
            for start in range(a.starts):
                beta = 8.0
                s = SliceCurvature(outer, beta, c)
                k0, k1, key = mx.random.split(mx.random.key(40 + start), 3)
                y = math.sqrt(2 * eps) * (0.3, 0.6, 0.1)[start] * mx.random.normal((1,) + s.shape, key=k0)
                v = mx.random.normal((1,) + s.shape, key=k1)
                v = v / mx.sqrt(mx.sum(v * v))

                def value(y, v, w, z):
                    u = expo(y)
                    v = v / mx.sqrt(mx.sum(v * v))
                    over, _ = excess(s, u, eps)
                    r = 2 + beta * mx.sum(s.main(u)(v) if c else s.bend(u, v))
                    if c:
                        r = r + mx.mean(s.rest(u, v, w, z))
                    return r + 3000 * over
                step = mx.compile(mx.value_and_grad(value, argnums=(0, 1)))
                m = [mx.zeros_like(y), mx.zeros_like(v)]
                q = [mx.zeros_like(y), mx.zeros_like(v)]
                for k, kk in enumerate(mx.random.split(key, a.rounds)):
                    rate = 0.02 * (1 - 0.95 * k / a.rounds)
                    w, z = s.probes(kk, 8 if c else 1)
                    _, g = step(y, v, w, z)
                    m = [0.9 * p + 0.1 * h for p, h in zip(m, g)]
                    q = [0.99 * p + 0.01 * h * h for p, h in zip(q, g)]
                    y, v = (p - rate * f * mm / (mx.sqrt(qq) + 1e-8) for p, f, mm, qq in zip((y, v), (1.0, 0.1), m, q))
                    v = v / mx.sqrt(mx.sum(v * v))
                    mx.eval(y, v, m, q)
                u = expo(y)
                _, top = excess(s, u, eps)
                if c:
                    total, err, low = s.corrected(u, start=v)
                    rest = total - beta * low
                else:
                    total = s.plain(u, start=v)
                    low, rest = (total - 2) / beta, 2.0
                mean = float(np.mean([float(mx.mean(d)) for d in s.defects(u).values()]))
                rows.append((total, low, rest, float(top), mean))
            worst = min(rows)
            total, low, rest, top, mean = worst
            need = "every beta" if low >= 0 and rest >= 0 else (f"beta > {-rest / low:.1f}" if low > 0 else "never")
            print(f"  c {c:.2f}  eps {eps:.2f}: at beta 8 {total:+7.2f}   K {low:+.3f} rest {rest:+.2f}   {need:14s}  largest defect {top:.2f}, mean {mean:.3f}"
                  f"   all starts {[round(float(r[0]), 2) for r in rows]}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
