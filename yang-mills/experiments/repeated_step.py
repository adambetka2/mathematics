import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))

from ymcore.averaged_blocking import (AREAS, AveragedBlock, StepLoss, coarse_part, draw_coarse, flat_links, loop_slopes,
                                      settling_rate, thermal)

NAMES = tuple(AREAS)


def blocked(beta, side, history, pin, seed):
    u, rng = thermal(side * 2 ** len(history), beta, seed), np.random.default_rng(seed)
    for lead in history:
        u = coarse_part(draw_coarse(u, pin * lead, rng))
        mx.eval(u)
    return u


def measured_action(a, beta, weights, history):
    t = time.time()
    seen, found = [], []
    lead = AveragedBlock(8, weights, a.pin).beta
    for number in range(a.samples):
        u = blocked(beta, 8, history, a.pin, 100 + number)
        coarse = draw_coarse(u, a.pin * lead, np.random.default_rng(number))
        s = AveragedBlock(8, weights, a.pin, 0.0, coarse)
        walk = StepLoss(s, 0.01)
        w = walk.settle(mx.repeat(u, a.copies, axis=0), a.rounds // 4, mx.random.key(number))
        total = 0.0
        for k in mx.random.split(mx.random.key(1000 + number), a.rounds):
            w = walk.walk(w, mx.random.normal(w.shape[:-1] + (3,), key=k))
            total = total + s.pull(w)
            mx.eval(w, total)
        mean = coarse_part(total / a.rounds)
        found.append([np.array(mx.mean(mean[i::2], axis=0)).ravel().astype(np.float64) for i in (0, 1)])
        seen.append(np.stack([np.array(r).ravel().astype(np.float64) for r in loop_slopes(coarse_part(coarse), NAMES)]))
    x = np.concatenate(seen, axis=1)
    y = [np.concatenate([f[i] for f in found]) for i in (0, 1)]
    left = lambda c, z: float((y[0] - c @ z) @ (y[1] - c @ z)) / float(y[0] @ y[1])
    c = np.linalg.solve(x @ x.T, x @ (y[0] + y[1]) / 2)
    one = np.array([x[0] @ (y[0] + y[1]) / 2 / (x[0] @ x[0])])
    print(f"  action after step {len(history) + 1}: plaquette alone {one[0]:.3f} (leaves out {left(one, x[:1]):.3f} of the force); "
          + ", ".join(f"{n} {v:+.4f}" for n, v in zip(NAMES, c)) + f" (leaves out {left(c, x):.4f})   {time.time() - t:.0f}s", flush=True)
    return dict(zip(NAMES, c.tolist()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0])
    ap.add_argument("--steps", type=int, default=3)
    ap.add_argument("--samples", type=int, default=2)
    ap.add_argument("--copies", type=int, default=8)
    ap.add_argument("--rounds", type=int, default=800)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--gauge", type=float, default=2.0)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--breed", type=int, default=8)
    ap.add_argument("--span", type=float, default=15.0)
    a = ap.parse_args()
    for beta in a.betas:
        print(f"repeated block steps from beta {beta}, averaged coarse links, pin {a.pin}, gauge term {a.gauge}, share {a.share}", flush=True)
        weights, history = {"plaquette": beta}, []
        for level in range(1, a.steps + 1):
            flat = AveragedBlock(4, weights, a.pin, a.gauge)
            real = blocked(beta, 4, history, a.pin, 7)
            held = AveragedBlock(4, weights, a.pin, a.gauge, draw_coarse(real, a.pin * flat.beta, np.random.default_rng(1)))
            for name, s, start in (("flat", flat, flat_links(4)), ("real", held, real)):
                r = settling_rate(s, mx.repeat(start, a.breed, axis=0), a.share, a.span, 0.01, mx.random.key(3))
                k = len(r) // 5
                print(f"  step {level}, coupling for smooth fields {s.beta:.3f}, {name} coarse field: rate by fifth {np.round([r[i * k:(i + 1) * k].mean() for i in range(5)], 2)}", flush=True)
            if level < a.steps:
                new = measured_action(a, beta, weights, history)
                history, weights = history + [flat.beta], new


if __name__ == "__main__":
    main()
