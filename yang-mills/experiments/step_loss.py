import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))

from ymcore.averaged_blocking import AveragedBlock, StepLoss, coarse_part, draw_coarse, flat_links, thermal
from ymcore.slice_curvature import FLIP, mul, pure


def spread(xi, side):
    out = np.zeros((xi.shape[0], 4) + (side,) * 4 + (3,), np.float32)
    out[:, :, ::2, ::2, ::2, ::2] = xi
    return mx.array(out)


def turned(v, f):
    return mul(mul(v, pure(f)), v * FLIP)[..., 1:]


def gauge_directions(v, half):
    count = 3 * half ** 4
    phi = mx.array(np.eye(count, dtype=np.float32).reshape((count,) + (half,) * 4 + (3,)))
    out = []
    for m in range(4):
        here = turned(mx.broadcast_to(v[:, m] * FLIP, (count,) + v[:, m].shape[1:]), phi)
        out.append(here - mx.roll(phi, -1, axis=m + 1))
    return np.linalg.qr(np.array(mx.stack(out, axis=1)).reshape(count, -1).T.astype(np.float64))[0]


def gentle_directions(v, half, wanted):
    size = 12 * half ** 4
    out = np.zeros((size, size))
    for start in range(0, size, 192):
        top = min(size, start + 192)
        e = np.zeros((top - start, size), np.float32)
        e[np.arange(top - start), np.arange(start, top)] = 1
        f = mx.array(e.reshape((-1, 4) + (half,) * 4 + (3,)))
        rows = []
        for m in range(4):
            total = 0.0
            for n in range(4):
                g = mx.broadcast_to(mx.roll(v[:, n], -1, axis=m + 1), (top - start,) + v[:, n].shape[1:])
                total = total + 2 * f[:, m] - turned(g, mx.roll(f[:, m], -1, axis=n + 1))
                total = total - mx.roll(turned(g * FLIP, f[:, m]), 1, axis=n + 1)
            rows.append(total)
        out[start:top] = np.array(mx.stack(rows, axis=1)).reshape(top - start, size)
    q = gauge_directions(v, half)
    keep = np.eye(size) - q @ q.T
    values, vectors = np.linalg.eigh(keep @ (0.5 * (out + out.T)) @ keep + 100.0 * q @ q.T)
    return values[:wanted], vectors[:, :wanted].T


def waves(half):
    x = np.indices((half,) * 4)
    names, out = [], []
    for name, k in (("constant", (0, 0, 0, 0)), ("longest wave", (0, 1, 0, 0)), ("diagonal wave", (0, 1, 1, 0)), ("shortest wave", (0, half // 2, 0, 0)), ("shortest diagonal", (0, half // 2, half // 2, half // 2))):
        f = np.zeros((4,) + (half,) * 4 + (3,))
        f[0, ..., 2] = np.cos(2 * math.pi * sum(c * y for c, y in zip(k, x)) / half)
        names.append(name)
        out.append(f / np.linalg.norm(f))
    return names, np.stack(out)


def report(name, exact, above, t):
    copies = exact.shape[0]
    mean, high = exact.mean(0), above.mean(0)
    values, vectors = np.linalg.eigh(mean)
    top = vectors[:, -1]
    each = np.einsum("i,cij,j->c", top, exact, top)
    print(f"  {name}: largest loss {values[-1]:.3f} (spread between copies {each.std() / math.sqrt(copies):.3f}), next {np.round(values[-2:-5:-1], 3)}, middle {np.median(values):.3f}; crude upper value {np.linalg.eigvalsh(high)[-1]:.3f}   {time.time() - t:.0f}s", flush=True)
    return values, vectors


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[1000.0, 15.0, 8.0])
    ap.add_argument("--part", choices=["flat", "gentle", "all"], default="flat")
    ap.add_argument("--side", type=int, default=8)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--step", type=float, default=0.02)
    ap.add_argument("--length", type=float, default=9.0)
    ap.add_argument("--copies", type=int, default=6)
    ap.add_argument("--fields", type=int, default=1)
    ap.add_argument("--wanted", type=int, default=10)
    a = ap.parse_args()
    half, rounds = a.side // 2, int(a.length / a.step)
    print(f"loss of one averaged block step, fine side {a.side}, pin {a.pin}, step {a.step}, length {a.length}; 4 is the ideal", flush=True)
    for beta in a.betas:
        weights = {"plaquette": beta}
        if a.part == "flat":
            t = time.time()
            names, xi = (f[:a.wanted] for f in waves(half))
            loss = StepLoss(AveragedBlock(a.side, weights, a.pin), a.step)
            u = loss.settle(flat_links(a.side, a.copies), 2 * rounds, mx.random.key(1))
            exact, above = loss.matrix(u, spread(xi, a.side), rounds, mx.random.key(2))
            for i, name in enumerate(names):
                e, h = exact[:, i, i], above[:, i, i]
                print(f"  beta {beta:7.2f} flat coarse field, {name:18s}: loss {e.mean():.4f} +- {e.std() / math.sqrt(a.copies):.4f}   crude upper value {h.mean():.4f}", flush=True)
            print(f"    {time.time() - t:.0f}s", flush=True)
            continue
        for number in range(a.fields):
            t = time.time()
            real = thermal(a.side, beta, 21 + number)
            coarse = draw_coarse(real, a.pin * beta, np.random.default_rng(number))
            small = coarse_part(coarse)
            loss = StepLoss(AveragedBlock(a.side, weights, a.pin, 0.0, coarse), a.step)
            u = loss.settle(mx.repeat(real, a.copies, axis=0), rounds, mx.random.key(1))
            size = 12 * half ** 4
            if a.part == "gentle":
                bends, vectors = gentle_directions(small, half, a.wanted)
                print(f"  beta {beta:.2f} field {number}: gentlest coarse directions have roughness {np.round(bends, 2)}", flush=True)
            else:
                vectors = np.linalg.svd(np.eye(size) - (lambda q: q @ q.T)(gauge_directions(small, half)))[2][:size - 3 * half ** 4 + 3]
            exact, above = loss.matrix(u, spread(vectors.reshape((-1, 4) + (half,) * 4 + (3,)), a.side), rounds, mx.random.key(2))
            report(f"beta {beta:7.2f} real coarse field {number}, {len(vectors)} directions", exact, above, t)


if __name__ == "__main__":
    main()
