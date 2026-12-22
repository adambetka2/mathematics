import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from block_step import BlockStep, rate, unit
from ymcore.colour_response import thermal_links
from ymcore.slice_curvature import FLIP, arrange, dot, expo, mul


class HeldStep(BlockStep):
    def __init__(self, side, pin, stiffness, coarse):
        super().__init__(side, 0.0, stiffness)
        self.hold, self.coarse = pin, coarse

    def force(self, u):
        extra = []
        for m in range(4):
            back = self.coarse[:, m] * FLIP
            first = self.corner * mul(self.up(u[:, m], m), back)
            second = self.down(self.corner * mul(back, u[:, m]), m)
            extra.append(self.hold * mul(first + second, u[:, m])[..., 1:])
        return super().force(u) + mx.stack(extra, axis=1)

    def bend(self, u, v):
        total = super().bend(u, v)
        d = mul(u, mx.concatenate([mx.zeros_like(v[..., :1]), v], -1))
        dd = -mx.sum(v * v, -1, keepdims=True) * u
        for m in range(4):
            q, dq, ddq = self.up(u[:, m], m), self.up(d[:, m], m), self.up(dd[:, m], m)
            both = mul(dd[:, m], q) + 2 * mul(d[:, m], dq) + mul(u[:, m], ddq)
            total = total - self.hold * dot(self.corner * both, mx.broadcast_to(self.coarse[:, m], both.shape))
        return total


def roughness(s, coarse):
    out = []
    for m in range(4):
        for n in range(m + 1, 4):
            two = lambda f, d: mx.roll(f, -2, axis=d + 1)
            left = mul(coarse[:, m], two(coarse[:, n], m))
            right = mul(coarse[:, n], two(coarse[:, m], n))
            defect = 1 - mx.sum(left * right, -1, keepdims=True)
            out.append(np.array(defect)[np.array(s.corner)[None] > 0])
    return np.concatenate(out)


def rough_field(kind, side, rng):
    v = np.zeros((4,) + (side,) * 4 + (4,), np.float32)
    v[..., 0] = 1
    grid = np.indices((side,) * 4) // 2
    if kind == "random":
        v = rng.normal(size=v.shape).astype(np.float32)
        v /= np.linalg.norm(v, axis=-1, keepdims=True)
    elif kind == "frustrated":
        for m in range(1, 4):
            v[m, ..., 0] = 1 - 2 * (np.sum(grid[:m], axis=0) % 2)
    elif kind == "one plane":
        v[1, ..., 0] = 1 - 2 * (grid[0] % 2)
    return mx.array(v[None])


def rough_run(a, beta, side, kind):
    copies = max(2, a.copies * 4 ** 4 // side ** 4)
    for number in range(a.fields if kind == "random" else 1):
        t = time.time()
        rng = np.random.default_rng(number)
        s = HeldStep(side, a.pin, a.stiffness, rough_field(kind, side, rng))
        rough = roughness(s, s.coarse)
        u = expo(mx.array((1.5 * rng.normal(size=(copies,) + s.shape)).astype(np.float32)))
        r = rate(s, u, beta, a.share, 2 * a.span, 0.02, mx.random.key(number))
        k = len(r) // 4
        parts = [r[i * k:(i + 1) * k].mean() for i in range(4)]
        print(f"  beta {beta:5.2f} side {side} coarse field {kind} {number}: coarse plaquette defect mean {rough.mean():.3f} largest {rough.max():.2f}   rate by quarter {np.round(parts, 2)}   {time.time() - t:.0f}s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rough", nargs="+", default=[])
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0])
    ap.add_argument("--sides", type=int, nargs="+", default=[4, 8])
    ap.add_argument("--fields", type=int, default=3)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--stiffness", type=float, default=2.0)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--copies", type=int, default=16)
    ap.add_argument("--span", type=float, default=16.0)
    a = ap.parse_args()
    print(f"whole block step with the coarse field of a thermal field held fixed, pin {a.pin}, gauge term {a.stiffness}, share {a.share}", flush=True)
    for beta in a.betas:
        for side in a.sides:
            for kind in a.rough:
                rough_run(a, beta, side, kind)
            if a.rough:
                continue
            copies =max(2, a.copies * 4 ** 4 // side ** 4)
            for number, (lattice, links) in enumerate(thermal_links(side, beta, a.fields)):
                t = time.time()
                rng = np.random.default_rng(number)
                u = mx.array(arrange(lattice, links).astype(np.float32))[None]
                plain = BlockStep(side, a.pin, a.stiffness)
                noise = expo(mx.array((rng.normal(size=(1,) + plain.shape) / math.sqrt(a.pin * beta)).astype(np.float32)))
                pairs = mx.stack([mul(u[:, m], plain.up(u[:, m], m)) for m in range(4)], axis=1)
                s = HeldStep(side, a.pin, a.stiffness, unit(mul(pairs, noise)))
                rough = roughness(s, s.coarse)
                r = rate(s, unit(mx.repeat(u, copies, axis=0)), beta, a.share, a.span, 0.02, mx.random.key(number))
                k = len(r) // 4
                parts = [r[i * k:(i + 1) * k].mean() for i in range(4)]
                print(f"  beta {beta:5.2f} side {side} field {number}: coarse plaquette defect mean {rough.mean():.3f} largest {rough.max():.2f}   rate by quarter {np.round(parts, 2)}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
