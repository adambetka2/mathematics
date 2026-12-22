import argparse
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.slice_curvature import SliceCurvature, dot, mul, pure

from collar_patch import rate


class BoxShare(SliceCurvature):
    def __init__(self, outer, beta, low, size):
        super().__init__(outer, beta, 0.0)
        side = outer.shape[1]
        inside = np.zeros((side,) * 3, np.float32)
        inside[low:low + size, low:low + size, low:low + size] = 1
        self.links, self.faces = [], {}
        for m in range(3):
            self.links.append(inside * np.roll(inside, -1, axis=m))
            for n in range(m + 1, 3):
                face = inside * np.roll(inside, -1, axis=m) * np.roll(inside, -1, axis=n) * np.roll(np.roll(inside, -1, axis=m), -1, axis=n)
                self.faces[m, n] = mx.array(face * size / (size - 1))[None, ..., None]
        self.carried = mx.array(np.stack(self.links))[None, ..., None]

    def bend(self, u, v):
        d = mul(u, pure(v))
        size = mx.sum(v * v, -1, keepdims=True)
        dd = -size * u
        total = dot(size, mul(mx.broadcast_to(self.outer[None], u.shape), u)[..., :1])
        for (m, n), share in self.faces.items():
            sides = []
            for a, b in ((m, n), (n, m)):
                p, dp, ddp = u[:, a], d[:, a], dd[:, a]
                q, dq, ddq = self.up(u[:, b], a), self.up(d[:, b], a), self.up(dd[:, b], a)
                sides.append((mul(p, q), mul(dp, q) + mul(p, dq), mul(ddp, q) + 2 * mul(dp, dq) + mul(p, ddq)))
            (l, dl, ddl), (r, dr, ddr) = sides
            total = total - dot(share * ddl, r) - 2 * dot(share * dl, dr) - dot(share * l, ddr)
        return total


def sphere(rng, shape):
    q = rng.normal(size=shape + (4,))
    return (q / np.linalg.norm(q, axis=-1, keepdims=True)).astype(np.float32)


def neighbours(rng, side, spread):
    if spread == 0:
        out = np.zeros((3, side, side, side, 4), np.float32)
        out[..., 0] = 2
        return out
    total = 0
    for _ in range(2):
        angle = spread * rng.normal(size=(3, side, side, side, 3))
        size = np.linalg.norm(angle, axis=-1, keepdims=True)
        total = total + np.concatenate([np.cos(size), np.sin(size) * angle / size], -1)
    return total.astype(np.float32)


def outside(rng, side, kind):
    if kind == "random":
        return sphere(rng, (3, side, side, side))
    out = np.zeros((3, side, side, side, 4), np.float32)
    out[..., 0] = -1.0 if kind == "flipped" else rng.choice([-1.0, 1.0], size=(3, side, side, side))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 3.85])
    ap.add_argument("--size", type=int, default=2)
    ap.add_argument("--collars", type=int, nargs="+", default=[1])
    ap.add_argument("--spreads", type=float, nargs="+", default=[0.0])
    ap.add_argument("--kinds", nargs="+", default=["random", "signs", "flipped"])
    ap.add_argument("--worlds", type=int, default=4)
    ap.add_argument("--copies", type=int, default=64)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--span", type=float, default=12.0)
    a = ap.parse_args()
    print(f"one box of {a.size}^3 sites with its share of every plaquette; field free on a collar; everything else frozen", flush=True)
    print("  outside links: random, random signs, or all flipped to -1; spread = how far the neighbour slices disagree", flush=True)
    for beta in a.betas:
        for collar in a.collars:
            side = a.size + 2 * collar + 2
            low = 1 + collar
            moving = np.zeros((1, 3, side, side, side, 1), np.float32)
            moving[:, :, low - collar:low + a.size + collar, low - collar:low + a.size + collar, low - collar:low + a.size + collar] = 1
            mask = moving[0, ..., 0] > 0
            for spread in a.spreads:
                for kind in a.kinds:
                    t = time.time()
                    found = []
                    for world in range(1 if kind == "flipped" and spread == 0 else a.worlds):
                        rng = np.random.default_rng(900 + world)
                        s = BoxShare(mx.array(neighbours(rng, side, spread)), beta, low, a.size)
                        u = np.broadcast_to(outside(rng, side, kind), (a.copies, 3, side, side, side, 4)).copy()
                        u[:, mask] = sphere(rng, (a.copies, int(mask.sum())))
                        r, _ = rate(s, mx.array(u), mx.array(moving), s.carried, a.share, a.span, 0.02, mx.random.key(world))
                        found.append(r[len(r) // 2:].mean())
                    print(f"  beta {beta:5.2f} collar {collar} spread {spread:.2f} outside {kind:8s}: lowest {min(found):+8.2f}   middle {np.median(found):+8.2f}"
                          f"   negative in {sum(x < 0 for x in found)} of {len(found)}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
