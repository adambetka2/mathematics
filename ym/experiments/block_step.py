import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.slice_curvature import FLIP, dot, expo, lowest, mul, pure


def unit(u):
    return u / mx.sqrt(mx.sum(u * u, -1, keepdims=True))


class BlockStep:
    def __init__(self, side, pin, stiffness):
        self.side, self.pin, self.stiffness = side, pin, stiffness
        self.shape = (4,) + (side,) * 4 + (3,)
        corner = np.all(np.indices((side,) * 4) % 2 == 0, axis=0)
        self.corner = mx.array(corner.astype(np.float32))[..., None]
        self.inner = 1.0 - self.corner

    def up(self, f, m):
        return mx.roll(f, -1, axis=m + 1)

    def down(self, f, m):
        return mx.roll(f, 1, axis=m + 1)

    def force(self, u):
        back = u * FLIP
        out = []
        for m in range(4):
            total = self.pin * (self.corner * self.up(u[:, m], m) + self.down(self.corner * u[:, m], m))
            for n in range(4):
                if n != m:
                    ahead = self.up(u[:, n], m)
                    total = total + mul(mul(ahead, self.up(back[:, m], n)), back[:, n])
                    total = total + mul(self.down(mul(ahead * FLIP, back[:, m]), n), self.down(u[:, n], n))
            out.append(mul(total, u[:, m])[..., 1:])
        return mx.stack(out, axis=1)

    def bend(self, u, v):
        d = mul(u, pure(v))
        dd = -mx.sum(v * v, -1, keepdims=True) * u
        total = 0.0
        for m in range(4):
            for n in range(m, 4):
                sides = []
                for a, b in (((m, n), (n, m)) if n > m else ((m, m),)):
                    p, dp, ddp = u[:, a], d[:, a], dd[:, a]
                    q, dq, ddq = self.up(u[:, b], a), self.up(d[:, b], a), self.up(dd[:, b], a)
                    sides.append((mul(p, q), mul(dp, q) + mul(p, dq), mul(ddp, q) + 2 * mul(dp, dq) + mul(p, ddq)))
                if n > m:
                    (l, dl, ddl), (r, dr, ddr) = sides
                    total = total - dot(ddl, r) - 2 * dot(dl, dr) - dot(l, ddr)
                else:
                    total = total - self.pin * mx.sum(sides[0][2][..., :1] * self.corner, axis=(1, 2, 3, 4, 5))
        moved = mul(mul(u, pure(v)), u * FLIP)[..., 1:]
        t = sum(moved[:, m] - self.down(v[:, m], m) for m in range(4)) * self.inner
        return total + self.stiffness * dot(t, t)

    def turn(self, u, v):
        return mx.grad(lambda x: mx.sum(self.bend(u, x)))(v)


def rate(s, u, beta, share, span, step, key, block=10):
    copies = u.shape[0]
    k0, key = mx.random.split(key)
    wide = lambda x: x.reshape((-1,) + (1,) * 6)
    v = mx.random.normal((copies,) + s.shape, key=k0)
    v = v / wide(mx.sqrt(dot(v, v)))
    dt = step / beta

    def move(u, v, z):
        v = v - dt * (0.5 * beta * s.turn(u, v) + 2 * (1 - share) * v)
        d = -share * dt * beta * s.force(u) + math.sqrt(2 * share * dt) * z
        half = expo(-0.5 * d)
        v = mul(mul(half, pure(v)), half * FLIP)[..., 1:]
        return unit(mul(u, expo(d))), v
    move = mx.compile(move)
    logs = []
    for _ in range(int(span / step) // block):
        for _ in range(block):
            key, kk = mx.random.split(key)
            u, v = move(u, v, mx.random.normal(v.shape, key=kk))
        size = mx.sqrt(dot(v, v))
        mx.eval(u, v, size)
        w = np.array(size).astype(np.float64)
        logs.append(math.log(w.mean()))
        key, kk = mx.random.split(key)
        pick = np.searchsorted(np.cumsum(w) / w.sum(), (np.arange(copies) + float(mx.random.uniform(key=kk))) / copies)
        pick = mx.array(pick.clip(0, copies - 1).astype(np.int32))
        u, v = u[pick], v[pick] / wide(size[pick])
    return -np.array(logs) / (block * dt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 5.0, 3.85])
    ap.add_argument("--side", type=int, default=4)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--stiffness", type=float, default=4.0)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--copies", type=int, default=32)
    ap.add_argument("--span", type=float, default=16.0)
    ap.add_argument("--step", type=float, default=0.02)
    ap.add_argument("--runs", type=int, default=2)
    a = ap.parse_args()
    s = BlockStep(a.side, a.pin, a.stiffness)
    flat = expo(mx.zeros((1,) + s.shape))
    low = lowest(mx.compile(lambda x: 0.5 * s.turn(flat, x)), (1,) + s.shape, rounds=400)[1]
    print(f"whole block step at once: fine side {a.side}, coarse field flat, pin {a.pin}, gauge directions stiffened by {a.stiffness}, share {a.share}", flush=True)
    print(f"flat stiffness {low:.4f}; rate at which the worst perturbation shrinks, bred over {a.copies} copies", flush=True)
    for beta in a.betas:
        for kind in ("smooth", "flipped"):
            t = time.time()
            late = []
            for run in range(a.runs):
                rng = np.random.default_rng(run)
                u = np.array(expo(mx.array((0.1 * rng.normal(size=(a.copies,) + s.shape)).astype(np.float32))))
                if kind == "flipped":
                    for c in range(a.copies):
                        for _ in range(1 + c % 5):
                            x = (c, rng.integers(4)) + tuple(rng.integers(0, a.side, 4))
                            u[x] = -u[x]
                r = rate(s, unit(mx.array(u)), beta, a.share, a.span, a.step, mx.random.key(run + 1))
                late.append(r[len(r) // 2:].mean())
            print(f"  beta {beta:5.2f} from {kind:8s}: long run {np.mean(late):+7.3f}   runs {np.round(late, 3)}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
