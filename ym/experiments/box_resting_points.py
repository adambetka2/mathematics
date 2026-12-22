import argparse
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.slice_curvature import SliceCurvature, expo, mul

from box_check import BoxShare, neighbours, sphere
from collar_patch import rate


def unit(u):
    return u / mx.sqrt(mx.sum(u * u, -1, keepdims=True))


class Region:
    def __init__(self, size, collar, share):
        self.size, self.collar, self.share = size, collar, share
        self.side = size + 2 * collar + 2
        self.low = 1 + collar
        self.span = (self.low - collar, self.low + size + collar)
        mask = np.zeros((1, 3) + (self.side,) * 3 + (1,), np.float32)
        cut = slice(*self.span)
        mask[:, :, cut, cut, cut] = 1
        self.moving = mx.array(mask)
        self.outer = mx.array(neighbours(np.random.default_rng(0), self.side, 0.0))
        self.box = BoxShare(self.outer, 1.0, self.low, size)
        self.full = SliceCurvature(self.outer, 1.0, 0.0)
        self.zero = mx.zeros((1,) + self.full.shape)

    def draw(self, rng):
        return mx.array(sphere(rng, (1, 3) + (self.side,) * 3))

    def settle(self, u, steps, speed=0.06):
        p = self.zero
        for k in range(steps):
            p = 0.85 * p - speed * self.full.force(u) * self.moving
            u = unit(mul(u, expo(p)))
            if k % 25 == 24:
                mx.eval(u, p)
        return u

    def hessian(self, s, u, mark, batch=96):
        index = np.flatnonzero(np.broadcast_to(np.array(mark), (1,) + s.shape).ravel() > 0)
        turn = mx.compile(lambda a, b: 0.5 * s.turn(a, b))
        rows = []
        for k in range(0, len(index), batch):
            part = index[k:k + batch]
            e = np.zeros((len(part), int(np.prod(s.shape))), np.float32)
            e[np.arange(len(part)), part] = 1
            v = mx.array(e.reshape((len(part),) + s.shape))
            rows.append(np.array(turn(mx.broadcast_to(u, v.shape[:-1] + (4,)), v)).reshape(len(part), -1)[:, index])
        h = np.concatenate(rows).astype(np.float64)
        return np.linalg.eigvalsh(0.5 * (h + h.T))

    def judge(self, u):
        stiff = self.hessian(self.box, u, self.box.carried)[0]
        modes = self.hessian(self.full, u, self.moving)
        down = modes[modes < -1e-3]
        force = float(mx.sqrt(mx.max(mx.sum(mx.square(self.full.force(u) * self.moving), -1))))
        return dict(value=stiff - self.share * down.sum(), stiff=stiff, down=-down.sum(), count=len(down), force=force)


def saddles(r, tries, steps=2500):
    square = mx.compile(mx.value_and_grad(lambda y, b: mx.sum(mx.square(r.full.force(unit(mul(b, expo(y)))) * r.moving))))
    out = []
    for world in range(tries):
        rng = np.random.default_rng(3000 + world)
        u = np.array(r.draw(rng))
        if world % 2:
            u = np.zeros_like(u)
            u[..., 0] = 1
            for _ in range(1 + world % 5):
                x = (0, rng.integers(3)) + tuple(rng.integers(*r.span, 3))
                u[x] = -u[x]
            u = mul(mx.array(u), expo(mx.array(0.05 * rng.normal(size=r.zero.shape).astype(np.float32))))
        u = unit(mx.array(u))
        m, q = r.zero, r.zero
        for k in range(steps):
            _, g = square(r.zero, u)
            g = g * r.moving
            m, q = 0.9 * m + 0.1 * g, 0.99 * q + 0.01 * g * g
            u = unit(mul(u, expo(-0.01 * (1 - 0.97 * k / steps) * m / (mx.sqrt(q) + 1e-9))))
            if k % 20 == 0:
                mx.eval(u, m, q)
        row = r.judge(u)
        if row["force"] < 0.05 and row["count"]:
            out.append(row)
    return out


def attack(r, seed, rounds):
    rng = np.random.default_rng(seed)
    base = r.settle(r.draw(rng), 600)
    v = mx.array(rng.normal(size=r.zero.shape).astype(np.float32)) * r.box.carried
    still = 1.0 - r.moving
    mx.eval(still, base, v, r.zero, r.moving, r.outer, r.box.carried, list(r.box.faces.values()))

    def run(edge, base):
        u = unit(mul(base, expo(edge * still)))
        p = mx.zeros(edge.shape)
        for _ in range(24):
            p = 0.8 * p - 0.06 * r.full.force(u) * r.moving
            u = unit(mul(u, expo(p)))
        return u

    def loss(edge, base, v):
        w = v * r.box.carried
        return mx.sum(r.box.bend(run(edge, base), w)) / mx.sum(w * w)
    step, after = mx.compile(mx.value_and_grad(loss, argnums=(0, 2))), mx.compile(run)
    for k in range(rounds):
        _, (ge, gv) = step(r.zero, base, v)
        top = mx.sqrt(mx.max(mx.sum(ge * ge, -1))) + 1e-9
        base = unit(mul(after(r.zero, base), expo(-0.1 * (1 - 0.95 * k / rounds) * ge / top * still)))
        v = v * r.box.carried - 0.08 * gv
        v = v / mx.sqrt(mx.sum(v * v))
        mx.eval(base, v)
    return r.settle(base, 3000, 0.04)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--size", type=int, default=2)
    ap.add_argument("--collars", type=int, nargs="+", default=[1, 2])
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 3.85])
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--attacks", type=int, default=3)
    ap.add_argument("--rounds", type=int, default=700)
    ap.add_argument("--saddles", type=int, default=12)
    a = ap.parse_args()
    print(f"box {a.size}^3, neighbour slices agree, share {a.share}", flush=True)
    print("value per beta at a resting point = lowest stiffness of the box + share * sum of the unstable strengths", flush=True)
    for collar in a.collars:
        r = Region(a.size, collar, a.share)
        t = time.time()
        if collar == a.collars[0] and a.saddles:
            rows = saddles(r, a.saddles)
            if rows:
                low = min(rows, key=lambda x: x["value"])
                print(f"  layers {collar}: {len(rows)} saddles in {a.saddles} searches, lowest value {low['value']:+.2f} with {low['count']} unstable directions, "
                      f"numbers of unstable directions {sorted(x['count'] for x in rows)}   {time.time() - t:.0f}s", flush=True)
        found = []
        for k in range(a.attacks):
            t = time.time()
            u = attack(r, 700 + k, a.rounds)
            row = r.judge(u)
            found.append((row["value"], k, u))
            print(f"  layers {collar} attack {k}: value {row['value']:+.3f}, unstable directions {row['count']}, left-over force {row['force']:.0e}   {time.time() - t:.0f}s", flush=True)
        value, _, u = min(found, key=lambda x: x[:2])
        for beta in a.betas:
            s = BoxShare(r.outer, beta, r.low, a.size)
            start = np.broadcast_to(np.array(u), (64,) + u.shape[1:]).copy()
            log, _ = rate(s, mx.array(start), r.moving, s.carried, a.share, 16.0, 0.02, mx.random.key(3))
            print(f"  layers {collar} worst surrounding (value {value:+.3f}) at beta {beta:5.2f}: settling rate {log[len(log) // 2:].mean():+7.2f}", flush=True)


if __name__ == "__main__":
    main()
