import argparse
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from block_step import BlockStep, unit
from calm_blocks import energy
from frozen_box import layout, surroundings
from soft_box import cutting, momenta
from ymcore.slice_curvature import dot, expo, lowest, mul


def wide(x):
    return x.reshape((-1,) + (1,) * 6)


def matrix(s, u, block=64):
    count = int(np.prod(s.shape))
    out = np.zeros((count, count), np.float64)
    turn = mx.compile(lambda w, v: 0.5 * s.turn(w, v))
    many = mx.repeat(u, block, axis=0)
    for start in range(0, count, block):
        e = np.zeros((block, count), np.float32)
        e[np.arange(block), start + np.arange(block)] = 1
        out[start:start + block] = np.array(turn(many, mx.array(e.reshape((block,) + s.shape)))).reshape(block, count)
    return 0.5 * (out + out.T)


def snapshots(s, u, levels, rounds, rate):
    move = mx.compile(lambda w: unit(mul(w, expo(-rate * s.force(w)))))
    found = {level: np.array(u) for level in levels}
    done = {level: np.zeros(u.shape[0], bool) for level in levels}
    for _ in range(rounds):
        u = move(u)
        e = np.array(energy(s, u))
        for level in levels:
            now = (e < level) & ~done[level]
            if now.any():
                found[level][now] = np.array(u)[now]
                done[level] |= now
        if all(d.all() for d in done.values()):
            break
    return np.concatenate([found[level][done[level]] for level in levels])


def settle(s, u, rounds):
    slope = mx.compile(mx.grad(lambda y, b: mx.sum(mx.square(s.force(mul(b, expo(y)))))))
    zero = mx.zeros((u.shape[0],) + s.shape)
    m, q = zero, wide(mx.zeros((u.shape[0],)))
    for k in range(rounds):
        g = slope(zero, u)
        m = 0.9 * m + 0.1 * g
        q = 0.99 * q + 0.01 * wide(dot(g, g)) / float(np.prod(s.shape))
        u = unit(mul(u, expo(-(0.01 * (1 - k / rounds) ** 2 + 1e-5) * m / (mx.sqrt(q) + 1e-12))))
        mx.eval(u, m, q)
    return u


def polish(s, u, steps):
    for _ in range(steps):
        f = np.array(s.force(u)).ravel().astype(np.float64)
        if np.linalg.norm(f) < 1e-4:
            break
        values, vectors = np.linalg.eigh(matrix(s, u))
        part = vectors.T @ f
        move = -(vectors @ (part * values / (values ** 2 + 1e-4)))
        move *= min(1.0, 0.5 / np.abs(move).max())
        u = unit(mul(u, expo(mx.array(move.reshape((1,) + s.shape).astype(np.float32)))))
    return u, float(mx.sqrt(dot(s.force(u), s.force(u)))[0])


def saddles(a):
    s, bare = BlockStep(4, a.pin, a.gauge), BlockStep(4, a.pin, 0.0)
    rng = np.random.default_rng(1)
    t = time.time()
    start = expo(mx.array((1.5 * rng.normal(size=(a.starts,) + s.shape)).astype(np.float32)))
    u = settle(s, mx.array(snapshots(s, start, a.levels, 4000, 0.01)), a.rounds)
    e = np.array(energy(s, u))
    f = np.array(mx.sqrt(dot(s.force(u), s.force(u))))
    print(f"calm states met on the way down, side 4, flat coarse field; {len(e)} tries from energies {a.levels}, {(e < 1e-2).sum()} end at the flat field   {time.time() - t:.0f}s", flush=True)
    order = [k for k in np.argsort(f) if e[k] > 1e-2][:a.checked]
    for k in order:
        t = time.time()
        w, left = polish(bare, u[int(k):int(k) + 1], 8)
        cost = float(energy(s, w)[0])
        free = np.linalg.eigvalsh(matrix(bare, w))
        low = np.linalg.eigvalsh(matrix(s, w))[0]
        fall = -free[free < -1e-3].sum()
        signs = float(mx.max(1 - mx.square(sum_trace(s, w))))
        print(f"  energy {e[k]:8.3f} to {cost:8.3f}, force left {f[k]:.0e} to {left:.0e}: lowest stiffness {low:+.3f}, {(free < -1e-3).sum()} unstable directions with total {fall:.2f}, balance {low + a.share * fall:+.3f}, distance from signs {signs:.2f}   {time.time() - t:.0f}s", flush=True)


def sum_trace(s, u):
    out = []
    for m in range(4):
        for n in range(m + 1, 4):
            out.append(mx.sum(mul(u[:, m], s.up(u[:, n], m)) * mul(u[:, n], s.up(u[:, m], n)), -1))
    return mx.stack(out)


def frozen(a):
    side = a.width + 2 * a.collar + 2
    s = BlockStep(side, a.pin, a.gauge)
    carried, moving = layout(side, a.width, a.collar)
    every = cutting(a.pin, a.gauge, a.width, momenta())[2]
    print(f"rolling downhill inside frozen surroundings, box width {a.width}, {a.collar} protective layers; the lowest stiffness has to exceed the price {every:.3f}", flush=True)
    move = mx.compile(lambda w: unit(mul(w, expo(-0.02 * moving * s.force(w)))))
    for kind in a.outside:
        for number in range(a.fields):
            t = time.time()
            rng = np.random.default_rng(number)
            out = surroundings(kind, side, rng)
            u = expo(mx.array((1.5 * rng.normal(size=(1,) + s.shape)).astype(np.float32))) * moving + out * (1 - moving)
            u = unit(u)
            for _ in range(a.rounds):
                u = move(u)
                mx.eval(u)
            left = float(mx.sqrt(dot(moving * s.force(u), moving * s.force(u)))[0])
            _, low, miss = lowest(mx.compile(lambda x: 0.5 * s.turn(u, x * carried) * carried + 60.0 * x * (1 - carried)), (1,) + s.shape, rounds=600, tol=5e-3)
            faces = np.array(mx.max(1 - sum_trace(s, u), axis=0))[0]
            c = side // 4 * 2 + 1
            middle = faces[tuple(slice(c - 1, c + 1) for _ in range(4))].max()
            print(f"  outside {kind:12s} {number}: force left {left:.0e}, largest defect near the middle {middle:.1e}, lowest stiffness {low:+.4f} (error {miss:.0e}), left after the price {low - every:+.4f}   {time.time() - t:.0f}s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["saddles", "frozen"], default="saddles")
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--gauge", type=float, default=1.4)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--starts", type=int, default=24)
    ap.add_argument("--levels", type=float, nargs="+", default=[200.0, 60.0, 25.0, 12.0])
    ap.add_argument("--rounds", type=int, default=6000)
    ap.add_argument("--checked", type=int, default=8)
    ap.add_argument("--width", type=int, default=16)
    ap.add_argument("--collar", type=int, default=2)
    ap.add_argument("--fields", type=int, default=2)
    ap.add_argument("--outside", nargs="+", default=["random", "half-flux", "signs"])
    a = ap.parse_args()
    saddles(a) if a.part == "saddles" else frozen(a)


if __name__ == "__main__":
    main()
