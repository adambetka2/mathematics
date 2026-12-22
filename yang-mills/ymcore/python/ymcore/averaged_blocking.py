import itertools
import math

import mlx.core as mx
import numpy as np

from ymcore.colour_response import thermal_links
from ymcore.slice_curvature import FLIP, arrange, dot, expo, mul, pure

NODES, WEIGHTS = np.polynomial.legendre.leggauss(96)
COSINE = mx.array(np.cos(0.5 * math.pi * (NODES + 1)).astype(np.float32))
MASS = mx.array(np.log(WEIGHTS * np.sin(0.5 * math.pi * (NODES + 1)) ** 2).astype(np.float32))
STAIRS = [y for y in itertools.product(range(2), repeat=4) if any(y)]
AREAS = {"plaquette": 1, "rectangle": 8, "chair": 16, "twisted": 8, "plaquette squared": 2, "double square": 16}


def unit(u):
    return u / mx.sqrt(mx.sum(u * u, -1, keepdims=True))


def wide(x):
    return x.reshape((-1,) + (1,) * 6)


def roll(f, x):
    axes = [m + 1 for m in range(4) if x[m]]
    return mx.roll(f, [-x[m] for m in range(4) if x[m]], axis=axes) if axes else f


def log_norm(z):
    return z + mx.logsumexp(z[..., None] * (COSINE - 1) + MASS, axis=-1)


def averaged_lines(u):
    stairs = {}
    for y in STAIRS:
        last = max(m for m in range(4) if y[m])
        before = tuple(0 if m == last else y[m] for m in range(4))
        leg = roll(u[:, last], before)
        stairs[y] = leg if not any(before) else mul(stairs[before], leg)
    out = []
    for m in range(4):
        ahead = tuple(2 if n == m else 0 for n in range(4))
        line = mul(u[:, m], mx.roll(u[:, m], -1, axis=m + 1))
        total = line
        for y in STAIRS:
            if not y[m]:
                total = total + mul(mul(stairs[y], roll(line, y)), roll(stairs[y], ahead) * FLIP)
        out.append(total / 8)
    return mx.stack(out, axis=1)


def trace(u, path):
    x, w = [0, 0, 0, 0], None
    for step in path:
        m = abs(step) - 1
        if step < 0:
            x[m] -= 1
        q = roll(u[:, m], x)
        q = q * FLIP if step < 0 else q
        w = q if w is None else mul(w, q)
        if step > 0:
            x[m] += 1
    return w[..., 0]


def closed_paths():
    chosen, seen = {"rectangle": [], "chair": [], "twisted": []}, set()
    for path in itertools.product([s * m for m in range(1, 5) for s in (1, -1)], repeat=6):
        if any(path[i] == -path[(i + 1) % 6] for i in range(6)):
            continue
        if any(path.count(m) != path.count(-m) for m in range(1, 5)):
            continue
        sites, x = [], [0, 0, 0, 0]
        for step in path:
            sites.append(tuple(x))
            x[abs(step) - 1] += 1 if step > 0 else -1
        if len(set(sites)) < 6:
            continue
        back = tuple(-step for step in reversed(path))
        key = min([path[i:] + path[:i] for i in range(6)] + [back[i:] + back[:i] for i in range(6)])
        if key in seen:
            continue
        seen.add(key)
        flat = len({abs(step) for step in path}) == 2
        opposite = all(path[i] == -path[i + 3] for i in range(3))
        chosen["rectangle" if flat else "twisted" if opposite else "chair"].append(key)
    return chosen


PATHS = closed_paths()


def loops(u, name):
    if name in PATHS:
        return sum(mx.sum(trace(u, path), axis=(1, 2, 3, 4)) for path in PATHS[name])
    total = 0.0
    for m in range(1, 5):
        for n in range(m + 1, 5):
            t = trace(u, (m, m, n, n, -m, -m, -n, -n) if name == "double square" else (m, n, -m, -n))
            total = total + mx.sum(t * t if name == "plaquette squared" else t, axis=(1, 2, 3, 4))
    return total


def loop_slopes(u, names):
    zero = mx.zeros(u.shape[:-1] + (3,))
    return [mx.grad(lambda y: mx.sum(loops(mul(u, expo(y)), name)))(zero) for name in names]


def flat_links(side, copies=1):
    return mx.zeros((copies, 4) + (side,) * 4 + (4,)) + mx.array([1.0, 0.0, 0.0, 0.0])


def thermal(side, beta, seed=11):
    lattice, links = next(iter(thermal_links(side, beta, 1, seed=seed)))
    return mx.array(arrange(lattice, links).astype(np.float32))[None]


def coarse_part(f):
    return f[:, :, ::2, ::2, ::2, ::2]


def draw_coarse(u, strength, rng):
    w = averaged_lines(u)
    size = mx.sqrt(mx.sum(w * w, -1, keepdims=True) + 1e-10)
    noise = mx.array(rng.normal(size=w.shape[:-1] + (3,)).astype(np.float32)) / mx.sqrt(strength * size)
    return unit(mul(w / size, expo(noise)))


class AveragedBlock:
    def __init__(self, side, weights, pin, gauge=0.0, coarse=None):
        self.side, self.pin, self.gauge = side, pin, gauge
        self.beta = sum(AREAS[n] * c for n, c in weights.items())
        self.ratios = {n: c / self.beta for n, c in weights.items()}
        self.shape = (4,) + (side,) * 4 + (3,)
        corner = np.all(np.indices((side,) * 4) % 2 == 0, axis=0)
        self.corner = mx.array(corner.astype(np.float32))[..., None]
        self.inner = 1.0 - self.corner
        self.coarse = flat_links(side) if coarse is None else coarse

    def up(self, f, m):
        return mx.roll(f, -1, axis=m + 1)

    def down(self, f, m):
        return mx.roll(f, 1, axis=m + 1)

    def plaquette_force(self, u):
        back, out = u * FLIP, []
        for m in range(4):
            total = 0.0
            for n in range(4):
                if n != m:
                    ahead = self.up(u[:, n], m)
                    total = total + mul(mul(ahead, self.up(back[:, m], n)), back[:, n])
                    total = total + mul(self.down(mul(ahead * FLIP, back[:, m]), n), self.down(u[:, n], n))
            out.append(mul(total, u[:, m])[..., 1:])
        return self.ratios["plaquette"] * mx.stack(out, axis=1)

    def extra(self, u):
        w = averaged_lines(u)
        size = mx.sqrt(mx.sum(w * w, -1) + 1e-10)
        kept = log_norm(self.beta * self.pin * size) / self.beta - self.pin * mx.sum(w * self.coarse, -1)
        total = mx.sum(self.corner[None, None, ..., 0] * kept)
        for n, c in self.ratios.items():
            if n != "plaquette":
                total = total - c * mx.sum(loops(u, n))
        return total

    def force(self, u):
        zero = mx.zeros(u.shape[:-1] + (3,))
        return self.plaquette_force(u) + mx.grad(lambda z: self.extra(mul(u, expo(z))))(zero)

    def second(self, u, v):
        zero = mx.zeros(v.shape)
        _, (h,) = mx.jvp(lambda y: mx.grad(lambda z: self.extra(mul(u, expo(z))))(y), (zero,), (v,))
        return h

    def bend(self, u, v):
        d = mul(u, pure(v))
        dd = -mx.sum(v * v, -1, keepdims=True) * u
        total = 0.0
        for m in range(4):
            for n in range(m + 1, 4):
                sides = []
                for a, b in ((m, n), (n, m)):
                    p, dp, ddp = u[:, a], d[:, a], dd[:, a]
                    q, dq, ddq = self.up(u[:, b], a), self.up(d[:, b], a), self.up(dd[:, b], a)
                    sides.append((mul(p, q), mul(dp, q) + mul(p, dq), mul(ddp, q) + 2 * mul(dp, dq) + mul(p, ddq)))
                (l, dl, ddl), (r, dr, ddr) = sides
                total = total - dot(ddl, r) - 2 * dot(dl, dr) - dot(l, ddr)
        moved = mul(mul(u, pure(v)), u * FLIP)[..., 1:]
        t = sum(moved[:, m] - self.down(v[:, m], m) for m in range(4)) * self.inner
        return self.ratios["plaquette"] * total + self.gauge * dot(t, t)

    def curvature(self, u, v):
        return 0.5 * mx.grad(lambda x: mx.sum(self.bend(u, x)))(v) + self.second(u, v)

    def pull(self, u):
        return self.beta * self.pin * self.corner * mul(self.coarse * FLIP, averaged_lines(u))[..., 1:]


def settling_rate(s, u, share, span, step, key, turning=0.0, block=10):
    copies = u.shape[0]
    k0, key = mx.random.split(key)
    v = mx.random.normal((copies,) + s.shape, key=k0)
    v = v / wide(mx.sqrt(dot(v, v)))
    dt = step / s.beta

    def move(u, v, z):
        v = v - dt * (s.beta * s.curvature(u, v) + 2 * (1 - share) * v)
        d = -share * step * s.force(u) + math.sqrt(2 * share * dt) * z
        if turning:
            part = expo(-turning * d)
            v = mul(mul(part, pure(v)), part * FLIP)[..., 1:]
        return unit(mul(u, expo(d))), v
    move = mx.compile(move)
    logs = []
    for _ in range(int(span / step) // block):
        for _ in range(block):
            key, kk = mx.random.split(key)
            u, v = move(u, v, mx.random.normal(v.shape, key=kk))
            mx.eval(u, v)
        size = mx.sqrt(dot(v, v))
        w = np.array(size).astype(np.float64)
        logs.append(math.log(w.mean()))
        key, kk = mx.random.split(key)
        pick = np.searchsorted(np.cumsum(w) / w.sum(), (np.arange(copies) + float(mx.random.uniform(key=kk))) / copies)
        pick = mx.array(pick.clip(0, copies - 1).astype(np.int32))
        u, v = u[pick], v[pick] / wide(size[pick])
    return -np.array(logs) / (block * dt)


class StepLoss:
    def __init__(self, s, step):
        self.s, self.step, self.dt = s, step, step / s.beta
        self.walk = mx.compile(lambda u, z: unit(mul(u, expo(self.drift(u, z)))))
        self.back = mx.compile(self.pullback)

    def drift(self, u, z):
        return -self.step * self.s.force(u) + math.sqrt(2 * self.dt) * z

    def pullback(self, u, z, w, xi):
        after = mul(u, expo(self.drift(u, z))) * FLIP
        zero = mx.zeros(w.shape)

        def paired(y):
            moved = mul(u, expo(y))
            ahead = mul(after, mul(moved, expo(self.drift(moved, z))))[..., 1:]
            return mx.sum(w * ahead) + self.dt * mx.sum(xi * self.s.pull(moved))
        return mx.grad(paired)(zero)

    def settle(self, u, rounds, key):
        for k in mx.random.split(key, rounds):
            u = self.walk(u, mx.random.normal(u.shape[:-1] + (3,), key=k))
            mx.eval(u)
        return u

    def lift(self, u, xi, rounds, key):
        path = [u]
        keys = mx.random.split(key, rounds)
        noise = lambda k: mx.random.normal(u.shape[:-1] + (3,), key=k)
        for k in keys[:-1]:
            path.append(self.walk(path[-1], noise(k)))
            mx.eval(path[-1])
        count = xi.shape[0]
        w = mx.zeros((u.shape[0] * count,) + self.s.shape)
        many = mx.concatenate([xi] * u.shape[0])
        for here, k in zip(reversed(path), reversed(list(keys))):
            w = self.back(mx.repeat(here, count, axis=0), mx.repeat(noise(k), count, axis=0), w, many)
            mx.eval(w)
        return w.reshape((u.shape[0], count) + self.s.shape)

    def matrix(self, u, xi, rounds, key):
        k1, k2 = mx.random.split(key)
        one, two = self.lift(u, xi, rounds, k1), self.lift(u, xi, rounds, k2)
        flat = lambda f: f.reshape(f.shape[0], f.shape[1], -1)
        exact = flat(one) @ flat(two).transpose(0, 2, 1)
        above = 0.5 * (flat(one) @ flat(one).transpose(0, 2, 1) + flat(two) @ flat(two).transpose(0, 2, 1))
        return np.array(0.5 * (exact + exact.transpose(0, 2, 1))).astype(np.float64), np.array(above).astype(np.float64)
