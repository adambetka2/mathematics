import math

import mlx.core as mx
import numpy as np

from .colour_response import arrange

SIGNS = [(0, 0, 0, 1), (1, 1, 0, -1), (2, 2, 0, -1), (3, 3, 0, -1), (0, 1, 1, 1), (1, 0, 1, 1), (2, 3, 1, 1), (3, 2, 1, -1),
         (0, 2, 2, 1), (1, 3, 2, -1), (2, 0, 2, 1), (3, 1, 2, 1), (0, 3, 3, 1), (1, 2, 3, 1), (2, 1, 3, -1), (3, 0, 3, 1)]
TABLE = np.zeros((16, 4), np.float32)
for i, j, k, s in SIGNS:
    TABLE[4 * i + j, k] = s
TABLE = mx.array(TABLE)
FLIP = mx.array([1.0, -1.0, -1.0, -1.0])
COS = [(-1) ** k / math.factorial(2 * k) for k in range(8)]
SIN = [(-1) ** k / math.factorial(2 * k + 1) for k in range(8)]


def mul(p, q):
    z = p[..., :, None] * q[..., None, :]
    return z.reshape(z.shape[:-2] + (16,)) @ TABLE


def series(x, c):
    out = c[-1] * x + c[-2]
    for a in reversed(c[:-2]):
        out = out * x + a
    return out


def expo(v):
    r = mx.sum(v * v, -1, keepdims=True)
    return mx.concatenate([series(r, COS), series(r, SIN) * v], -1)


def pure(v):
    return mx.pad(v, [(0, 0)] * (v.ndim - 1) + [(1, 0)])


def cross(p, q):
    return mul(pure(p), pure(q))[..., 1:]


def dot(a, b):
    return mx.sum(a * b, axis=tuple(range(1, a.ndim)))


def lowest(apply, shape, rounds=200, tol=1e-3, seed=0, start=None):
    w = mx.random.normal(shape, key=mx.random.key(seed)) if start is None else start
    w = w / mx.sqrt(mx.sum(w * w))
    old = None
    for _ in range(rounds):
        g = apply(w)
        r = g - mx.sum(w * g) * w
        size = float(mx.sqrt(mx.sum(r * r)))
        if size < tol:
            break
        basis = [w, r / size]
        if old is not None:
            p = old - sum(mx.sum(old * b) * b for b in basis)
            basis.append(p / (mx.sqrt(mx.sum(p * p)) + 1e-20))
        images = [g] + [apply(b) for b in basis[1:]]
        h = np.array(mx.stack([mx.stack([mx.sum(a * b) for b in images]) for a in basis])).astype(np.float64)
        q = np.linalg.eigh(0.5 * (h + h.T))[1][:, 0]
        new = sum(float(t) * b for t, b in zip(q, basis))
        old = new - float(q[0]) * w
        w = new / mx.sqrt(mx.sum(new * new))
        mx.eval(w, old)
    return w, float(mx.sum(w * apply(w))), size


def slices(lattice, links, times):
    u = mx.array(arrange(lattice, links).astype(np.float32))
    back = u * FLIP
    for t in times:
        outer = []
        for m in range(1, 4):
            ahead = mx.roll(u[0], -1, axis=m)
            high = mul(mul(ahead, mx.roll(back[m], -1, axis=0)), back[0])
            low = mul(mx.roll(mul(ahead * FLIP, back[m]), 1, axis=0), mx.roll(u[0], 1, axis=0))
            outer.append((high + low)[t])
        yield mx.stack(outer), u[1:, t][None]


class SliceCurvature:
    def __init__(self, outer, beta, strength, kept=0.0):
        self.outer, self.beta, self.strength, self.kept = outer, beta, strength, kept
        self.shape = outer.shape[:-1] + (3,)
        self.count = math.prod(self.shape)

    def up(self, f, m):
        return mx.roll(f, -1, axis=m + 1)

    def down(self, f, m):
        return mx.roll(f, 1, axis=m + 1)

    def staples(self, u):
        back = u * FLIP
        out = []
        for m in range(3):
            total = mx.broadcast_to(self.outer[None, m], u[:, m].shape)
            for n in range(3):
                if n != m:
                    ahead = self.up(u[:, n], m)
                    total = total + mul(mul(ahead, self.up(back[:, m], n)), back[:, n])
                    total = total + mul(self.down(mul(ahead * FLIP, back[:, m]), n), self.down(u[:, n], n))
            out.append(total)
        return mx.stack(out, axis=1)

    def force(self, u):
        return mul(self.staples(u), u)[..., 1:]

    def defects(self, u):
        out = {}
        for m in range(3):
            for n in range(m + 1, 3):
                out[m, n] = 1 - mx.sum(mul(u[:, m], self.up(u[:, n], m)) * mul(u[:, n], self.up(u[:, m], n)), -1)
        return out

    def rough(self, u, cut):
        marks = [mx.zeros(u.shape[:1] + u.shape[2:-1]) for _ in range(3)]
        for (m, n), s in self.defects(u).items():
            b = (s > cut).astype(mx.float32)
            marks[m] = mx.maximum(marks[m], mx.maximum(b, self.down(b, n)))
            marks[n] = mx.maximum(marks[n], mx.maximum(b, self.down(b, m)))
        pull = mul(mx.broadcast_to(self.outer[None], u.shape), u)[..., 0]
        weak = (2 - pull > 1.5 * cut).astype(mx.float32)
        return mx.maximum(mx.stack(marks, axis=1), weak)[..., None]

    def bend(self, u, v):
        d = mul(u, pure(v))
        size = mx.sum(v * v, -1, keepdims=True)
        dd = -size * u
        total = dot(size, mul(mx.broadcast_to(self.outer[None], u.shape), u)[..., :1])
        for m in range(3):
            for n in range(m + 1, 3):
                sides = []
                for a, b in ((m, n), (n, m)):
                    p, dp, ddp = u[:, a], d[:, a], dd[:, a]
                    q, dq, ddq = self.up(u[:, b], a), self.up(d[:, b], a), self.up(dd[:, b], a)
                    sides.append((mul(p, q), mul(dp, q) + mul(p, dq), mul(ddp, q) + 2 * mul(dp, dq) + mul(p, ddq)))
                (l, dl, ddl), (r, dr, ddr) = sides
                total = total - dot(ddl, r) - 2 * dot(dl, dr) - dot(l, ddr)
        return total

    def tilt(self, u, v):
        return mx.grad(lambda y: mx.sum(self.bend(mul(u, expo(y)), v)))(mx.zeros(v.shape))

    def turn(self, u, v):
        return mx.grad(lambda x: mx.sum(self.bend(u, x)))(v)

    def main(self, u, small=0.02):
        f = self.force(u)
        ahead, behind = mul(u, expo(small * f)), mul(u, expo(-small * f))
        c = self.strength
        return lambda v: self.bend(u, v) - c * (self.bend(ahead, v) - self.bend(behind, v)) / (2 * small)

    def rest(self, u, v, w, z, eps=0.05):
        many = w.shape[:-1]
        ub, vb = mx.broadcast_to(u, many + (4,)), mx.broadcast_to(v, w.shape)
        c = self.strength
        g = 0.25 * c * (self.tilt(ub, vb + w) - self.tilt(ub, vb - w))
        h = c * (self.turn(mul(ub, expo(eps * w)), vb) - self.turn(mul(ub, expo(-eps * w)), vb)) / (4 * eps)
        spread = c * dot(z, self.tilt(mul(ub, expo(eps * z)), vb) - self.tilt(mul(ub, expo(-eps * z)), vb)) / (2 * eps)
        return spread + dot(2.0 * cross(w, vb), g) - 0.5 / (1 - self.kept) * (dot(g, g) + dot(g, h))

    def probes(self, key, batch):
        k1, k2 = mx.random.split(key)
        shape = (batch,) + self.shape
        return 2.0 * mx.random.bernoulli(0.5, shape, key=k1).astype(mx.float32) - 1.0, mx.random.normal(shape, key=k2)

    def plain(self, u, wall=None, **kw):
        form = lambda v: mx.sum(self.bend(u, v)) + (0 if wall is None else mx.sum(wall * v * v))
        v, low, left = lowest(mx.compile(lambda v: 0.5 * mx.grad(form)(v)), (1,) + self.shape, **kw)
        return 2 + self.beta * low

    def corrected(self, u, wall=None, probes=64, batch=16, seed=3, **kw):
        body = self.main(u)
        form = lambda v: mx.sum(body(v)) + (0 if wall is None else mx.sum(wall * v * v))
        v, low, left = lowest(mx.compile(lambda v: 0.5 * mx.grad(form)(v)), (1,) + self.shape, **kw)
        v = v * math.sqrt(self.count)
        f = mx.compile(lambda w, z: self.rest(u, v, w, z))
        rows = np.concatenate([np.array(f(*self.probes(k, batch))) for k in mx.random.split(mx.random.key(seed), probes // batch)]) / self.count
        return 2 - 2 * self.kept + self.beta * low + rows.mean(), rows.std() / math.sqrt(len(rows)), low
