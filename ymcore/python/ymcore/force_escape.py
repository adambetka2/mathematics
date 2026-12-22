import mlx.core as mx

from .slice_curvature import FLIP, SliceCurvature, expo, mul


def cube(f, width=2):
    for axis in range(1, 4):
        f = sum(mx.roll(f, -k, axis=axis) for k in range(width))
    return f


def inner(a, b):
    return mx.sum(a * b, -1)


class ForceEscape(SliceCurvature):
    def __init__(self, outer, beta, share=0.8, start=1.4, spread=3.0, turn=1.0, steep=0.4, width=2,
                 flip=1.5, sharp=0.4, size=0.9):
        super().__init__(outer, beta, 0.0)
        self.share, self.start, self.spread = share, start, spread
        self.turning, self.steep, self.width = turn, steep, width
        self.flip, self.sharp, self.size = flip, sharp, size
        self.level = 45.0 * width ** 3

    def pieces(self, u):
        back = u * FLIP
        slopes, along = {}, []
        for m in range(3):
            total = mx.broadcast_to(self.outer[None, m], u[:, m].shape)
            for n in range(3):
                if n != m:
                    ahead = self.up(u[:, n], m)
                    high = mul(mul(ahead, self.up(back[:, m], n)), back[:, n])
                    low = mul(self.down(mul(ahead * FLIP, back[:, m]), n), self.down(u[:, n], n))
                    slopes[m, n, 0], slopes[m, n, 1] = mul(high, u[:, m]), mul(low, u[:, m])
                    total = total + high + low
            along.append(mul(total, u[:, m]))
        q = mx.stack(along, axis=1)
        return q[..., 0], q[..., 1:], slopes

    def local(self, u):
        along, f, _ = self.pieces(u)
        return along, f, inner(f, f)

    def heat(self, u):
        along, _, square = self.local(u)
        return 1 + cube(mx.sum(self.beta * square - 3 * along, axis=1), self.width) / self.level

    def cube_gate(self, x):
        r = mx.maximum(x - self.start, 0.0)
        return 0.5 * r * r / (r * r + self.spread ** 2)

    def link_gate(self, along):
        k = self.steep * self.beta
        gate = 1 / (1 + mx.exp(mx.clip(k * (along - self.turning), -40, 40)))
        return self.size * gate, -self.size * k * gate * (1 - gate)

    def flip_gate(self, s):
        k = self.sharp * self.beta
        gate = 1 / (1 + mx.exp(mx.clip(k * (self.flip - s), -40, 40)))
        return self.size * gate, self.size * k * gate * (1 - gate)

    def slip(self, u, z, eps=0.02):
        _, f, _ = self.local(u)
        ahead = self.cube_gate(self.heat(mul(u, expo(eps * z))))
        behind = self.cube_gate(self.heat(mul(u, expo(-eps * z))))
        near = cube(mx.sum(inner(z, f), axis=1), self.width)
        return -self.beta * (ahead - behind) / (2 * eps) * near

    def gain(self, u, z):
        b = self.beta
        along, f, slopes = self.pieces(u)
        square = inner(f, f)
        c = self.cube_gate(1 + cube(mx.sum(b * square - 3 * along, axis=1), self.width) / self.level)
        whole = c * (1 - c) * b * b * cube(mx.sum(square, axis=1), self.width) - 3 * c * b * cube(mx.sum(along, axis=1), self.width)
        slip = mx.mean(self.slip(mx.broadcast_to(u, z.shape[:-1] + (4,)), z), axis=0, keepdims=True)
        t, dt = self.link_gate(along)
        out = (whole + slip)[:, None] - 3 * t * b * along + b * dt * square + b * b * square * (t * (1 - t) - 2 * t * c[:, None])
        gates, works, sizes = {}, {}, {}
        for m in range(3):
            for n in range(m + 1, 3):
                s = 1 - slopes[m, n, 0][..., 0]
                work = (inner(f[:, m], slopes[m, n, 0][..., 1:]) + self.up(inner(f[:, m], slopes[m, n, 1][..., 1:]), n)
                        + inner(f[:, n], slopes[n, m, 0][..., 1:]) + self.up(inner(f[:, n], slopes[n, m, 1][..., 1:]), m))
                p, dp = self.flip_gate(s)
                length = 4 * s * (2 - s)
                alone = b * b * (p * work * (1 - 2 * c) - p * p * length) - b * (12 * p * (1 - s) + dp * length)
                gates[m, n], works[m, n] = p, alone
        rows = []
        for m in range(3):
            parts, total = [], out[:, m]
            for n in range(3):
                if n == m:
                    continue
                key = (min(m, n), max(m, n))
                for side in (0, 1):
                    g, w = gates[key], works[key]
                    if side:
                        g, w = self.down(g, n), self.down(w, n)
                    d = slopes[m, n, side][..., 1:]
                    total = total + w - 2 * b * b * t[:, m] * g * inner(f[:, m], d)
                    parts.append(g[..., None] * d)
            both = sum(parts)
            total = total - b * b * (inner(both, both) - sum(inner(x, x) for x in parts))
            rows.append(total)
        return mx.stack(rows, axis=1)

    def total(self, u, v, z):
        return (2 * (1 - self.share) * mx.sum(v * v) + self.beta * mx.sum(self.bend(u, v))
                + self.share * mx.sum(self.gain(u, z)[..., None] * v * v))

    def signs(self, key, count):
        return 2.0 * mx.random.bernoulli(0.5, (count,) + self.shape, key=key).astype(mx.float32) - 1.0
