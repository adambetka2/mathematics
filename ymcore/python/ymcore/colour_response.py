import itertools
import math

import mlx.core as mx
import numpy as np

from . import Lattice4D

PER_DOUBLING = 4 * math.log(2) / math.pi ** 2


def quaternion_product(p, q):
    a, b = p[..., :1], p[..., 1:]
    c, d = q[..., :1], q[..., 1:]
    return np.concatenate([a * c - np.sum(b * d, -1, keepdims=True), a * d + c * b + np.cross(b, d)], -1)


def mean_plaquette(u):
    flip = np.array([1.0, -1.0, -1.0, -1.0])
    total = 0.0
    for m, n in itertools.combinations(range(4), 2):
        left = quaternion_product(u[m], np.roll(u[n], -1, axis=m))
        right = quaternion_product(u[n], np.roll(u[m], -1, axis=n))
        total += np.mean(quaternion_product(left, right * flip)[..., 0])
    return total / 6


def arrange(lattice, links):
    shape = lattice.L
    target = lattice.su2_observables(links, with_correlators=False)["avg_plaq"]
    found = []
    for site_first in (True, False):
        u = links.reshape((lattice.V, 4, 4)).transpose(1, 0, 2) if site_first else links.reshape((4, lattice.V, 4))
        for reverse in (False, True):
            if reverse:
                v = u.reshape((4,) + shape[::-1] + (4,)).transpose(0, 4, 3, 2, 1, 5)
            else:
                v = u.reshape((4,) + shape + (4,))
            if abs(mean_plaquette(v) - target) < 1e-9:
                found.append(v)
    if not found:
        raise RuntimeError("link layout not recognised")
    return found[0]


def adjoint(u):
    w, x, y, z = (u[..., i] for i in range(4))
    rows = [
        [w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
        [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
        [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z],
    ]
    return np.stack([np.stack(r, -1) for r in rows], -2)


def generator(axis):
    zero = mx.zeros_like(axis[..., 0])
    x, y, z = axis[..., 0], axis[..., 1], axis[..., 2]
    return mx.stack([mx.stack([zero, -z, y], -1), mx.stack([z, zero, -x], -1), mx.stack([-y, x, zero], -1)], -2)


class ColourWaves:
    def __init__(self, transport):
        self.shape = transport.shape[1:5]
        self.volume = int(np.prod(self.shape))
        self.links = [mx.array(transport[m].astype(np.float32)) for m in range(4)]
        self.back = [mx.roll(mx.swapaxes(r, -1, -2), 1, axis=m) for m, r in enumerate(self.links)]
        mx.eval(self.links, self.back)
        self.apply = mx.compile(self.laplacian)

    @classmethod
    def from_links(cls, lattice, links):
        return cls(adjoint(arrange(lattice, links)))

    @classmethod
    def flat(cls, side):
        eye = np.broadcast_to(np.eye(3), (4,) + (side,) * 4 + (3, 3))
        return cls(eye)

    def laplacian(self, v):
        out = 8.0 * v
        for m in range(4):
            out = out - self.links[m] @ mx.roll(v, -1, axis=m) - self.back[m] @ mx.roll(v, 1, axis=m)
        return out

    def solve(self, source, mass_sq, tol=2e-6, limit=4000):
        axes = (0, 1, 2, 3, 4)
        x = mx.zeros_like(source)
        r = source
        p = r
        rr = mx.sum(r * r, axis=axes, keepdims=True)
        goal = tol * tol * rr
        for k in range(limit):
            q = self.apply(p) + mass_sq * p
            step = rr / mx.maximum(mx.sum(p * q, axis=axes, keepdims=True), 1e-30)
            x = x + step * p
            r = r - step * q
            new = mx.sum(r * r, axis=axes, keepdims=True)
            p = r + (new / mx.maximum(rr, 1e-30)) * p
            rr = new
            if k % 10 == 9:
                mx.eval(x, r, p, rr)
                if bool(mx.all(rr <= goal)):
                    return x
        raise RuntimeError("solver did not converge")

    def soft_axis(self, count=4, rounds=12, seed=0):
        key = mx.random.key(seed)
        v = mx.random.normal(self.shape + (3, count), key=key)
        values = None
        for _ in range(rounds):
            v = self.solve(v, 1e-2, tol=1e-4)
            flat = np.array(v).reshape(-1, count).astype(np.float64)
            q, _ = np.linalg.qr(flat)
            v = mx.array(q.astype(np.float32).reshape(self.shape + (3, count)))
            h = np.array(mx.tensordot(v, self.apply(v), axes=[[0, 1, 2, 3, 4], [0, 1, 2, 3, 4]])).astype(np.float64)
            values, mix = np.linalg.eigh(0.5 * (h + h.T))
            v = v @ mx.array(mix.astype(np.float32))
        axis = v[..., 0] * math.sqrt(self.volume)
        mx.eval(axis)
        return axis, float(values[0])

    def alignment(self, axis, masses, noises=16, seed=1):
        turn = generator(axis)
        key = mx.random.key(seed)
        eta = 1.0 - 2.0 * mx.random.bernoulli(0.5, self.shape + (3, noises), key=key).astype(mx.float32)
        left = mx.swapaxes(turn, -1, -2) @ eta
        out = []
        for mass in masses:
            first = self.solve(eta, mass * mass)
            second = self.solve(turn @ first, mass * mass)
            value = -mx.sum(left * second, axis=(0, 1, 2, 3, 4)) / (2 * self.volume)
            out.append(np.array(value).astype(np.float64))
        return np.array(out)


def steady_response(side, masses, wave=0):
    k = 2 - 2 * np.cos(2 * np.pi * np.arange(side) / side)
    lap = k[:, None, None, None] + k[None, :, None, None] + k[None, None, :, None] + k[None, None, None, :]
    out = []
    for mass in masses:
        g = mx.array((1.0 / (lap + mass * mass)).astype(np.float32))
        space = mx.real(mx.fft.ifftn(g, axes=(0, 1, 2, 3)))
        phase = mx.cos(2 * math.pi * wave * mx.arange(side) / side)
        out.append(float(mx.sum(space * space * phase)))
    return np.array(out)


def thermal_links(side, beta, configs, warm=300, gap=40, seed=11):
    lattice = Lattice4D(side)
    links = lattice.su2_cold() if beta > 2.2 else lattice.su2_hot(seed)
    lattice.su2_heatbath(links, beta, n_hb=warm, n_or=3, seed=seed, use_metal=True)
    for c in range(configs):
        lattice.su2_heatbath(links, beta, n_hb=gap, n_or=3, seed=seed + 1 + c, use_metal=True)
        yield lattice, links


def abelian_links(side, beta, configs, warm=1500, gap=200, seed=11):
    lattice = Lattice4D(side)
    angles = lattice.u1_cold()
    lattice.u1_metropolis(angles, beta, n_sweeps=warm, n_or=2, seed=seed)
    for c in range(configs):
        lattice.u1_metropolis(angles, beta, n_sweeps=gap, n_or=2, seed=seed + 1 + c)
        links = np.zeros((lattice.E, 4))
        links[:, 0], links[:, 3] = np.cos(angles), np.sin(angles)
        yield lattice, links


def smooth(lattice, links, width, alpha=0.3):
    steps = int(round(6 * width * width / (2 * alpha)))
    return lattice.su2_ape_smear(links, n_steps=steps, alpha=alpha) if steps else links
