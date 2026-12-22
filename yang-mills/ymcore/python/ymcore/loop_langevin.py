import ctypes
import math
import pathlib
import subprocess

import numpy as np

TERMS = ("plaquette", "rectangle", "chair", "twist", "adjoint", "square")
CASIMIR = np.array([12.0, 18.0, 18.0, 18.0, 32.0, 24.0])
SPREAD = np.array([1.0, 2.0, 8.0, 8.0 / 3.0, 1.0, 1.0])
_f = ctypes.POINTER(ctypes.c_float)
_LIB = None


def load():
    global _LIB
    if _LIB is None:
        root = pathlib.Path(__file__).resolve().parents[2]
        path = root / "build" / "libymloops.dylib"
        if not path.exists():
            subprocess.check_call(["make", "-C", str(root), "-f", "loops.mk"])
        lib = ctypes.CDLL(str(path))
        h, i, f, u = ctypes.c_void_p, ctypes.c_int, ctypes.c_float, ctypes.c_uint32
        lib.ym_loops_create.argtypes, lib.ym_loops_create.restype = [ctypes.POINTER(ctypes.c_int32), i, i, i], h
        lib.ym_loops_destroy.argtypes, lib.ym_loops_destroy.restype = [h], None
        lib.ym_loops_links.argtypes, lib.ym_loops_links.restype = [h], _f
        lib.ym_loops_speed.argtypes, lib.ym_loops_speed.restype = [h], _f
        lib.ym_loops_corner.argtypes, lib.ym_loops_corner.restype = [h], ctypes.POINTER(ctypes.c_int8)
        lib.ym_loops_blocks.argtypes, lib.ym_loops_blocks.restype = [h], _f
        lib.ym_loops_run.argtypes, lib.ym_loops_run.restype = [h, _f, f, i, f, f, f, i, u], i
        lib.ym_loops_force.argtypes, lib.ym_loops_force.restype = [h, _f, f, i, f, _f], i
        lib.ym_loops_measure.argtypes, lib.ym_loops_measure.restype = [h, _f], i
        lib.ym_loops_smear.argtypes, lib.ym_loops_smear.restype = [h, i, f, _f], i
        _LIB = lib
    return _LIB


def mul(x, y):
    a, b, c, d = x[..., :1], x[..., 1:], y[..., :1], y[..., 1:]
    return np.concatenate([a * c - np.sum(b * d, -1, keepdims=True), a * d + c * b + np.cross(b, d)], -1)


def inv(x):
    return x * np.array([1, -1, -1, -1], x.dtype)


def expo(v):
    r = np.sqrt(np.sum(v * v, -1, keepdims=True))
    return np.concatenate([np.cos(r), np.sinc(r / np.pi) * v], -1)


def unit(x):
    return x / np.sqrt(np.sum(x * x, -1, keepdims=True))


class LoopLangevin:
    def __init__(self, side, groups=1, copies=1, abelian=False):
        self.side = (side,) * 4 if np.isscalar(side) else tuple(side)
        self.sites = int(np.prod(self.side))
        self.groups, self.copies, self.abelian = groups, copies, abelian
        dims = (ctypes.c_int32 * 4)(*self.side)
        self.handle = load().ym_loops_create(dims, groups, copies, int(abelian))
        if not self.handle:
            raise RuntimeError("Metal engine could not start")
        self.count = groups * copies * self.sites * 4

    def __del__(self):
        if getattr(self, "handle", None):
            load().ym_loops_destroy(self.handle)
            self.handle = None

    @property
    def links(self):
        view = np.ctypeslib.as_array(load().ym_loops_links(self.handle), (self.count * 4,))
        return view.reshape(self.groups, self.copies, self.sites, 4, 4)

    @property
    def blocks(self):
        view = np.ctypeslib.as_array(load().ym_loops_blocks(self.handle), (self.count // 4,))
        return view.reshape(self.groups, self.copies, self.sites // 16, 4, 4)

    @property
    def speed(self):
        return np.ctypeslib.as_array(load().ym_loops_speed(self.handle), (self.sites * 4,)).reshape(self.sites, 4)

    @property
    def fixed_sites(self):
        return np.ctypeslib.as_array(load().ym_loops_corner(self.handle), (self.sites,))

    def random(self, rng, shape):
        if self.abelian:
            t = rng.uniform(-math.pi, math.pi, shape)
            z = np.zeros_like(t)
            return np.stack([np.cos(t), z, z, np.sin(t)], -1).astype(np.float32)
        return unit(rng.normal(size=shape + (4,))).astype(np.float32)

    def _coef(self, coef):
        full = np.zeros(6, np.float32)
        full[: len(np.atleast_1d(coef))] = coef
        return full.ctypes.data_as(_f), full

    def run(self, steps, coef, dt, seed, pin=0.0, smears=0, alpha=0.0, align=0.1):
        ptr, keep = self._coef(coef)
        if load().ym_loops_run(self.handle, ptr, pin, smears, alpha, dt, align, int(steps), seed & 0xFFFFFFFF):
            raise RuntimeError("Metal run failed")

    def force(self, coef, pin=0.0, smears=0, alpha=0.0):
        ptr, keep = self._coef(coef)
        out = np.empty((self.groups, self.copies, self.sites, 4, 4), np.float32)
        if load().ym_loops_force(self.handle, ptr, pin, smears, alpha, out.ctypes.data_as(_f)):
            raise RuntimeError("Metal force failed")
        return out[..., :3]

    def smeared(self, smears, alpha):
        out = np.empty((self.groups, self.copies, self.sites, 4, 4), np.float32)
        if load().ym_loops_smear(self.handle, smears, alpha, out.ctypes.data_as(_f)):
            raise RuntimeError("Metal smearing failed")
        return out

    def blocked(self, smears, alpha):
        w = self.smeared(smears, alpha).reshape((self.groups, self.copies) + self.side + (4, 4)).astype(np.float64)
        even = (slice(None), slice(None)) + (slice(None, None, 2),) * 4
        out = []
        for m in range(4):
            far = np.roll(w[..., m, :], -1, axis=2 + m)[even]
            out.append(mul(w[..., m, :][even], far))
        return unit(np.stack(out, -2)).reshape(self.groups, self.copies, -1, 4, 4).astype(np.float32)

    def loops(self):
        out = np.empty((6, self.groups, self.copies, self.sites, 4, 4), np.float32)
        if load().ym_loops_measure(self.handle, out.ctypes.data_as(_f)):
            raise RuntimeError("Metal measurement failed")
        return out

    def couplings(self):
        out = self.loops().astype(np.float64)
        value = out[..., 3].sum((-1, -2))
        grad = out[..., :3]
        if self.abelian:
            grad = grad[..., 2:]
        gram = np.einsum("agcsmx,bgcsmx->gcab", grad, grad)
        right = CASIMIR[:, None, None] * value
        if self.abelian:
            right = right / 3
            right[4] = 16 * (value[4] - 6 * self.sites)
        return gram, np.moveaxis(right, 0, -1), value


def solve(gram, right, blocks=8):
    n = len(gram)
    full = np.linalg.solve(gram.mean(0), right.mean(0))
    size = max(1, n // blocks)
    parts = []
    for b in range(n // size):
        keep = np.ones(n, bool)
        keep[b * size:(b + 1) * size] = False
        parts.append(np.linalg.solve(gram[keep].mean(0), right[keep].mean(0)))
    parts = np.array(parts)
    return full, np.sqrt((len(parts) - 1) / len(parts) * np.sum((parts - parts.mean(0)) ** 2, 0))
