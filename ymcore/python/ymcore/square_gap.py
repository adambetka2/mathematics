import ctypes
import itertools
import math
import pathlib
import subprocess

import numpy as np

_f = ctypes.POINTER(ctypes.c_float)
_LIB = None


def load():
    global _LIB
    if _LIB is None:
        root = pathlib.Path(__file__).resolve().parents[2]
        path = root / "build" / "libymsquare.dylib"
        if not path.exists():
            subprocess.check_call(["make", "-C", str(root), "-f", "square.mk"])
        lib = ctypes.CDLL(str(path))
        h, i, d = ctypes.c_void_p, ctypes.c_int32, ctypes.POINTER(ctypes.c_double)
        lib.ym_square_create.argtypes, lib.ym_square_create.restype = [i, _f], h
        lib.ym_square_destroy.argtypes, lib.ym_square_destroy.restype = [h], None
        lib.ym_square_solve.argtypes = [h, ctypes.c_float, _f, _f, i, ctypes.c_double, ctypes.c_uint32, d]
        lib.ym_square_solve.restype = i
        _LIB = lib
    return _LIB


def tetrahedral():
    axes = [s * v for v in np.eye(4) for s in (1.0, -1.0)]
    return np.array(axes + [np.array(s) / 2 for s in itertools.product((1.0, -1.0), repeat=4)])


def octahedral():
    out = list(tetrahedral())
    for i, j in itertools.combinations(range(4), 2):
        for s, t in itertools.product((0.5 ** 0.5, -(0.5 ** 0.5)), repeat=2):
            v = np.zeros(4)
            v[i], v[j] = s, t
            out.append(v)
    return np.array(out)


def icosahedral():
    out, golden = list(tetrahedral()), (1 + 5 ** 0.5) / 2
    for p in itertools.permutations(range(4)):
        if sum(p[i] > p[j] for i, j in itertools.combinations(range(4), 2)) % 2 == 0:
            for s in itertools.product((0.5, -0.5), repeat=3):
                v = np.zeros(4)
                v[p[0]], v[p[1]], v[p[2]] = s[0] * golden, s[1], s[2] / golden
                out.append(v)
    return np.array(out)


def circle(n):
    t = 2 * math.pi * np.arange(n) / n
    return np.stack([np.cos(t), np.sin(t), 0 * t, 0 * t], -1)


GROUPS = {"SU2": octahedral, "SU2 fine": icosahedral, "U1": lambda: circle(40), "Z2": lambda: circle(2)}


def fields(sizes, angle):
    out = np.zeros((4, 4))
    out[:, 0] = sizes
    out[3] = [sizes[3] * math.cos(angle), sizes[3] * math.sin(angle), 0, 0]
    return out


class SquareGap:
    def __init__(self, group="SU2"):
        self.group = group
        self.elements = np.ascontiguousarray(GROUPS[group](), np.float32)
        self.lib = load()
        self.handle = self.lib.ym_square_create(len(self.elements), self.elements.ctypes.data_as(_f))
        if not self.handle:
            raise RuntimeError("no Metal device or not enough memory")

    def __del__(self):
        if getattr(self, "handle", None):
            self.lib.ym_square_destroy(self.handle)
            self.handle = None

    def loss(self, beta, h, steps=200, tol=2e-4, seed=1):
        h = np.ascontiguousarray(h, np.float32)
        mix = np.random.default_rng(seed).normal(size=(4, 4)).astype(np.float32)
        out = np.zeros(3)
        code = self.lib.ym_square_solve(self.handle, beta, h.ctypes.data_as(_f), mix.ctypes.data_as(_f), steps, tol, seed,
                                        out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
        if code:
            raise RuntimeError("the Metal run failed")
        return out[0], out[1], int(out[2])
