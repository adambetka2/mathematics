import ctypes
import pathlib
import subprocess

import numpy as np
from scipy.special import iv

from ._lib import _c_f64p, _c_i32p, get_lib

CHORDS = 24
GROUPS = ("SU(2)", "U(1)", "Z2")
_c_i64p = ctypes.POINTER(ctypes.c_int64)
_LIB = None


def load():
    global _LIB
    if _LIB is None:
        get_lib()
        root = pathlib.Path(__file__).resolve().parents[2]
        path = root / "build" / "libymsurface.dylib"
        if not path.exists():
            subprocess.check_call(["make", "-C", str(root), "-f", "surface.mk"])
        _LIB = ctypes.CDLL(str(path))
        _LIB.ym_surface_create.argtypes = [ctypes.c_int]
        _LIB.ym_surface_create.restype = ctypes.c_void_p
        _LIB.ym_surface_destroy.argtypes = [ctypes.c_void_p]
        _LIB.ym_surface_destroy.restype = None
        _LIB.ym_surface_sizes.argtypes = [ctypes.c_void_p, _c_i64p]
        _LIB.ym_surface_sizes.restype = None
        _LIB.ym_surface_read.argtypes = [ctypes.c_void_p, _c_i32p, _c_i32p, _c_i32p, _c_i32p, _c_f64p, _c_f64p]
        _LIB.ym_surface_read.restype = None
        _LIB.ym_surface_overlap.argtypes = [ctypes.c_void_p, ctypes.c_int, _c_i64p]
        _LIB.ym_surface_overlap.restype = ctypes.c_int
    return _LIB


def character_sizes(group, beta):
    if group == "SU(2)":
        return iv(2, beta) / iv(1, beta), 3 * iv(3, beta) / iv(1, beta)
    if group == "U(1)":
        return iv(1, beta) / iv(0, beta), iv(2, beta) / iv(0, beta)
    return np.tanh(beta), 0.0


class SurfaceGas:
    def __init__(self, max_area, metal=True):
        lib = load()
        self.max_area = max_area
        self.handle = lib.ym_surface_create(max_area)
        sizes = np.zeros(4, np.int64)
        lib.ym_surface_sizes(self.handle, sizes.ctypes.data_as(_c_i64p))
        self.classes, self.surfaces, self.split, self.capped = (int(v) for v in sizes)
        n = self.classes
        self.area, self.chords, self.folds, self.orbit = (np.zeros(n, np.int32) for _ in range(4))
        self.su2, self.u1 = (np.zeros((n, CHORDS + 1)) for _ in range(2))
        lib.ym_surface_read(
            self.handle,
            *(a.ctypes.data_as(_c_i32p) for a in (self.area, self.chords, self.folds, self.orbit)),
            *(a.ctypes.data_as(_c_f64p) for a in (self.su2, self.u1)),
        )
        self.overlap = self.count(metal)
        self.exclusion = self.overlap - np.eye(n)

    def __del__(self):
        if getattr(self, "handle", None):
            load().ym_surface_destroy(self.handle)
            self.handle = None

    def count(self, metal):
        out = np.zeros((self.classes, self.classes), np.int64)
        code = load().ym_surface_overlap(self.handle, int(metal), out.ctypes.data_as(_c_i64p))
        if code < 0:
            raise RuntimeError("Metal overlap count failed")
        return out

    def per_site(self):
        return {int(a): int(self.orbit[self.area == a].sum()) for a in np.unique(self.area)}

    def weights(self, group, beta):
        u, s = character_sizes(group, beta)
        if group == "Z2":
            return u ** self.area
        k = np.arange(CHORDS + 1)
        if group == "U(1)":
            return u ** self.area * (self.u1 @ s ** k) * (1 + s ** 2 * self.folds)
        rest = np.maximum(self.chords[:, None] - k, 0)
        return u ** self.area * np.sum(self.su2 * s ** k * (1 - s) ** rest, axis=1) * (1 + s ** 2 / 3 * self.folds)

    def settle(self, z, top=None):
        keep = self.area <= (top or self.max_area)
        z, m = z[keep], self.exclusion[np.ix_(keep, keep)]
        r = np.zeros(len(z))
        for _ in range(4000):
            new = z * np.exp(np.clip(-m @ np.log1p(r), -700, 40))
            if np.max(np.abs(new)) > 50 or np.min(new) <= -0.999:
                return None, np.inf
            step = np.max(np.abs(new - r))
            r = 0.5 * (r + new)
            if step < 1e-12:
                break
        else:
            return None, np.inf
        pull = np.abs(m * (r / (1 + r)))
        v = np.ones(len(z))
        rate = 0.0
        for _ in range(400):
            w = pull @ v
            last, rate = rate, np.max(w)
            if rate == 0 or abs(rate - last) < 1e-10 * rate:
                break
            v = w / rate
        return r, float(rate)

    def limit(self, group, signed=True, top=None, high=6.0):
        def good(beta):
            z = self.weights(group, beta)
            return self.settle(z if signed else -np.abs(z), top)[1] < 1

        low = 0.05
        if good(high):
            return high
        for _ in range(36):
            mid = 0.5 * (low + high)
            low, high = (mid, high) if good(mid) else (low, mid)
        return low
