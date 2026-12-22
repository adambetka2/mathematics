import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "python"))
from ymcore.square_gap import GROUPS, SquareGap, fields


def direct(elements, beta, h):
    n = len(elements)

    def mul(a, b):
        w = a[..., :1] * b[..., :1] - np.sum(a[..., 1:] * b[..., 1:], -1, keepdims=True)
        return np.concatenate([w, a[..., :1] * b[..., 1:] + b[..., :1] * a[..., 1:] + np.cross(a[..., 1:], b[..., 1:])], -1)

    pair = mul(elements[:, None], elements[None]).reshape(-1, 4)
    tilt = [elements @ h[a] for a in range(4)]
    s = beta * pair @ (pair * [1, -1, -1, -1]).T
    s = s.reshape(n, n, n, n) + sum(tilt[a].reshape([-1 if b == a else 1 for b in range(4)]) for a in range(4))
    w = np.exp(s - s.max())
    root = np.sqrt(w / w.sum())
    H = 4 * np.eye(n ** 4)
    index = np.arange(n ** 4).reshape((n,) * 4)
    for a in range(4):
        lines = np.moveaxis(index, a, -1).reshape(-1, n)
        v = root.reshape(-1)[lines]
        v = v / np.sqrt(np.sum(v * v, -1, keepdims=True))
        for k in range(n):
            H[lines[:, k][:, None], lines] -= v[:, k][:, None] * v
    return 1 - np.linalg.eigvalsh(H)[1]


def test_against_direct():
    rng = np.random.default_rng(5)
    two = SquareGap("Z2")
    for beta in (0.2, 0.7):
        h = np.zeros((4, 4))
        h[:, 0] = rng.uniform(-5 * beta, 5 * beta, 4)
        assert abs(two.loss(beta, h, tol=1e-6)[0] - direct(GROUPS["Z2"](), beta, h)) < 1e-5
    ring = SquareGap("U1")
    ring.__init__("U1")
    assert abs(ring.loss(0.5, fields([0] * 4, 0))[0] - (math.sqrt(1 + 3 * bessel(0, 0.5) ** 2) - 1)) < 1e-4


def bessel(k, x):
    t = np.linspace(0, math.pi, 20001)
    f = np.exp(x * np.cos(t)) * np.sin(t) ** (2 * k)
    g = f * np.cos(t)
    return np.trapezoid(g, t) / np.trapezoid(f, t)


def test_no_field():
    s = SquareGap()
    for beta in (0.3, 0.72, 1.0):
        assert abs(s.loss(beta, fields([0] * 4, 0))[0] - (math.sqrt(1 + 3 * bessel(1, beta) ** 2) - 1)) < 1e-5


def test_symmetry():
    s, h = SquareGap(), fields([1.0, 2.0, 0.5, 3.0], 1.1)
    base = s.loss(0.6, h)[0]
    assert abs(s.loss(0.6, h, seed=9)[0] - base) < 2e-5
    assert abs(s.loss(0.6, h[[1, 2, 3, 0]])[0] - base) < 2e-5


if __name__ == "__main__":
    for name, test in list(globals().items()):
        if name.startswith("test_"):
            test()
            print("ok", name, flush=True)
