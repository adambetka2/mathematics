import argparse
import functools
import itertools
import math

import numpy as np

SHIFTS = [np.array(l) for l in itertools.product(range(2), repeat=4)]
CELL = SHIFTS


def wilson(p):
    d = np.exp(1j * p) - 1
    out = np.zeros((4, 4), complex)
    for m in range(4):
        for n in range(m + 1, 4):
            row = np.zeros(4, complex)
            row[n], row[m] = d[m], -d[n]
            out += np.outer(row.conj(), row)
    return out


def lines(kind, p):
    out = np.zeros((4, 4), complex)
    for m in range(4):
        double = 1 + np.exp(1j * p[m])
        if kind == "straight":
            out[m, m] = double
            continue
        others = [n for n in range(4) if n != m]
        for y in itertools.product(range(2), repeat=3):
            here = np.zeros(4)
            for n, c in zip(others, y):
                if c:
                    out[m, n] += np.exp(1j * here @ p) * (1 - np.exp(2j * p[m])) / 8
                    here[n] += 1
            out[m, m] += np.exp(1j * here @ p) * double / 8
    return out


def across(p):
    d = np.exp(1j * p) - 1
    n = (abs(d) ** 2).sum()
    return np.eye(4) - np.outer(d, d.conj()) / n if n > 1e-12 else np.eye(4)


class Chain:
    def __init__(self, kind, pin, gauge):
        self.kind, self.pin, self.gauge = kind, pin, gauge
        self.form = functools.lru_cache(maxsize=None)(self.form)
        self.magnified = functools.lru_cache(maxsize=None)(self.magnified)

    def magnified(self, steps, k):
        if steps == 0:
            return across(np.array(k)).astype(complex)
        ps, q, b = self.pieces(steps - 1, k)
        lift = self.pin * np.linalg.pinv(q + self.pin * b.conj().T @ b, rcond=1e-10, hermitian=True) @ b.conj().T
        m = np.zeros((64, 64), complex)
        for i, p in enumerate(ps):
            m[4 * i:4 * i + 4, 4 * i:4 * i + 4] = self.magnified(steps - 1, tuple(np.round(p, 12)))
        out = lift.conj().T @ m @ lift
        return 0.5 * (out + out.conj().T)

    def pieces(self, level, k):
        ps = [(np.array(k) + 2 * math.pi * l) / 2 for l in SHIFTS]
        q = np.zeros((64, 64), complex)
        b = np.zeros((4, 64), complex)
        for i, p in enumerate(ps):
            q[4 * i:4 * i + 4, 4 * i:4 * i + 4] = self.form(level, tuple(np.round(p, 12)))
            b[:, 4 * i:4 * i + 4] = lines(self.kind, p) / 4
        return ps, q, b

    def form(self, level, k):
        if level == 0:
            return wilson(np.array(k))
        _, q, b = self.pieces(level - 1, k)
        h = q + self.pin * b.conj().T @ b
        back = np.linalg.pinv(h, rcond=1e-10, hermitian=True)
        out = self.pin * np.eye(4) - self.pin ** 2 * b @ back @ b.conj().T
        return 0.5 * (out + out.conj().T)

    def stiffness(self, level, k):
        ps, q, b = self.pieces(level, k)
        t = np.zeros((16, 64), complex)
        for r, x in enumerate(CELL):
            if x.any():
                for i, p in enumerate(ps):
                    t[r, 4 * i:4 * i + 4] = np.exp(1j * x @ p) * (1 - np.exp(-1j * p)) / 4
        h = q + self.pin * b.conj().T @ b + self.gauge * t.conj().T @ t
        return np.linalg.eigvalsh(h)[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--levels", type=int, default=3)
    ap.add_argument("--pins", type=float, nargs="+", default=[12.0, 4.0])
    ap.add_argument("--gauge", type=float, default=2.0)
    a = ap.parse_args()
    rng = np.random.default_rng(0)
    corners = [math.pi * np.array(c) for c in ((0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1))]
    print("repeated blocking at very large beta, everything in units of the starting beta")
    print("stiffness: how firmly the fine links are held at that step; strength: mean force constant of the action entering that step")
    for kind in ("straight", "averaged"):
        for pin in a.pins:
            chain = Chain(kind, pin, a.gauge)
            for level in range(a.levels):
                points = corners + [rng.uniform(-math.pi, math.pi, 4) for _ in range(12 if level < 2 else 1)]
                low = min(chain.stiffness(level, tuple(k)) for k in points)
                spots = [rng.uniform(-math.pi, math.pi, 4) for _ in range(40 if level < 2 else 6)]
                strength = np.mean([np.trace(chain.form(level, tuple(np.round(k, 12)))).real / 4 for k in spots])
                small = np.array([0.05, 0.0, 0.0, 0.0])
                long = chain.form(level, tuple(small))[1, 1].real / (2 - 2 * math.cos(0.05))
                spots = [np.array([0.02, 0.01, 0.0, 0.0])] + corners[1:] + [rng.uniform(-math.pi, math.pi, 4) for _ in range((200, 20, 2)[min(level, 2)])]
                loss = max(np.linalg.eigvalsh(chain.magnified(level + 1, tuple(np.round(k, 12))))[-1] for k in spots)
                print(f"  {kind:8s} pin {pin:4.0f} step {level + 1}: stiffness {low:.4f}   strength {strength:.3f}   long waves {long:.4f}   loss so far {loss:.3f} = {loss / 4 ** (level + 1):.3f} times 4^{level + 1}", flush=True)


if __name__ == "__main__":
    main()
