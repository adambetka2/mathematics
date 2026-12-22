import argparse
import math
import pathlib
import sys
import time

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))
from ymcore.loop_langevin import inv, mul
from ymcore.square_gap import SquareGap, fields

LIMIT = 1 / 6


def worst(s, beta):
    return s.loss(beta, fields([5 * beta] * 4, math.pi))


def crossing(s, low, high, loss, steps=9):
    for _ in range(steps):
        mid = (low + high) / 2
        low, high = (mid, high) if loss(mid) < LIMIT else (low, mid)
    return (low + high) / 2


def search(s, beta, tries, seed):
    rng = np.random.default_rng(seed)
    cap, best = 5 * beta, (-1.0, None)
    for k in range(tries):
        p = np.append(rng.uniform(0, cap, 4), rng.uniform(0, math.pi))
        value, step = s.loss(beta, fields(p[:4], p[4]))[0], 0.4
        while step > 0.05:
            moved = False
            for d in range(5):
                size = cap if d < 4 else math.pi
                for sign in (1, -1):
                    q = p.copy()
                    q[d] = np.clip(q[d] + sign * step * size, 0, size)
                    v = value if q[d] == p[d] else s.loss(beta, fields(q[:4], q[4]))[0]
                    if v > value + 1e-5:
                        p, value, moved = q, v, True
                        break
            step = step if moved else step / 2
        if value > best[0]:
            best = (value, p)
        print(f"  start {k + 1}: loss {value:.4f} at sizes {np.round(p[:4] / beta, 2)} beta, angle {p[4]:.2f}", flush=True)
    return best


def outside(U, side):
    L = U.reshape((side,) * 4 + (4, 4)).astype(np.float64)

    def move(A, a, k):
        return np.roll(A, -k, a)

    out = {}
    for m in range(4):
        for n in range(4):
            if n != m:
                up = mul(mul(move(L[..., n, :], m, 1), inv(move(L[..., m, :], n, 1))), inv(L[..., n, :]))
                down = mul(mul(inv(move(move(L[..., n, :], m, 1), n, -1)), inv(move(L[..., m, :], n, -1))), move(L[..., n, :], n, -1))
                out[m, n] = up, down
    total = [sum(out[m, n][0] + out[m, n][1] for n in range(4) if n != m) for m in range(4)]
    return out, total


def typical(s, beta, side, samples, seed):
    from block_landing import thermal

    U = thermal(beta, side, 1, seed).reshape(-1, 4, 4)[: side ** 4]
    single, total = outside(U, side)
    rng, values, sizes = np.random.default_rng(seed), [], []
    for _ in range(samples):
        x = tuple(rng.integers(0, side, 4))
        m, n = rng.choice(4, 2, replace=False)
        xm = tuple((x[a] + (a == m)) % side for a in range(4))
        xn = tuple((x[a] + (a == n)) % side for a in range(4))
        h = [inv(total[m][x] - single[m, n][0][x]), inv(total[n][xm] - single[n, m][1][xm]),
             total[m][xn] - single[m, n][1][xn], total[n][x] - single[n, m][0][x]]
        r = [np.linalg.norm(a) for a in h]
        turn = mul(mul(h[0] / r[0], h[1] / r[1]), mul(h[2] / r[2], h[3] / r[3]))[0]
        values.append(s.loss(beta, fields([beta * a for a in r], math.acos(np.clip(turn, -1, 1))))[0])
        sizes.append(np.mean(r))
    return np.array(values), np.mean(sizes)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", nargs="+", default=["limits", "fine", "control", "search", "typical"])
    ap.add_argument("--typical", type=float, nargs="+", default=[0.8, 1.0, 1.2, 1.4, 1.6, 2.0])
    ap.add_argument("--samples", type=int, default=120)
    args = ap.parse_args()
    t0 = time.time()
    s = SquareGap()
    if "limits" in args.part:
        for beta in (0.34, 0.40, 0.45, 0.50, 0.55, 0.60, 0.65, 0.70, 0.75):
            v, r, _ = worst(s, beta)
            free = s.loss(beta, fields([0] * 4, 0))[0]
            print(f"SU(2) beta {beta:.2f}: largest loss {v:.5f} (residual {r:.0e}), times six {6 * v:.4f}, no field {free:.5f} [{time.time() - t0:.0f}s]", flush=True)
        print(f"SU(2) loss reaches 1/6 at beta {crossing(s, 0.6, 0.9, lambda b: worst(s, b)[0]):.3f}", flush=True)
    if "fine" in args.part:
        coarse = worst(s, 0.7)[0]
        del s
        f = SquareGap("SU2 fine")
        print(f"beta 0.70 with 120 group elements {worst(f, 0.7)[0]:.5f}, with 48 {coarse:.5f} [{time.time() - t0:.0f}s]", flush=True)
        del f
        s = SquareGap()
    if "control" in args.part:
        for group, real in (("U1", 1.0111), ("Z2", 0.4407)):
            c = SquareGap(group)
            angles = (0.0, math.pi / 2, math.pi) if group == "U1" else (0.0, math.pi)

            def largest(b):
                return max(c.loss(b, fields([k * b, m * b, k * b, m * b], a))[0] for a in angles for k in (1, 3, 5) for m in (1, 3, 5) if k <= m)

            print(f"{group}: loss reaches 1/6 at beta {crossing(c, 0.05, 1.0, largest, 7):.3f}, real transition {real} [{time.time() - t0:.0f}s]", flush=True)
    if "search" in args.part:
        v, p = search(s, 0.7, 6, 3)
        print(f"SU(2) beta 0.70 best of six searches {v:.5f}, all fields 5 beta and angle pi {worst(s, 0.7)[0]:.5f} [{time.time() - t0:.0f}s]", flush=True)
    if "typical" in args.part:
        for beta in args.typical:
            v, size = typical(s, beta, 8, args.samples, int(100 * beta))
            print(f"SU(2) thermal beta {beta:.1f}: mean outside field {size:.2f} beta, loss mean {v.mean():.4f}, largest {v.max():.4f}, six times mean {6 * v.mean():.3f} [{time.time() - t0:.0f}s]", flush=True)
