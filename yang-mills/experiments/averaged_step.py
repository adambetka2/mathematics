import argparse
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))

from ymcore.averaged_blocking import AveragedBlock, draw_coarse, flat_links, settling_rate, thermal


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 5.0, 3.85])
    ap.add_argument("--side", type=int, default=4)
    ap.add_argument("--pin", type=float, default=12.0)
    ap.add_argument("--gauge", type=float, default=2.0)
    ap.add_argument("--share", type=float, default=0.8)
    ap.add_argument("--turnings", type=float, nargs="+", default=[0.0])
    ap.add_argument("--copies", type=int, default=16)
    ap.add_argument("--span", type=float, default=16.0)
    ap.add_argument("--step", type=float, default=0.01)
    ap.add_argument("--fields", type=int, default=1)
    a = ap.parse_args()
    print(f"one block step, coarse links averaged over 8 parallel lines, fine side {a.side}, pin {a.pin}, gauge term {a.gauge}, share {a.share}", flush=True)
    for beta in a.betas:
        weights = {"plaquette": beta}
        jobs = [("flat", AveragedBlock(a.side, weights, a.pin, a.gauge), flat_links(a.side))]
        for number in range(a.fields):
            real = thermal(a.side, beta, 11 + number)
            coarse = draw_coarse(real, a.pin * beta, np.random.default_rng(number))
            jobs.append((f"real {number}", AveragedBlock(a.side, weights, a.pin, a.gauge, coarse), real))
        for name, s, start in jobs:
            for turning in a.turnings:
                t = time.time()
                r = settling_rate(s, mx.repeat(start, a.copies, axis=0), a.share, a.span, a.step, mx.random.key(1), turning)
                k = len(r) // 4
                parts = [r[i * k:(i + 1) * k].mean() for i in range(4)]
                print(f"  beta {beta:5.2f} coarse field {name:6s} turning {turning}: rate by quarter {np.round(parts, 2)}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
