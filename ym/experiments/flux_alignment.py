import argparse
import math
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.colour_response import (PER_DOUBLING, ColourWaves, abelian_links, smooth, steady_response,
                                    thermal_links)


def turning_axis(side, wave):
    z = 2 * math.pi * wave * mx.arange(side) / side
    shape = (side,) * 4
    c = mx.broadcast_to(mx.cos(z), shape)
    s = mx.broadcast_to(mx.sin(z), shape)
    return mx.stack([c, s, mx.zeros(shape)], -1)


def check(side):
    waves = ColourWaves.flat(side)
    masses = [1.0, 0.5]
    print("known answers, steady field: solver against the exact sum")
    for wave in (0, 2):
        got = waves.alignment(turning_axis(side, wave), masses, noises=32)
        exact = steady_response(side, masses, wave)
        for mass, g, e in zip(masses, got, exact):
            err = g.std(ddof=1) / math.sqrt(g.size)
            print(f"  turns {wave} mass {mass:.2f}  measured {g.mean():.6f} +- {err:.6f}  exact {e:.6f}")
            assert abs(g.mean() - e) < 4 * err + 1e-4
    big = steady_response(96, [1 / 8, 1 / 16])
    print(f"  one doubling, box 96: {32 * (big[1] - big[0]):.4f}  continuum value {PER_DOUBLING:.4f}")


def turning(side):
    print(f"\nflux whose colour turns once every LENGTH sites, box {side}: softening of beta per doubling")
    sizes = [2, 4, 8, 16]
    masses = [1 / r for r in sizes]
    print("  length  " + "  ".join(f"{a:>2d}->{b:<2d}" for a, b in zip(sizes, sizes[1:])))
    for wave in (0, side // 64 or 1, side // 32, side // 16, side // 8, side // 4):
        s = steady_response(side, masses, wave)
        gain = 32 * np.diff(s)
        name = "steady" if wave == 0 else f"{side / wave:6.0f}"
        print(f"  {name:>6s}  " + "  ".join(f"{g:6.4f}" for g in gain))


def rough(name, source, side, betas, sizes, configs, noises):
    print(f"\n{name}, box {side}, smoothed to a quarter of the wave size, {configs} fields each")
    print("  share of the steady-flux softening that survives, best available colour axis")
    print("  beta     plaquette  size  share             axis turning w  seconds")
    for beta in betas:
        rows = {r: [] for r in sizes}
        plaquettes = []
        start = time.time()
        for lattice, links in source(side, beta, configs):
            plaquettes.append(lattice.su2_observables(links, with_correlators=False)["avg_plaq"])
            for r in sizes:
                waves = ColourWaves.from_links(lattice, smooth(lattice, links, r / 4))
                axis, value = waves.soft_axis()
                masses = [2 / r, 1 / r]
                got = waves.alignment(axis, masses, noises=noises)
                base = steady_response(side, masses)
                share = (got[1] - got[0]) / (base[1] - base[0])
                rows[r].append((share.mean(), value * r * r))
        for r in sizes:
            a = np.array(rows[r])
            err = a[:, 0].std(ddof=1) / math.sqrt(len(a)) if len(a) > 1 else float("nan")
            print(f"  {beta:7.2f}  {np.mean(plaquettes):8.4f}  {r:4d}  {a[:, 0].mean():6.3f} +- {err:5.3f}"
                  f"  {a[:, 1].mean():12.3f}  {time.time() - start:9.1f}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--side", type=int, default=16)
    ap.add_argument("--betas", type=float, nargs="+", default=[160.0, 40.0, 10.0, 3.85, 3.0, 2.5, 2.3])
    ap.add_argument("--abelian", type=float, nargs="+", default=[3.6, 1.45, 1.17, 1.05])
    ap.add_argument("--sizes", type=int, nargs="+", default=[2, 4])
    ap.add_argument("--configs", type=int, default=4)
    ap.add_argument("--noises", type=int, default=16)
    ap.add_argument("--quick", action="store_true")
    a = ap.parse_args()
    print("device", mx.default_device())
    check(12)
    turning(96 if not a.quick else 64)
    if not a.quick:
        rough("SU(2) fields", thermal_links, a.side, a.betas, a.sizes, a.configs, a.noises)
        rough("Abelian fields inside SU(2)", abelian_links, a.side, a.abelian, a.sizes, a.configs, a.noises)


if __name__ == "__main__":
    main()
