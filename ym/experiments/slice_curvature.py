import argparse
import pathlib
import sys
import time

import mlx.core as mx
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))

from ymcore.colour_response import thermal_links
from ymcore.slice_curvature import SliceCurvature, slices


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sides", type=int, nargs="+", default=[8, 12, 16])
    ap.add_argument("--betas", type=float, nargs="+", default=[15.0, 8.0, 5.0, 3.85])
    ap.add_argument("--strength", type=float, default=0.1)
    ap.add_argument("--kept", type=float, default=0.25)
    ap.add_argument("--cut", type=float, default=1.0)
    ap.add_argument("--slices", type=int, default=2)
    a = ap.parse_args()
    print("device", mx.default_device())
    print(f"one free time slice, neighbours frozen; corrector {a.strength} times the curvature; lowest curvature found")
    print(f"away from rough: links next to a plaquette with defect above {a.cut} are held still; kept = share {a.kept} of the squared term held back")
    print("  side   beta   plaquette defect (mean, max)   plain    corrected        kept     | away from rough: share  corrected        kept        seconds")
    for side in a.sides:
        for beta in a.betas:
            for lattice, links in thermal_links(side, beta, 1):
                for outer, u in slices(lattice, links, [1 + 2 * k for k in range(a.slices)]):
                    t = time.time()
                    s = SliceCurvature(outer, beta, a.strength)
                    k = SliceCurvature(outer, beta, a.strength, a.kept)
                    d = np.concatenate([np.array(x).ravel() for x in s.defects(u).values()])
                    plain = s.plain(u)
                    x, ex, _ = s.corrected(u)
                    y, ey, _ = k.corrected(u)
                    rough = s.rough(u, a.cut)
                    share = float(mx.mean(rough))
                    p, ep, _ = s.corrected(u, wall=60 * rough)
                    q, eq, _ = k.corrected(u, wall=60 * rough)
                    print(f"  {side:4d}  {beta:5.2f}   {d.mean():.3f} {d.max():.3f}   {plain:+8.2f}   {x:+7.2f}+-{ex:.2f}  {y:+7.2f}+-{ey:.2f}  |  {share:.5f}  "
                          f"{p:+7.2f}+-{ep:.2f}  {q:+7.2f}+-{eq:.2f}   {time.time() - t:.0f}s", flush=True)


if __name__ == "__main__":
    main()
