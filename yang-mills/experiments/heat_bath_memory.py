import argparse
import ctypes
import pathlib
import sys
import time

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))
from ymcore._lib import get_lib

_d = ctypes.POINTER(ctypes.c_double)


def memory(lib, beta, side, sweeps, warm, runs, seed):
    lat = lib.ym_lat4_create(side, side, side, side)
    U = np.zeros((side ** 4 * 4, 4))
    p, plaq = U.ctypes.data_as(_d), ctypes.c_double()

    def sweep(n, s):
        if lib.ym_lat4_su2_heatbath_metal(lat, beta, n, 0, s, p, ctypes.byref(plaq)):
            raise RuntimeError("the heat bath failed")
        return plaq.value

    lib.ym_lat4_su2_init_hot(lat, seed, p)
    sweep(warm, seed + 1)
    out, mean = np.zeros((runs, sweeps + 1)), []
    for r in range(runs):
        start = U.copy()
        for k in range(sweeps + 1):
            out[r, k] = np.einsum("ij,ij->i", start, U).mean()
            if k < sweeps:
                mean.append(sweep(1, seed + 1000 * (r + 2) + k))
    lib.ym_lat4_free(lat)
    return out, np.mean(mean)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=float, nargs="+", default=[0.74, 1.0, 1.3, 1.65, 2.0, 2.3, 2.6, 3.0])
    ap.add_argument("--side", type=int, nargs="+", default=[16])
    ap.add_argument("--sweeps", type=int, default=12)
    ap.add_argument("--warm", type=int, default=150)
    ap.add_argument("--runs", type=int, default=6)
    args = ap.parse_args()
    lib, t0 = get_lib(), time.time()
    for side in args.side:
        for beta in args.beta:
            c, plaq = memory(lib, beta, side, args.sweeps, args.warm, args.runs, int(1000 * beta) + side)
            floor = 3 / side ** 2 / np.sqrt(args.runs)
            m = c.mean(0)
            rates = [np.log(m[k] / m[k + 1]) if m[k + 1] > floor else np.nan for k in range(args.sweeps)]
            good = [r for r in rates[2:] if np.isfinite(r)]
            print(f"beta {beta:.2f} side {side} plaquette {plaq:.4f} memory after 1, 2, 4, 8, 12 sweeps "
                  + " ".join(f"{m[k]:.4f}" for k in (1, 2, 4, 8, 12) if k <= args.sweeps)
                  + f" | last reliable rate per sweep {good[-1] if good else float('nan'):.3f} [{time.time() - t0:.0f}s]", flush=True)
