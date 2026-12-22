import argparse
import pathlib
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "ymcore" / "python"))
from ymcore.surface_gas import SurfaceGas

KNOWN = {"U(1)": 1.0111, "Z2": 0.4407}

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--area", type=int, default=22)
    args = ap.parse_args()
    t0 = time.time()
    gas = SurfaceGas(args.area)
    print("surfaces per site by area", gas.per_site(), "approximated weights", gas.capped, flush=True)
    for group, high in (("SU(2)", 4.0), ("U(1)", 3.0), ("Z2", 2.0)):
        for signed in (True, False):
            row = " ".join(f"{a}:{gas.limit(group, signed, a, high):.3f}" for a in range(6, args.area + 1, 2) if a != 8)
            known = f" real transition {KNOWN[group]}" if group in KNOWN else ""
            print(f"{group} {'true signs' if signed else 'sizes only'} {row}{known} [{time.time() - t0:.0f}s]", flush=True)
