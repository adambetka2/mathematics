"""
Exact 4D SU(2) Migdal vs Kadanoff reflection-positive decimation large-beta shift check.
Verifies analytically and numerically that BOTH orderings have the WRONG sign (Delta beta > 0,
screening instead of anti-screening) at large beta in 4D:
  - Migdal (move r=4 first, then decimate 2x2): Delta beta -> +3/8 = +0.375
  - Kadanoff (decimate 2x2 first, then move r=4): Delta beta -> +3/2 = +1.500
"""
import numpy as np
from scipy.special import ive

def a12(b):
    return ive(2, b) / ive(1, b)

def inv_a12(target):
    lo, hi = 1e-9, 2000.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if a12(mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)

print("4D SU(2) Exact Migdal vs Kadanoff Decimation Shift (r = 2^(d-2) = 4):")
print(f"{'beta':>8s} | {'Migdal beta_1':>13s} {'dBeta_M':>10s} | {'Kadanoff beta_1':>15s} {'dBeta_K':>10s}")
print("-" * 68)
for beta in [0.5, 1.0, 2.0, 5.0, 10.0, 50.0, 100.0, 200.0]:
    b_mig = inv_a12(a12(4.0 * beta) ** 4)
    b_kad = 4.0 * inv_a12(a12(beta) ** 4)
    print(f"{beta:8.2f} | {b_mig:13.6f} {b_mig - beta:+10.6f} | {b_kad:15.6f} {b_kad - beta:+10.6f}")
print("\nAsymptotic limits as beta -> infty:")
print("  Migdal:   Delta beta -> +3/8 = +0.375000 (screening, WRONG sign)")
print("  Kadanoff: Delta beta -> +3/2 = +1.500000 (screening, WRONG sign)")
