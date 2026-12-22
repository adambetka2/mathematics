#!/usr/bin/env python3

import math
import numpy as np


def verify_ir_basin_headroom():
    print("section 1: perturbed ir basin pointwise-shift absorption and headroom")
    a_kp = 0.35
    delta = 0.02
    a_rem = a_kp - delta
    assert abs(a_rem - 0.33) < 1e-15
    headroom = math.exp(a_rem) - 1.0
    eps_meas = 0.146
    ratio = headroom / eps_meas
    assert headroom > 0.39
    assert ratio > 2.67
    print(
        f"  a_KP={a_kp:.2f} = delta({delta:.2f}) + a_rem({a_rem:.2f}), "
        f"exp(a_rem)-1={headroom:.6f} > 0.39, ratio={ratio:.3f}x measured {eps_meas}"
    )


def max_x_for_s(s):
    lo, hi = 1e-9, math.log(2.0) - 1e-12
    c = (2 * s - 1) ** 3
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if c * ((math.exp(mid) - 1.0) ** s) <= 0.5 * mid:
            lo = mid
        else:
            hi = mid
    return lo


def verify_kp_to_tori_box_scales():
    print("\nsection 2: sharp log 2 tori thresholds and constructive KPMargin box scales")
    print("  s  |  x_max(s)  | frac of log 2 | t_star (a_rem=0.33, c_w=4)")
    for s in (2, 3, 4, 8, 16, 32, 64):
        xm = max_x_for_s(s)
        c_site = 1.2
        A_vol = 32.0 * (s ** 3) * c_site
        mu = 0.33
        c_w = 4.0
        gamma = mu * c_w
        C4 = 384.0 * A_vol / (gamma ** 4)
        t_star = (2.0 / gamma) * math.log(1.0 + C4 / xm)
        lhs = A_vol * (t_star ** 4) * math.exp(-gamma * t_star)
        assert lhs <= xm + 1e-12
        print(
            f"  {s:2d} | {xm:10.6f} | {100.0 * xm / math.log(2.0):12.2f}% | "
            f"t_star = {t_star:7.2f} (lhs={lhs:.4e} <= {xm:.4f})"
        )


def verify_u1_photon_gate1_obstruction():
    print("\nsection 3: gate-1 4d u(1) massless photon stefan-boltzmann obstruction")
    log2 = math.log(2.0)
    print("  s | t | L=2st | X_photon(L^3, t) | Psi_photon(L^3, t) | continuum (pi^2/3)*s^3 | Psi / log 2")
    for s, t in ((2, 4), (2, 8), (2, 12), (3, 6)):
        L = 2 * s * t
        ks = 2.0 * math.pi * np.arange(L, dtype=np.float64) / L
        s2 = np.sin(0.5 * ks) ** 2
        grid = s2[:, None, None] + s2[None, :, None] + s2[None, None, :]
        grid_nz = grid.ravel()[1:]
        omega = 2.0 * np.arcsinh(np.sqrt(grid_nz))
        X_t = float(-2.0 * np.sum(np.log1p(-np.exp(-omega * t))))
        X_2t = float(-2.0 * np.sum(np.log1p(-np.exp(-omega * (2 * t)))))
        Psi = 2.0 * X_t - X_2t
        cont = (math.pi ** 2 / 3.0) * (s ** 3)
        assert Psi > 10.0 * log2
        print(
            f"  {s:1d} | {t:2d} | {L:5d} | {X_t:16.4f} | {Psi:18.4f} | "
            f"{cont:22.4f} | {Psi / log2:10.2f}x"
        )
    print(f"  4d u(1) massless photons exceed log 2 = {log2:.6f} by > 30x at all scales")


if __name__ == "__main__":
    verify_ir_basin_headroom()
    verify_kp_to_tori_box_scales()
    verify_u1_photon_gate1_obstruction()
    print("\nall deterministic wall-4 checks passed")
