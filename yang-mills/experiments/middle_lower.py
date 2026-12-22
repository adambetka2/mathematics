#!/usr/bin/env python3

import math
import pathlib
import sys
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "yang-mills" / "ymcore" / "python"))
import ymcore


def run_part1_mobius_linf_residual():
    print("=" * 80)
    print("PART 1: EXACT S^3 MOBIUS L^inf RESIDUAL COLLAPSE (SU(2) exp=-3 vs U(1) exp=-1)")
    print("=" * 80)
    xs = np.linspace(-1.0, 1.0, 1001)
    print(f"{'k=beta*r':>9s} | {'bare osc':>8s} | {'SU2 s*':>7s} | {'SU2 osc':>8s} | {'SU2 gain':>8s} | "
          f"{'U1 s*':>7s} | {'U1 osc':>8s} | {'SU2/U1':>7s}")
    print("-" * 86)
    for k in [0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0]:
        s_grid = np.linspace(0.0, 2.5, 501)
        best_su2 = (1e9, 0.0)
        best_u1 = (1e9, 0.0)
        for s in s_grid:
            cs, ss = math.cosh(s), math.sinh(s)
            den = ss * xs + cs
            mx = (cs * xs + ss) / den
            logd = np.log(den)
            r_su2 = -k * mx + 3.0 * logd
            osc_su2 = float(r_su2.max() - r_su2.min())
            if osc_su2 < best_su2[0]:
                best_su2 = (osc_su2, float(s))
            r_u1 = -k * mx + 1.0 * logd
            osc_u1 = float(r_u1.max() - r_u1.min())
            if osc_u1 < best_u1[0]:
                best_u1 = (osc_u1, float(s))
        print(f"{k:9.2f} | {2*k:8.3f} | {best_su2[1]:7.3f} | {best_su2[0]:8.4f} | {2*k/best_su2[0]:7.2f}x | "
              f"{best_u1[1]:7.3f} | {best_u1[0]:8.4f} | {best_u1[0]/best_su2[0]:6.2f}x")


def match_bare_beta_su2(target_plaq: float, lat_ref, seed: int = 777) -> float:
    betas, plaqs = lat_ref
    if target_plaq <= plaqs[0]:
        return betas[0] * (target_plaq / max(plaqs[0], 1e-6))
    if target_plaq >= plaqs[-1]:
        return betas[-1]
    return float(np.interp(target_plaq, plaqs, betas))


def run_part2_multistep_rg_meeting():
    print("\n" + "=" * 80)
    print("PART 2: EXACT-Z 2x APE2(0.30) RG FLOW ACROSS [1.045, 3.85] (SU(2) vs GATE-1 U(1))")
    print("=" * 80)
    ymcore.init(0)
    lat8 = ymcore.Lattice4D(8, 8, 8, 8)
    lat4 = ymcore.Lattice4D(4, 4, 4, 4)
    lat2 = ymcore.Lattice4D(2, 2, 2, 2)

    ref_betas = [0.2, 0.5, 0.8, 1.045, 1.4, 1.8, 2.0, 2.25, 2.5, 2.8, 3.2, 3.85]
    ref_su2_p = []
    ref_u1_p = []
    for i, b in enumerate(ref_betas):
        U = lat4.su2_cold()
        lat4.su2_heatbath(U, b, n_hb=30, n_or=2, seed=500 + i)
        ref_su2_p.append(lat4.su2_observables(U, with_correlators=False)["avg_plaq"])
        th = lat4.u1_cold()
        lat4.u1_metropolis(th, b, n_sweeps=60, n_or=2, seed=500 + i)
        ref_u1_p.append(lat4.u1_observables(th, with_correlators=False)["avg_plaq"])

    print(f"{'beta_0':>6s} | {'SU2 P0':>7s} | {'SU2 P1(2x)':>10s} {'b_eff1':>7s} | "
          f"{'SU2 P2(4x)':>10s} {'b_eff2':>7s} | {'U1 P0':>6s} | {'U1 P1(2x)':>9s} {'U1 P2(4x)':>9s}")
    print("-" * 96)

    blocked_su2_betas = []
    for i, b0 in enumerate([1.045, 1.50, 2.00, 2.25, 2.50, 2.75, 3.00, 3.50, 3.85]):
        U8 = lat8.su2_cold()
        lat8.su2_heatbath(U8, b0, n_hb=20, n_or=2, seed=200 + i)
        p0 = lat8.su2_observables(U8, with_correlators=False)["avg_plaq"]
        U4 = lat8.su2_block_2x(U8, n_ape=2, alpha=0.30)
        p1 = lat4.su2_observables(U4, with_correlators=False)["avg_plaq"]
        U2 = lat4.su2_block_2x(U4, n_ape=2, alpha=0.30)
        p2 = lat2.su2_observables(U2, with_correlators=False)["avg_plaq"]
        be1 = match_bare_beta_su2(p1, (ref_betas, ref_su2_p))
        be2 = match_bare_beta_su2(p2, (ref_betas, ref_su2_p))
        blocked_su2_betas.append((b0, be1, be2))

        th8 = lat8.u1_cold()
        lat8.u1_metropolis(th8, b0, n_sweeps=40, n_or=2, seed=200 + i)
        up0 = lat8.u1_observables(th8, with_correlators=False)["avg_plaq"]
        th4 = lat8.u1_block_2x(th8, n_ape=2, alpha=0.30)
        up1 = lat4.u1_observables(th4, with_correlators=False)["avg_plaq"]
        th2 = lat4.u1_block_2x(th4, n_ape=2, alpha=0.30)
        up2 = lat2.u1_observables(th2, with_correlators=False)["avg_plaq"]
        print(f"{b0:6.3f} | {p0:7.4f} | {p1:10.4f} {be1:7.3f} | {p2:10.4f} {be2:7.3f} | "
              f"{up0:6.4f} | {up1:9.4f} {up2:9.4f}")

    lat8.close()
    lat4.close()
    lat2.close()

    print("\n" + "=" * 80)
    print("PART 3: ZERO-MC YMCORE GATE-1 SECTION 4 CONTROLS ON BLOCKED EFFECTIVE COUPLINGS")
    print("=" * 80)
    c_tup = (1.1316, 1.0714, 0.3852)
    for b0, be1, be2 in blocked_su2_betas:
        if b0 in (2.00, 2.25, 2.50):
            bt = max(0.05, min(be2, 1.045))
            u_lo, u_hi = ymcore.mpfr_bessel_ratios_iv(bt, 3)
            res4 = ymcore.section4_controls(bt, c_tup)
            print(f"  Bare beta_0={b0:.2f} -> 2-step b_eff2={be2:.3f} (testing bt={bt:.3f}): "
                  f"u_1/2={float(u_hi[2]):.4f}, section4={res4}")


if __name__ == "__main__":
    run_part1_mobius_linf_residual()
    run_part2_multistep_rg_meeting()
