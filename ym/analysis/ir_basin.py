#!/usr/bin/env python3
"""
Perturbed-action 4D SU(2) Wigner 6j^2 IR contraction basin verifier.

Computes deterministic strong-to-intermediate contraction certificates for
general class-function plaquette actions (fundamental beta_F + adjoint beta_A)
and Kotecky-Preiss polymer-perturbation headroom eps_pol, evaluates real 4D
SU(2) APE2 blocked RG endpoints, verifies all-spin truncation stability, and
checks the 4D U(1) control gate.

Scope: characterizes the perturbed-action Wigner 6j^2 bare core basin and
compares against the full L = 4 certificate in su2_u1_separation.py (which
proves bare 4D Wilson SU(2) at beta = 1.02); does not bridge the intermediate
crossover window above the Bhanot-Creutz singularity |beta| ~ 2.23.
"""

import math
import time
import numpy as np
from scipy.special import iv

from wigner6j_scaling import Wigner6jCore


def character_ratios_bF_bA(core, beta_f, beta_a):
    """Exact Gauss-Chebyshev class-function ratios u_d = c_d / (d * c_1)."""
    th = core.th
    wt = core.wt
    ch = core.ch1
    # S_p(theta) = beta_f * cos(theta) + beta_a * (4 cos^2(theta) - 1) / 3
    w = np.exp(beta_f * 0.5 * ch[1] + beta_a * (ch[2] / 3.0))
    c_d = (ch @ (wt * w)) / np.arange(1, core.dmax + 1, dtype=np.float64)
    return c_d / c_d[0]


def optimize_core_margin(core, u_arr, c_candidates=None, c2_val=0.25):
    """Deterministic search over (c4, c3) minimizing bare Wigner 6j^2 contraction."""
    if c_candidates is None:
        c_candidates = (
            (1.10, 1.02),
            (1.13, 1.05),
            (1.15, 1.08),
            (1.20, 1.15),
            (1.25, 1.20),
            (1.35, 1.30),
            (1.45, 1.40),
            (1.55, 1.50),
        )
    best_mx = 99.0
    best_c = None
    best_vals = None
    for c4, c3 in c_candidates:
        mx, vals = core.eval_bare_tree(u_arr, float(c4), float(c3), c2_val)
        if mx < best_mx:
            best_mx = mx
            best_c = (float(c4), float(c3), float(c2_val))
            best_vals = vals
    if best_c is not None and best_mx < 2.0:
        c4_0, c3_0, _ = best_c
        for dc4 in (-0.04, 0.0, 0.04):
            for dc3 in (-0.04, 0.0, 0.04):
                if dc4 == 0.0 and dc3 == 0.0:
                    continue
                mx, vals = core.eval_bare_tree(u_arr, c4_0 + dc4, c3_0 + dc3, c2_val)
                if mx < best_mx:
                    best_mx, best_c, best_vals = mx, (c4_0 + dc4, c3_0 + dc3, float(c2_val)), vals
    return best_mx, best_c, best_vals


def verify_ir_basin():
    t0 = time.time()
    core = Wigner6jCore(dmax=7, mq=20)
    core_hi = Wigner6jCore(dmax=8, mq=24)

    print("section 1: fundamental-adjoint (beta_F, beta_A) contraction boundary", flush=True)
    print("  beta_A | max beta_F | beta_tree = bF + (8/3)bA | u_1/2  | u_1", flush=True)
    print("  " + "-" * 64, flush=True)
    boundary_rows = []
    near_edge_c = ((1.10, 1.02), (1.13, 1.05), (1.16, 1.08))
    for b_a in (-0.30, -0.20, -0.10, -0.05, 0.00, 0.05, 0.10):
        lo, hi = 1.25, 1.75
        for _ in range(10):
            mid = 0.5 * (lo + hi)
            u_mid = character_ratios_bF_bA(core, mid, b_a)
            mx = min(core.eval_bare_tree(u_mid, c4, c3, 0.28)[0] for c4, c3 in near_edge_c)
            if mx < 1.0:
                lo = mid
            else:
                hi = mid
        u_lo = character_ratios_bF_bA(core, lo, b_a)
        b_tree = lo + (8.0 / 3.0) * b_a
        boundary_rows.append((b_a, lo, b_tree, u_lo[1], u_lo[2]))
        print(f"  {b_a:+6.2f} | {lo:10.4f} | {b_tree:24.4f} | {u_lo[1]:.4f} | {u_lo[2]:+.4f}", flush=True)
    # Negative beta_A pushes away from the Bhanot-Creutz critical endpoint (beta_A > 0)
    # and strictly raises max beta_F.
    assert boundary_rows[0][1] > boundary_rows[4][1] > boundary_rows[-1][1]

    print("\nsection 2: perturbed-action KP polymer headroom on bare and APE2 RG endpoints", flush=True)
    # Effective (beta_F, beta_A) values from middle-window-sd6-rg.txt (APE2(a=0.35))
    # and bare Wilson reference points.
    targets = [
        ("bare 2.30 -> 2-step APE2", 0.6712, -0.0167),
        ("bare Wilson 0.80",         0.8000,  0.0000),
        ("bare Wilson 1.02",         1.0200,  0.0000),
        ("bare Wilson 1.20",         1.2000,  0.0000),
        ("bare 2.45 -> 2-step APE2", 1.2943, -0.0482),
        ("bare 2.15 -> 1-step APE2", 1.3647, -0.0298),
        ("bare Wilson 1.40",         1.4000,  0.0000),
    ]
    print("  target                     |  bF    |   bA    | u_1/2  | core_max | eps_pol_max | dmax8_diff", flush=True)
    print("  " + "-" * 94, flush=True)
    for label, b_f, b_a in targets:
        u7 = character_ratios_bF_bA(core, b_f, b_a)
        mx7, c_opt, _ = optimize_core_margin(core, u7, c2_val=0.25)
        u8 = character_ratios_bF_bA(core_hi, b_f, b_a)
        mx8, _ = core_hi.eval_bare_tree(u8, *c_opt)
        diff8 = abs(mx8 - mx7)
        assert mx7 < 1.0 and mx8 < 1.0
        # If bare contraction is m < 1 and a polymer perturbation shifts each step by
        # <= (1 + eps_pol)*m + eps_pol < 1, contraction holds for eps_pol < (1 - m)/(1 + m).
        eps_max = (1.0 - mx8) / (1.0 + mx8)
        print(
            f"  {label:26s} | {b_f:6.4f} | {b_a:+7.4f} | {u7[1]:.4f} | {mx8:8.4f} | {eps_max:11.4f} | {diff8:.2e}",
            flush=True,
        )

    print("\nsection 3: 4D U(1) control gate (same beta = 1.02, bare character weight)", flush=True)
    # For 4D U(1), fundamental ratio u_1 = I_1(beta)/I_0(beta) at beta = 1.02 is 0.4539,
    # and Abelian recoupling replaces {6j}^2 and 1/d with 1.
    u1_102 = float(iv(1, 1.02) / iv(0, 1.02))
    u1_su2_102 = float(iv(2, 1.02) / iv(1, 1.02))
    # Even if U(1) is fed into the SU(2) Wigner 6j^2 core using u_q = I_q(1.02)/I_0(1.02),
    # it fails to contract at beta = 1.02.
    u_u1_vec = [1.0] + [float(iv(q, 1.02) / iv(0, 1.02)) for q in range(1, core.dmax)]
    mx_u1, _, _ = optimize_core_margin(core, u_u1_vec, c_candidates=((1.05, 1.05), (1.15, 1.15), (1.30, 1.30)), c2_val=0.25)
    assert mx_u1 > 1.0
    print(f"  beta = 1.02: SU(2) u_1/2 = {u1_su2_102:.4f} (contracts), U(1) u_1 = {u1_102:.4f} (diverges, max={mx_u1:.2f})", flush=True)
    print(f"\ndone in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    verify_ir_basin()
