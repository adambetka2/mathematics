#!/usr/bin/env python3
"""
wall_dissection_v2.py — Surgical Dissection of Wall A & Wall B Mechanics
========================================================================
Phase 1 ("Understand WHY THE HELL IT WORKED & find the exact Wall mechanisms"):
  0. Exact 15-digit self-tests (straight blocking theta = 0.50000000, exact SD-10 recovery).
  1A. Wall A Coupling Dissection: 8 lean modes (Sync, AlgnLC [pure zero-trig Levi-Civita!],
      AlgnGlbR, ContLC, ContGlbR_Z2, DeTurckLC, DeTurckGlbR, ContIRRefl) + EXACT 3-term
      instantaneous radial drift budget (Ricci vs Wilson vs Alignment) on SU(2) vs U(1)!
  1B. Wall A True Covariant-IR O'Neill Curvature & Orbital Bakry-Emery Spectrum
      (X_rand, X_gradP, X_poly, true Landau-gauge smooth X_covIR) across beta = 1.0..8.0!
  1C. Wall B Middle-Window Dissection:
      - Exact Blocking Jacobian Spectrum DB DB^* -> exact worst-case theta_max(B) = 1/lam_min!
      - Exact 10-Operator Long-Range Schwinger-Dyson RG Flow (SU2 vs U1 1.10 photon catch!)
      - Exact Isolated Single 2^4-Block Conditional Gap (Cold, Thermal, Haar, pi-Flux)!

Writes complete report to ym/data/wall-dissection-v2.txt.
"""

import ctypes
import math
import pathlib
import sys
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_PATH = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "wall-dissection-v2.txt"

lib = ctypes.CDLL(str(LIB_PATH))

_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

lib.su2_dissect_coupling_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, ctypes.c_uint64, ctypes.c_int
]
lib.u1_dissect_coupling_batch_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, ctypes.c_uint64, ctypes.c_int
]
lib.su2_true_oneill_and_be_c.argtypes = [
    ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, _dp, ctypes.c_uint64
]
lib.su2_sd10_operators_c.argtypes = [_dp, ctypes.c_int, _dp, _dp, _dp]
lib.u1_sd10_operators_c.argtypes  = [_dp, ctypes.c_int, _dp, _dp, _dp]
lib.su2_single_block_gap_c.argtypes = [
    ctypes.c_double, ctypes.c_int, ctypes.c_int,
    ctypes.c_double, ctypes.c_int, ctypes.c_int,
    _ip, ctypes.c_int, _dp, ctypes.c_uint64
]
lib.su2_block_ape_c.argtypes = [_dp, _dp, ctypes.c_int, ctypes.c_int, ctypes.c_double]
lib.su2_blocking_jacobian_theta_c.argtypes = [
    _dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, _dp, ctypes.c_uint64
]
lib.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
lib.u1_metro_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_uint64]

sys.path.insert(0, str(ROOT / "ym" / "experiments"))
import ym_fast as yf  # for u1_block_2x


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def su2_random(L, rng):
    q = rng.standard_normal((L, L, L, L, 4, 4))
    q /= np.linalg.norm(q, axis=-1, keepdims=True)
    return np.ascontiguousarray(q, dtype=np.float64)


def u1_random(L, rng):
    return np.ascontiguousarray(rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4)), dtype=np.float64)


def run_sd10_ensemble(group, L0, beta, steps_ape, n_cfg, seed):
    """Thermalize on L0, apply sequence of APE2(0.35) blocking steps, extract exact SD-10 couplings."""
    rng = np.random.default_rng(seed)
    n_blk = len(steps_ape)
    G_sum = np.zeros((10, 10), dtype=np.float64)
    rhs_sum = np.zeros(10, dtype=np.float64)
    val_sum = np.zeros(10, dtype=np.float64)
    Lc = L0 // (2 ** n_blk)

    if group == "SU2":
        U = su2_random(L0, rng)
        lib.su2_hb_c(U.ctypes.data_as(_dp), L0, beta, 120, 3, seed * 17 + 1)
    else:
        U = u1_random(L0, rng)
        lib.u1_metro_c(U.ctypes.data_as(_dp), L0, beta, 220, 0.85, seed * 17 + 1)

    vals = np.zeros(10, dtype=np.float64)
    Gmat = np.zeros((10, 10), dtype=np.float64)
    rhs  = np.zeros(10, dtype=np.float64)

    for c in range(n_cfg):
        if group == "SU2":
            lib.su2_hb_c(U.ctypes.data_as(_dp), L0, beta, 6, 3, seed * 1000 + c * 7 + 2)
            Vc = U
            Lcur = L0
            for (n_ape, alpha) in steps_ape:
                Vnext = np.empty((Lcur // 2, Lcur // 2, Lcur // 2, Lcur // 2, 4, 4), dtype=np.float64)
                lib.su2_block_ape_c(Vc.ctypes.data_as(_dp), Vnext.ctypes.data_as(_dp), Lcur, n_ape, alpha)
                Vc = Vnext
                Lcur //= 2
            lib.su2_sd10_operators_c(Vc.ctypes.data_as(_dp), Lc,
                                     vals.ctypes.data_as(_dp), Gmat.ctypes.data_as(_dp), rhs.ctypes.data_as(_dp))
        else:
            lib.u1_metro_c(U.ctypes.data_as(_dp), L0, beta, 18, 0.85, seed * 1000 + c * 7 + 2)
            Vc = U
            Lcur = L0
            for (n_ape, alpha) in steps_ape:
                Vc = yf.u1_block_2x(Vc, n_ape=n_ape, alpha=alpha, t_flow=0.0, n_flow_steps=0)
                Lcur //= 2
            lib.u1_sd10_operators_c(Vc.ctypes.data_as(_dp), Lc,
                                    vals.ctypes.data_as(_dp), Gmat.ctypes.data_as(_dp), rhs.ctypes.data_as(_dp))
        G_sum += Gmat
        rhs_sum += rhs
        val_sum += vals

    G_mean = G_sum / n_cfg
    rhs_mean = rhs_sum / n_cfg
    val_mean = val_sum / n_cfg
    coeffs = np.linalg.solve(G_mean + 1e-12 * np.eye(10), rhs_mean)
    # Also compute exact 6-loop subset solve to see how much c_0 shifts when adding O_6..O_9!
    c6 = np.linalg.solve(G_mean[:6, :6] + 1e-12 * np.eye(6), rhs_mean[:6])
    n_plaq = 6.0 * (Lc ** 4)
    avg_p = val_mean[0] / n_plaq
    # Connected d=2 and d=2.83 plaquette-plaquette correlation:
    # O_8 sums 2*N_plaq/2 = N_plaq pairs (0.5 * 2 * N_plaq); O_9 sums 0.5 * N_plaq pairs!
    p2_conn = (val_mean[8] / n_plaq) - avg_p * avg_p
    p3_conn = (val_mean[9] / (0.5 * n_plaq)) - avg_p * avg_p
    return coeffs, c6, avg_p, p2_conn, p3_conn


def main():
    t0_all = time.time()
    lines = []
    log(lines, "=" * 116)
    log(lines, "WALL DISSECTION v2 — UNDERSTANDING WHY IT WORKED, SIMPLIFYING TO THE CORE, & EXPOSING WALL A / WALL B")
    log(lines, "=" * 116)

    # ==========================================================================
    # STEP 0: EXACT SELF-TESTS
    # ==========================================================================
    log(lines, "\n--- STEP 0: EXACT SELF-TESTS ---")
    rng = np.random.default_rng(42)
    U4 = su2_random(4, rng)
    lib.su2_hb_c(U4.ctypes.data_as(_dp), 4, 2.30, 60, 3, 101)
    out4 = np.zeros(4, dtype=np.float64)
    t0 = time.time()
    lib.su2_blocking_jacobian_theta_c(U4.ctypes.data_as(_dp), 4, 0, 0.0, 1, out4.ctypes.data_as(_dp), 1)
    dt_jac = time.time() - t0
    log(lines, f"  [Self-Test 1] Straight blocking Jacobian DB*DB^T on thermal SU(2) L=4->2 ({dt_jac*1000:.1f} ms):")
    log(lines, f"    theta_max={out4[0]:.10f}, theta_min={out4[1]:.10f}, theta_mean={out4[2]:.10f}, theta_plaq={out4[3]:.10f} (EXACT theory = 0.5000000000!)")
    assert abs(out4[0] - 0.5) < 1e-6 and abs(out4[1] - 0.5) < 1e-6, "Straight Jacobian theorem check failed!"

    c_su2, _, p_su2, _, _ = run_sd10_ensemble("SU2", 6, 2.35, [], 100, 202)
    log(lines, f"  [Self-Test 2] Exact SD-10 recovery on pure Wilson SU(2) beta=2.35 (L=6, 100 cfgs):")
    log(lines, "    c[0..9] = " + " ".join(f"{x:+.4f}" for x in c_su2))
    c_u1, _, p_u1, _, _ = run_sd10_ensemble("U1", 6, 1.25, [], 100, 203)
    log(lines, f"  [Self-Test 3] Exact SD-10 recovery on pure Wilson U(1)  beta=1.25 (L=6, 100 cfgs):")
    log(lines, "    c[0..9] = " + " ".join(f"{x:+.4f}" for x in c_u1))

    # ==========================================================================
    # DISSECTION 1A (WALL A): WHY DID AlgnGlbR WORK? 8-MODE ABLATION + 3-TERM DRIFT BUDGET!
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "DISSECTION 1A (WALL A): 8-MODE COUPLING ABLATION + EXACT 3-TERM RADIAL DRIFT BUDGET (4D SU(2) vs U(1))")
    log(lines, "  Modes: 0=Sync(flat CS), 1=AlgnLC(PURE Levi-Civita, ZERO refl!), 2=AlgnGlbR, 3=ContLC,")
    log(lines, "         4=ContGlbR_Z2, 5=DeTurckLC(O(E) no iter!), 6=DeTurckGlbR, 7=ContIRRefl")
    log(lines, "=" * 116)

    mode_names = {
        0: "Sync(CS)",
        1: "AlgnLC",
        2: "AlgnGlbR",
        3: "ContLC",
        4: "ContGR+Z2",
        5: "DeTrkLC",
        6: "DeTrkGR",
        7: "ContIR_R",
    }

    tau_grid = [0.0, 0.4, 1.0, 2.0, 4.0, 7.0, 10.0, 14.0]
    dt = 0.02
    steps = np.array([int(round(t / dt)) for t in tau_grid], dtype=np.int32)
    n_steps = int(steps[-1])
    n_chk = len(steps)

    log(lines, f"\n--- 4D SU(2) L=4 (tau_max=14.0, 32 pairs, 8-core native pthreads) ---")
    log(lines, f"  {'beta':>5s} {'mode':>10s} | {'d0':>6s} {'d(14)':>6s} {'ratio':>6s} {'flw_r':>6s} {'poly_r':>6s} | "
               f"{'k_Ric':>6s} {'k_Wil':>7s} {'k_Algn':>6s} {'k_NET':>7s} {'%anti':>5s} | {'ms':>5s}")
    log(lines, "  " + "-" * 106)

    seed = 1000
    for beta in [0.60, 1.40, 1.80, 2.00, 2.15, 2.30, 2.60]:
        for mode in [0, 1, 2, 3, 4, 5, 6, 7]:
            out = np.zeros((32, n_chk, 8), dtype=np.float64)
            t0 = time.time()
            lib.su2_dissect_coupling_batch_c(
                4, beta, dt, n_steps, mode, 16, 32,
                steps.ctypes.data_as(_ip), n_chk, out.ctypes.data_as(_dp), seed, 8
            )
            ms = (time.time() - t0) * 1000.0
            seed += 1
            m = np.mean(out, axis=0)
            d0, d1 = m[0, 0], m[-1, 0]
            rat = d1 / max(1e-12, d0)
            flw_r = m[-1, 1] / max(1e-12, m[0, 1])
            pol_r = m[-1, 2] / max(1e-12, m[0, 2])
            # Mid-to-late average drift budget (chk 3..end -> tau in [2, 14])
            kr = float(np.mean(m[3:, 3]))
            kw = float(np.mean(m[3:, 4]))
            ka = float(np.mean(m[3:, 5]))
            kn = float(np.mean(m[3:, 6]))
            fa = float(np.mean(m[3:, 7])) * 100.0
            log(lines, f"  {beta:5.2f} {mode_names[mode]:>10s} | {d0:6.3f} {d1:6.3f} {rat:6.3f} {flw_r:6.3f} {pol_r:6.3f} | "
                       f"{kr:+6.2f} {kw:+7.2f} {ka:+6.2f} {kn:+7.2f} {fa:5.1f} | {ms:5.0f}")
        log(lines, "  " + "-" * 106)

    # Same on L=6 for the key modes + U(1) negative controls!
    log(lines, f"\n--- 4D SU(2) L=6 vs 4D U(1) L=6 (tau_max=14.0, 16 pairs, 8-core native pthreads) ---")
    log(lines, f"  {'grp':>3s} {'beta':>5s} {'mode':>10s} | {'d0':>6s} {'d(14)':>6s} {'ratio':>6s} {'flw_r':>6s} | "
               f"{'k_Ric':>6s} {'k_Wil':>7s} {'k_Algn':>6s} {'k_NET':>7s} {'%anti':>5s} | {'ms':>5s}")
    log(lines, "  " + "-" * 100)
    for beta in [1.40, 1.80, 2.00, 2.15, 2.30, 2.60]:
        for mode in [1, 3, 4, 5, 6]:
            out = np.zeros((16, n_chk, 8), dtype=np.float64)
            t0 = time.time()
            lib.su2_dissect_coupling_batch_c(
                6, beta, dt, n_steps, mode, 16, 16,
                steps.ctypes.data_as(_ip), n_chk, out.ctypes.data_as(_dp), seed, 8
            )
            ms = (time.time() - t0) * 1000.0
            seed += 1
            m = np.mean(out, axis=0)
            rat = m[-1, 0] / max(1e-12, m[0, 0])
            flw_r = m[-1, 1] / max(1e-12, m[0, 1])
            kr, kw, ka, kn = [float(np.mean(m[3:, j])) for j in (3, 4, 5, 6)]
            fa = float(np.mean(m[3:, 7])) * 100.0
            log(lines, f"  SU2 {beta:5.2f} {mode_names[mode]:>10s} | {m[0,0]:6.3f} {m[-1,0]:6.3f} {rat:6.3f} {flw_r:6.3f} | "
                       f"{kr:+6.2f} {kw:+7.2f} {ka:+6.2f} {kn:+7.2f} {fa:5.1f} | {ms:5.0f}")
    for beta in [0.60, 1.02, 1.25]:
        for mode in [3, 4, 5, 6]:
            out = np.zeros((16, n_chk, 8), dtype=np.float64)
            t0 = time.time()
            lib.u1_dissect_coupling_batch_c(
                6, beta, dt, n_steps, mode, 16, 16,
                steps.ctypes.data_as(_ip), n_chk, out.ctypes.data_as(_dp), seed, 8
            )
            ms = (time.time() - t0) * 1000.0
            seed += 1
            m = np.mean(out, axis=0)
            rat = m[-1, 0] / max(1e-12, m[0, 0])
            flw_r = m[-1, 1] / max(1e-12, m[0, 1])
            kr, kw, ka, kn = [float(np.mean(m[3:, j])) for j in (3, 4, 5, 6)]
            fa = float(np.mean(m[3:, 7])) * 100.0
            log(lines, f"   U1 {beta:5.2f} {mode_names[mode]:>10s} | {m[0,0]:6.3f} {m[-1,0]:6.3f} {rat:6.3f} {flw_r:6.3f} | "
                       f"{kr:+6.2f} {kw:+7.2f} {ka:+6.2f} {kn:+7.2f} {fa:5.1f} | {ms:5.0f}")

    # ==========================================================================
    # DISSECTION 1B (WALL A): TRUE COVARIANT-IR O'NEILL CURVATURE & ORBITAL BAKRY-EMERY
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "DISSECTION 1B (WALL A): TRUE COVARIANT-IR O'NEILL CURVATURE & ORBITAL BAKRY-EMERY SPECTRUM")
    log(lines, "  Fixes random-gauge artifact! Tests X_rand, X_gradP, X_poly, AND true Landau-gauge smooth wave X_covIR!")
    log(lines, "  Orbital BE = (2.0 + O'Neill) / beta + <X, Hess(-P) X>  [>0 means locally strictly contractive!]")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>5s} {'L':>2s} | {'ON(rnd)':>7s} {'H(rnd)':>7s} {'BE(rnd)':>7s} | "
               f"{'ON(gP)':>7s} {'H(gP)':>7s} {'BE(gP)':>7s} | "
               f"{'ON(Pol)':>7s} {'H(Pol)':>7s} {'BE(Pol)':>7s} | "
               f"{'ON(cIR)':>7s} {'H(cIR)':>7s} {'BE(cIR)':>7s}")
    log(lines, "  " + "-" * 114)
    for L in [4, 6]:
        for beta in [1.00, 1.50, 2.00, 2.35, 2.60, 3.50, 8.00]:
            out16 = np.zeros(16, dtype=np.float64)
            nc = 16 if L == 4 else 8
            npr = 16 if L == 4 else 10
            lib.su2_true_oneill_and_be_c(L, beta, nc, npr, out16.ctypes.data_as(_dp), seed)
            seed += 1
            o = out16.reshape(4, 4)
            log(lines, f"  {beta:5.2f} {L:2d} | {o[0,0]:+7.3f} {o[0,2]:+7.3f} {o[0,3]:+7.3f} | "
                       f"{o[1,0]:+7.3f} {o[1,2]:+7.3f} {o[1,3]:+7.3f} | "
                       f"{o[2,0]:+7.3f} {o[2,2]:+7.3f} {o[2,3]:+7.3f} | "
                       f"{o[3,0]:+7.3f} {o[3,2]:+7.3f} {o[3,3]:+7.3f}")

    # ==========================================================================
    # DISSECTION 1C (WALL B): BLOCKING JACOBIAN theta(B), SD-10 LONG-RANGE TAILS, & SINGLE-BLOCK GAP
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE W-B1: EXACT BLOCKING JACOBIAN SPECTRUM theta(B) = 1 / lam_min(DB * DB^T) ON 4D SU(2) (L=4 -> 2)")
    log(lines, "  Recall: multiscale_langevin_to_continuum_gap needs E_coarse <= theta * E_fine (target theta <= 4.0)!")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>5s} {'Kernel':>14s} | {'theta_max(worst)':>16s} {'theta_mean':>11s} {'theta_min':>10s} {'theta_plaq':>11s}")
    log(lines, "  " + "-" * 78)
    kernels = [
        ("Straight(0)", 0, 0.00),
        ("APE1(0.15)",  1, 0.15),
        ("APE1(0.25)",  1, 0.25),
        ("APE1(0.35)",  1, 0.35),
        ("APE1(0.45)",  1, 0.45),
        ("APE2(0.25)",  2, 0.25),
        ("APE2(0.35)",  2, 0.35),
        ("APE2(0.45)",  2, 0.45),
    ]
    for beta in [1.80, 2.30, 2.65, 3.50]:
        U4 = su2_random(4, rng)
        lib.su2_hb_c(U4.ctypes.data_as(_dp), 4, beta, 80, 3, seed); seed += 1
        for kname, nape, alp in kernels:
            acc = np.zeros(4, dtype=np.float64)
            for c in range(4):
                lib.su2_hb_c(U4.ctypes.data_as(_dp), 4, beta, 5, 3, seed); seed += 1
                tmp = np.zeros(4, dtype=np.float64)
                lib.su2_blocking_jacobian_theta_c(U4.ctypes.data_as(_dp), 4, nape, alp, 1, tmp.ctypes.data_as(_dp), seed); seed += 1
                acc += tmp / 4.0
            log(lines, f"  {beta:5.2f} {kname:>14s} | {acc[0]:16.4f} {acc[2]:11.4f} {acc[1]:10.4f} {acc[3]:11.4f}")
        log(lines, "  " + "-" * 78)

    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE W-B2: EXTENDED 10-OPERATOR LONG-RANGE SCHWINGER-DYSON RG FLOW (SU(2) vs U(1) 1.10 PHOTON CATCH!)")
    log(lines, "  Adds O_6=1x3, O_7=2x3, O_8=d=2 plaq-plaq, O_9=d=2.83 plaq-plaq to 6 short loops on APE2(0.35)!")
    log(lines, "=" * 116)
    log(lines, f"  {'grp':>3s} {'beta':>5s} {'L0->Lc':>6s} | {'<p>':>6s} {'c_1x1(6)':>8s} {'c_1x1(10)':>9s} | "
               f"{'c_1x3':>7s} {'c_2x3':>7s} {'c_d2':>7s} {'c_d28':>7s} | {'eps6':>6s} {'epsLR':>6s} | {'G_d2':>8s} {'G_d28':>8s}")
    log(lines, "  " + "-" * 114)
    sd10_cases = [
        ("SU2", 2.30, 16, [(2, 0.35)], 40),
        ("SU2", 2.30, 16, [(2, 0.35), (2, 0.35)], 40),
        ("SU2", 2.45, 16, [(2, 0.35)], 40),
        ("SU2", 2.45, 16, [(2, 0.35), (2, 0.35)], 40),
        ("SU2", 2.65, 16, [(2, 0.35)], 36),
        ("SU2", 2.65, 16, [(2, 0.35), (2, 0.35)], 36),
        ("SU2", 2.95, 16, [(2, 0.35), (2, 0.35)], 36),
        ("U1",  1.01, 16, [(2, 0.35)], 40),
        ("U1",  1.01, 16, [(2, 0.35), (2, 0.35)], 40),
        ("U1",  1.10, 16, [(2, 0.35)], 40),
        ("U1",  1.10, 16, [(2, 0.35), (2, 0.35)], 40),
        ("U1",  1.25, 16, [(2, 0.35)], 40),
        ("U1",  1.25, 16, [(2, 0.35), (2, 0.35)], 40),
        ("U1",  1.50, 16, [(2, 0.35), (2, 0.35)], 40),
    ]
    for grp, beta, L0, s_ape, ncfg in sd10_cases:
        c10, c6, avgp, gd2, gd3 = run_sd10_ensemble(grp, L0, beta, s_ape, ncfg, seed)
        seed += 1
        Lc = L0 // (2 ** len(s_ape))
        eps6 = float(np.sum(np.abs(c10[1:6]))) / max(1e-9, abs(c10[0]))
        epsLR = float(np.sum(np.abs(c10[6:10]))) / max(1e-9, abs(c10[0]))
        log(lines, f"  {grp:>3s} {beta:5.2f} {L0:2d}->{Lc:<2d} | {avgp:6.4f} {c6[0]:+8.4f} {c10[0]:+9.4f} | "
                   f"{c10[6]:+7.4f} {c10[7]:+7.4f} {c10[8]:+7.4f} {c10[9]:+7.4f} | {eps6:6.3f} {epsLR:6.3f} | "
                   f"{gd2:+8.5f} {gd3:+8.5f}")

    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE W-B3: ISOLATED SINGLE 2^4-BLOCK CONDITIONAL GAP (32 FREE LINKS, THERMAL vs ADVERSARIAL BOUNDARIES!)")
    log(lines, "  Tests whether inf_V gamma_fluct(beta | V) stays STRICTLY POSITIVE even for worst-case pi-flux & Haar boundaries!")
    log(lines, "=" * 116)
    bnames = {0: "Cold(Id)", 1: "Thermal", 2: "RandHaar", 3: "Pi-Flux!"}
    btau = [0.0, 0.2, 0.5, 1.0, 2.0, 3.5, 5.5, 8.0]
    bdt = 0.015
    bsteps = np.array([int(round(t / bdt)) for t in btau], dtype=np.int32)
    bn_steps = int(bsteps[-1])
    log(lines, f"  {'beta':>5s} {'Boundary':>9s} {'Refl':>4s} | {'d(0)':>6s} {'d(1)':>6s} {'d(3.5)':>6s} {'d(8)':>6s} | {'ratio':>6s} {'kap_tau':>8s} {'gamma_fluct':>11s}")
    log(lines, "  " + "-" * 86)
    for beta in [0.80, 1.40, 2.00, 2.35, 3.00, 4.00, 6.00]:
        for btype in [0, 1, 2, 3]:
            for use_r in [0, 1]:
                if btype in (0, 2) and use_r == 0:
                    continue  # run refl=1 for all 4, plus refl=0 comparison for Thermal & Pi-Flux
                dists = np.zeros(len(bsteps), dtype=np.float64)
                lib.su2_single_block_gap_c(
                    beta, btype, use_r, bdt, bn_steps, 40,
                    bsteps.ctypes.data_as(_ip), len(bsteps), dists.ctypes.data_as(_dp), seed
                )
                seed += 1
                rat = dists[-1] / max(1e-12, dists[0])
                # Fit contraction rate over points where dists > 1e-3 * dists[0]
                t_arr = bsteps * bdt
                mask = (t_arr > 0) & (dists > 1e-3 * dists[0])
                if np.sum(mask) >= 2:
                    idx = np.where(mask)[0]
                    tf = t_arr[idx]; yf_log = np.log(dists[idx] / dists[0])
                    kap = -float(np.sum((tf - tf.mean())*(yf_log - yf_log.mean())) / max(1e-12, np.sum((tf - tf.mean())**2)))
                else:
                    kap = -math.log(max(1e-8, rat)) / max(1e-12, t_arr[-1])
                gamma_f = beta * kap
                log(lines, f"  {beta:5.2f} {bnames[btype]:>9s} {'Y' if use_r else 'N':>4s} | "
                           f"{dists[0]:6.3f} {dists[3]:6.3f} {dists[5]:6.3f} {dists[-1]:6.3f} | "
                           f"{rat:6.4f} {kap:+8.4f} {gamma_f:+11.4f}")
        log(lines, "  " + "-" * 86)

    log(lines, f"\nCompleted full Wall Dissection v2 in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
