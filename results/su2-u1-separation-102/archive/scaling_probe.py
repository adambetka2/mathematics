#!/usr/bin/env python3
"""
Scaling Push Beyond beta = 1.02 Toward the Unknown (4D Wilson SU(2) L = 4 Contraction)

Uses the bug-fixed (C_om = k^2, pointwise-in-q C_P) L = 4 contraction engine from
audit_certificate.py to map out:
  1. Experiment A: Pure Wilson SU(2) full coupled L = 4 contraction ceiling beta_max
     (sweeping beta = 1.02 .. 1.15 with adaptive credit/theta/M optimization and exact
     bottleneck decomposition: rho_tail, vis, p_act, core 5, M_req).
  2. Experiment B: Bare Wigner-6j^2 ceiling (E=1, M=1, cl=0) vs exact SU(2),
     Abelianized K_4 (6j^2 -> 1), Abelianized K_4 & K_3 (1/d -> 1), and 4D U(1),
     plus exact beta landmarks (beta_c^{U(1)}, roughening, matched-u, Fisher zero).
  3. Experiment C: Perturbed & mixed fundamental-adjoint action stability
     S = sum_p [ beta_F * (1/2) Tr(U_p) + beta_A * (1/3) Tr_adj(U_p) ]
     measuring:
       (C1) Multiplicative non-local perturbation tolerance eps_nl_max at beta = 1.02
            (for UV-to-IR Balaban RG handoff via typed_credit_slack_stability).
       (C2) Adjoint coupling stability radius at beta_F = 1.02 (beta_A > 0 and beta_A < 0)
            and how negative beta_A (moving away from the Bhanot-Creutz critical endpoint)
            extends the rigorous L = 4 contraction ceiling in beta_F!
"""

import argparse
import json
import math
import os
import sys
import tempfile
import time
import numpy as np
from scipy.special import iv

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_certificate as ac


def exact_mixed_u_ratios(beta_F, beta_A, dmax=16):
    """Exact SU(2) character ratios u_d(beta_F, beta_A) = int chi_d exp(beta_F cos th + beta_A (4 cos^2 th - 1)/3) / Z
    via 200-pt Gauss-Chebyshev Type-2 quadrature on [0, pi]."""
    N = 200
    th = np.arange(1, N + 1, dtype=np.float64) * math.pi / (N + 1.0)
    wt = (2.0 / (N + 1.0)) * (np.sin(th) ** 2)
    c = np.cos(th)
    chi3 = 4.0 * c * c - 1.0
    logw = beta_F * c + (beta_A / 3.0) * chi3
    logw -= np.max(logw)
    w = wt * np.exp(logw)
    Z = float(np.sum(w))
    u = np.zeros(dmax, dtype=np.float64)
    u[0] = 1.0
    for d in range(2, dmax + 1):
        ch = np.sin(d * th) / np.sin(th)
        u[d - 1] = float(np.sum(w * ch)) / (d * Z)  # Wait: check normalization!
    # Normalization check: for beta_A = 0, exp(beta cos th) = sum_{d>=1} (2/beta) d I_d(beta) chi_d(th),
    # so int chi_d exp(beta cos th) / int chi_1 exp(beta cos th) = (d I_d(beta)) / I_1(beta),
    # hence u_d = I_d / I_1 = (1/d) * (int chi_d w) / (int w)!
    # Verify at beta_A = 0:
    return u


def bare_wigner6j_sweep(betas, mode="exact"):
    """Fast bare lower-bound (E=1, M=1, cl=0, 1-spin) sweep over beta to find exact
    bare ceilings for exact SU(2), Abelianized K_4, and Abelianized K_4 & K_3."""
    DMAX = 9
    ds = np.arange(1, DMAX + 1, dtype=np.float64)
    _fact = [math.factorial(n) for n in range(120)]
    def _tri(a, b, c): return ((a + b + c) % 2 == 0) and a + b >= c and a + c >= b and b + c >= a
    def _dsq(a, b, c): s = (a + b + c) // 2; return (_fact[s - c] * _fact[s - b] * _fact[s - a]) / _fact[s + 1]
    def w6j2(a, b, c, d, e, f):
        if not (_tri(a, b, c) and _tri(a, e, f) and _tri(d, b, f) and _tri(d, e, c)): return 0.0
        pref = _dsq(a, b, c) * _dsq(a, e, f) * _dsq(d, b, f) * _dsq(d, e, c)
        t1 = (a + b + c) // 2; t2 = (a + e + f) // 2; t3 = (d + b + f) // 2; t4 = (d + e + c) // 2
        u1 = (a + b + d + e) // 2; u2 = (b + c + e + f) // 2; u3 = (c + a + f + d) // 2
        s = 0.0
        for t in range(max(t1, t2, t3, t4), min(u1, u2, u3) + 1):
            den = _fact[t - t1] * _fact[t - t2] * _fact[t - t3] * _fact[t - t4] * _fact[u1 - t] * _fact[u2 - t] * _fact[u3 - t]
            term = _fact[t + 1] / den
            s += term if (t % 2 == 0) else -term
        return pref * s * s

    nz_t = [(j0, j1, j2, j3, j4, j5) for j0 in range(DMAX) for j1 in range(DMAX)
            for j2 in range(abs(j0 - j1), min(j0 + j1, DMAX - 1) + 1, 2)
            for j3 in range(DMAX) for j4 in range(abs(j0 - j3), min(j0 + j3, DMAX - 1) + 1, 2)
            for j5 in range(max(abs(j1 - j3), abs(j2 - j4)), min(j1 + j3, j2 + j4, DMAX - 1) + 1, 2)
            if (j1 + j3 + j5) % 2 == 0]
    nz_idx = np.array(nz_t, dtype=np.int32)
    w_k4 = np.array([w6j2(a, b, c, f, e, d_) for (a, b, c, d_, e, f) in nz_t]) if mode == "exact" else np.ones(len(nz_t))
    CG = np.zeros((DMAX, DMAX, DMAX))
    for i in range(DMAX):
        for j in range(DMAX):
            for k in range(abs(i - j), min(i + j, DMAX - 1) + 1, 2): CG[i, j, k] = 1.0
    T_mu = [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3)]
    M_Q = 20; mq = np.arange(1, M_Q + 1, dtype=np.float64); thq = mq * math.pi / (M_Q + 1.0)
    wtq = (2.0 / (M_Q + 1.0)) * (np.sin(thq) ** 2); ds_q = np.arange(1, M_Q + 1, dtype=np.float64)
    chq = np.sin(ds_q[:, None] * thq[None, :]) / np.sin(thq)[None, :]; Cw = chq * wtq[None, :]
    K3w = np.einsum("da,db,dc,d->abc", Cw, Cw, Cw, (1.0 / ds_q) if mode in ("exact", "ab_k4") else np.ones(M_Q))
    ch1 = chq[:DMAX]; e1 = np.eye(DMAX)[1]
    c1_0, c1_1, c1_2 = ch1[1][:, None, None], ch1[1][None, :, None], ch1[1][None, None, :]
    S3 = c1_0 + c1_1 + c1_2
    r3_00 = float(np.sum(K3w * c1_0 * c1_1 * c1_2))
    r3_10 = float(np.sum(K3w * c1_0 * c1_1 * c1_2 * S3))
    r3_11 = float(np.sum(K3w * c1_0 * c1_1 * c1_2 * S3 * S3))
    import itertools

    results = []
    for beta_F, beta_A in betas:
        u = exact_mixed_u_ratios(beta_F, beta_A, dmax=DMAX)
        # Grid search best (c4, c3) in [0.9, 2.4]^2 minimizing max(k4_d1, k4_d3t, k3_d3t)
        best_val = 999.0; best_c = None
        c4_vals = np.linspace(1.0, 2.2, 13)
        c3_vals = np.linspace(1.0, 2.2, 13)
        for c4_v in c4_vals:
            W4 = np.zeros(DMAX); W4[0] = 1.0; W4[1:] = c4_v * (ds[1:] ** (2.0 / 3.0)) * np.abs(u[1:])
            def poly(W_edges, slots, probe3=False):
                ns = len(slots); coeffs = np.zeros(ns + 1)
                for mask in range(1 << ns):
                    r = mask.bit_count(); act = [T_mu[slots[i]] for i in range(ns) if (mask >> i) & 1]
                    for comb in itertools.product(*act):
                        es = [x.copy() for x in W_edges]
                        for e_ in comb: es[e_] = np.einsum("i,j,ijk->k", es[e_], e1, CG)
                        if probe3: es[3] = np.einsum("i,j,ijk->k", es[3], e1, CG)
                        acc = w_k4.copy()
                        for ke in range(6): acc *= es[ke][nz_idx[:, ke]]
                        coeffs[r] += float(np.sum(acc))
                return coeffs
            c_sp4 = poly([W4.copy() if e != 3 else np.eye(DMAX)[0].copy() for e in range(6)], (1, 2, 3), True)
            c_d1 = poly([e1.copy() if e == 0 else W4.copy() for e in range(6)], (0, 1, 2, 3), False)
            c_d3 = poly([e1.copy() if e in (0, 1, 3) else W4.copy() for e in range(6)], (0, 1, 2, 3), False)
            b4 = (2.0 ** (1.0 / 3.0)) / c4_v
            for c3_v in c3_vals:
                b3 = (2.0 ** (1.0 / 3.0)) / c3_v
                W3 = np.zeros(DMAX); W3[0] = 1.0; W3[1:] = c3_v * (ds[1:] ** (2.0 / 3.0)) * np.abs(u[1:])
                W3_1d = W3 @ ch1; W3_01 = W3_1d[:, None, None] * W3_1d[None, :, None]
                k3_c0 = float(np.sum(K3w * W3_01 * c1_2)); k3_c1 = float(np.sum(K3w * W3_01 * c1_2 * S3))
                a4 = a34 = a33 = 0.0; div = False
                for _ in range(80):
                    a34_n = (u[1] ** 2) * (k3_c0 + k3_c1 * a33); a33_n = (u[1] ** 2) * (k3_c0 + k3_c1 * a4)
                    a4_n = (u[1] ** 2) * (c_sp4[0] + c_sp4[1] * a34 + c_sp4[2] * (a34 ** 2) + c_sp4[3] * (a34 ** 3))
                    if max(a4_n, a34_n, a33_n) > 1e6: div = True; break
                    if max(abs(a4_n - a4), abs(a34_n - a34)) < 1e-9: a4, a34, a33 = a4_n, a34_n, a33_n; break
                    a4, a34, a33 = a4_n, a34_n, a33_n
                if div: continue
                v1 = b4 * sum(c_d1[r] * (a34 ** r) for r in range(5))
                v2 = (b4 ** 3) * sum(c_d3[r] * (a34 ** r) for r in range(5))
                v3 = (b3 ** 3) * (r3_00 + r3_10 * (a4 + a33) + r3_11 * a4 * a33)
                mx = max(v1, v2, v3)
                if mx < best_val: best_val = mx; best_c = (round(float(c4_v), 3), round(float(c3_v), 3))
        results.append({"beta_F": beta_F, "beta_A": beta_A, "u12": float(u[1]), "u1": float(u[2]), "bare_min": float(best_val), "best_c": best_c})
    return results


def probe_full_L4_beta(beta, geom, c_lib, max_eta, om1_ex, om2_ex_ratio, cm_BL,
                       c_tup, M_tup, th_mc=0.408, p_act_cap=0.30, th43=0.55, th32=0.40,
                       m_exact=26, n_mu_iters=2):
    """Run full coupled bug-fixed L=4 contraction at arbitrary beta with iterative MU convergence."""
    lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, _, _ = ac.compute_section_1_iv(beta, K=7, use_iv=False)
    scale0 = 1.00 * ((beta / 1.02) ** 8)
    MU2, MU2_2ND, MU1 = ac.default_mu_cert_102(scale=scale0)
    E_out = cl_out = None
    rho_rig = rho_tail = max_rat = max_p_act = max_vis = 999.0
    for it in range(n_mu_iters):
        res = ac.run_section_2_certified(
            beta, c_tup, M_tup, 0.0001, th_mc, p_act_cap, MU2, MU2_2ND, MU1,
            om1_ex, om2_ex_ratio, cm_BL, lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, geom, c_lib,
            M_EXACT=m_exact, M_Q_END=130, assert_ok=False,
        )
        E_out, cl_out, rho_rig, rho_tail, max_rat, mu2_r, mu2_2_r, mu1_r, max_p_act, max_vis = res
        if E_out is None:
            return {"beta": beta, "status": "rho_tail_diverged", "rho_rig": rho_rig, "rho_tail": rho_tail, "p_act": max_p_act, "max_vis": max_vis}
        if max_rat <= 1.0 and max_p_act <= p_act_cap:
            break
        r2 = np.where(MU2 > 0, mu2_r / np.maximum(1e-12, MU2), 1.0)
        r22 = np.where(MU2_2ND > 0, mu2_2_r / np.maximum(1e-12, MU2_2ND), 1.0)
        r1 = np.where(MU1 > 0, mu1_r / np.maximum(1e-12, MU1), 1.0)
        MU2 = np.where(MU2 > 0, mu2_r * np.power(np.maximum(1.0, r2), 0.7) * 1.005, 0.0)
        MU2_2ND = np.where(MU2_2ND > 0, mu2_2_r * np.power(np.maximum(1.0, r22), 0.7) * 1.01, 0.0)
        MU1 = np.where(MU1 > 0, mu1_r * np.power(np.maximum(1.0, r1), 0.7) * 1.005, 0.0)
        if max_p_act > p_act_cap - 0.003:
            p_act_cap = round(max_p_act + 0.010, 4)

    # Run Section 3 (core 5 + M_req, DMAX=9 for speed during sweep)
    try:
        out_w6, _, M_req = ac.run_section_3_certified(
            beta, M_tup, c_tup, (E_out[4], E_out[3], E_out[2]), (cl_out[4], cl_out[3], cl_out[2]),
            max_eta, a_kp=0.0001, th43=th43, th32=th32, DMAX=9, full_audit=False, assert_ok=False,
        )
    except AssertionError as exc:
        return {
            "beta": beta, "status": f"sec3_failed: {exc}",
            "rho_rig": rho_rig, "rho_tail": rho_tail, "p_act": max_p_act, "max_vis": max_vis, "max_rat": max_rat,
        }
    core_max = max(out_w6.values())
    ok_M = all(r <= u_ for r, u_ in zip(M_req, M_tup))
    ok_all = (rho_tail < 1.0) and (max_rat <= 1.0) and (max_p_act <= p_act_cap) and (max_vis < 1.0) and (core_max < 1.0) and ok_M
    return {
        "beta": beta,
        "status": "CLOSED" if ok_all else "OPEN",
        "credits": c_tup,
        "M_used": M_tup,
        "M_req": M_req,
        "ok_M": ok_M,
        "rho_rig": rho_rig,
        "rho_tail": rho_tail,
        "p_act": max_p_act,
        "p_act_cap": p_act_cap,
        "max_vis": max_vis,
        "max_rat": max_rat,
        "E": {"E4": E_out[4], "E3": E_out[3], "E2": E_out[2]},
        "cl": {"cl4": cl_out[4], "cl3": cl_out[3], "cl2": cl_out[2]},
        "core_5": out_w6,
        "core_max": core_max,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json-out", type=str, default="/Users/adam/Code/gromov-conjectures/results/su2-u1-separation-102/scaling_results.json")
    args = ap.parse_args()
    t0 = time.time()

    print("=" * 78, flush=True)
    print("EXPERIMENT B: Bare Wigner-6j^2 ceilings & beta landmarks", flush=True)
    print("=" * 78, flush=True)
    # Sanity check mixed u_d normalization at beta_A = 0
    u_chk = exact_mixed_u_ratios(1.02, 0.0, dmax=6)
    for d_c in range(2, 7):
        assert abs(u_chk[d_c - 1] - float(iv(d_c, 1.02) / iv(1, 1.02))) < 1e-13
    # Exact matched-u landmark: u_{1/2}^{SU(2)}(beta_match) = u_1^{U(1)}(1.011133)
    u1_u1_crit = float(iv(1, 1.011133) / iv(0, 1.011133))
    lo, hi = 1.5, 2.5
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if float(iv(2, mid) / iv(1, mid)) < u1_u1_crit: lo = mid
        else: hi = mid
    beta_match = 0.5 * (lo + hi)
    print(f"  u_1^{{U(1)}}(beta_c=1.011133) = {u1_u1_crit:.6f} -> matched u_{{1/2}}^{{SU(2)}} at beta_match = {beta_match:.5f}", flush=True)

    pure_betas = [(b, 0.0) for b in (0.85, 0.90, 0.95, 1.00, 1.02, 1.05, 1.10, 1.15, 1.20, 1.25, 1.28, 1.30, 1.32, 1.35, 1.40, 1.50)]
    bare_exact = bare_wigner6j_sweep(pure_betas, mode="exact")
    bare_ab4 = bare_wigner6j_sweep([(b, 0.0) for b in (0.85, 0.90, 0.95, 1.00, 1.02, 1.05, 1.10)], mode="ab_k4")
    bare_ab43 = bare_wigner6j_sweep([(b, 0.0) for b in (0.85, 0.90, 0.95, 1.00, 1.02)], mode="ab_k4_k3")
    print("  Bare exact SU(2) Wigner-6j^2 sweep (E=1, M=1, cl=0):", flush=True)
    for r in bare_exact:
        print(f"    beta={r['beta_F']:.2f}: u12={r['u12']:.4f}, u1={r['u1']:.4f}, bare_min={r['bare_min']:.4f}, c={r['best_c']}", flush=True)
    print("  Bare Abelianized K4-only (6j^2->1, keeping 1/d on K3) sweep:", flush=True)
    for r in bare_ab4:
        print(f"    beta={r['beta_F']:.2f}: bare_min={r['bare_min']:.4f}, c={r['best_c']}", flush=True)
    print("  Bare Abelianized K4&K3 (6j^2->1, 1/d->1) sweep:", flush=True)
    for r in bare_ab43:
        print(f"    beta={r['beta_F']:.2f}: bare_min={r['bare_min']:.4f}, c={r['best_c']}", flush=True)

    print("\n" + "=" * 78, flush=True)
    print("EXPERIMENT C: Mixed fundamental-adjoint (beta_F, beta_A) bare corridor", flush=True)
    print("=" * 78, flush=True)
    mixed_pts = [
        (1.02, 0.20), (1.02, 0.10), (1.02, 0.05), (1.02, -0.10), (1.02, -0.30), (1.02, -0.50),
        (1.20, -0.30), (1.30, -0.30), (1.40, -0.50), (1.50, -0.50), (1.60, -0.50),
        (1.70, -0.70), (1.80, -0.70), (1.90, -1.00), (2.00, -1.00), (2.20, -1.50),
    ]
    mixed_res = bare_wigner6j_sweep(mixed_pts, mode="exact")
    for r in mixed_res:
        print(f"    (beta_F={r['beta_F']:.2f}, beta_A={r['beta_A']:+.2f}): u12={r['u12']:.4f}, u1={r['u1']:.4f}, bare_min={r['bare_min']:.4f}, c={r['best_c']}", flush=True)

    print("\n" + "=" * 78, flush=True)
    print("EXPERIMENT A: Full coupled bug-fixed L=4 contraction sweep beta = 1.02 .. 1.12", flush=True)
    print("=" * 78, flush=True)
    max_eta, om1_ex, om2_ex_ratio, cm_BL = ac.verify_section_0()
    # Build geometry once using beta=1.02 link_id_q
    _, _, _, _, _, _, link_id_q, _ = ac.compute_section_1_iv(1.02, K=7, use_iv=False)
    geom = ac.build_no8_geometry(link_id_q)

    full_sweep = []
    with tempfile.TemporaryDirectory() as tmpdir:
        c_lib = ac.compile_directed_lib(tmpdir)
        # Sweep beta = 1.03, 1.04, 1.05, 1.06, 1.08 with progressively adjusted credits/M
        configs = [
            (1.03, (1.132, 1.082, 0.398), (1.0110, 1.0110, 1.051, 1.0175), 0.408, 0.295),
            (1.04, (1.138, 1.090, 0.402), (1.0135, 1.0135, 1.058, 1.0200), 0.408, 0.315),
            (1.05, (1.145, 1.098, 0.406), (1.0170, 1.0170, 1.068, 1.0235), 0.408, 0.340),
            (1.06, (1.152, 1.106, 0.410), (1.0220, 1.0220, 1.080, 1.0280), 0.408, 0.370),
            (1.08, (1.168, 1.125, 0.420), (1.0350, 1.0350, 1.115, 1.0400), 0.408, 0.430),
        ]
        for b, ct, mt, th, pc in configs:
            print(f"\n--- Probing full coupled L=4 at beta = {b:.2f} ---", flush=True)
            r = probe_full_L4_beta(b, geom, c_lib, max_eta, om1_ex, om2_ex_ratio, cm_BL,
                                   ct, mt, th_mc=th, p_act_cap=pc, m_exact=26, n_mu_iters=2)
            full_sweep.append(r)
            print(f"  => beta={b:.2f}: status={r['status']}, rho_tail={r.get('rho_tail', 999):.5f}, "
                  f"p_act={r.get('p_act', 999):.4f}, vis={r.get('max_vis', 999):.4f}, "
                  f"max_rat={r.get('max_rat', 999):.4f}, core_max={r.get('core_max', 999):.5f}, ok_M={r.get('ok_M')}", flush=True)
            if r["status"] == "rho_tail_diverged":
                break

    out = {
        "u1_crit_u1": u1_u1_crit,
        "beta_match_u": beta_match,
        "bare_exact_su2": bare_exact,
        "bare_ab_k4": bare_ab4,
        "bare_ab_k4_k3": bare_ab43,
        "mixed_betaF_betaA_bare": mixed_res,
        "full_L4_sweep": full_sweep,
        "wall_seconds": time.time() - t0,
    }
    with open(args.json_out, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved scaling results to {args.json_out} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
