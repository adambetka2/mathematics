#!/usr/bin/env python3
"""Reproducible ymcore IR-Basin Non-Local Slack & 16^4 -> 8^4 -> 4^4 APE2(0.30) 2x RG Handoff Map.

Generates `results/ym-frontier-push/rg_handoff_and_slack.json`:
  1. Exact deterministic GMP 6j^2 (mode=2, DMAX=11, DMAX_V=13) IR-basin non-local perturbation slack
     eps_nl_max(beta_IR) = 1 / rho_max(beta_IR) - 1 across beta_IR = 0.50 .. 1.023
     (feeding SU2Separation.typed_credit_slack_stability & FiniteKRG.rg_endpoint_perturbed_kp_of_slack).
  2. 16^4 -> 8^4 -> 4^4 APE2(0.30) 2x RG blocking flow across beta = 1.50 .. 4.00 for BOTH
     4D Wilson SU(2) AND mandatory Gate-1 4D Wilson U(1) side-by-side!
"""
import json
import pathlib
import sys
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "ymcore" / "python"))
import ymcore

ymcore.init(0)


def compute_ir_slack_curve():
    max_eta = [0, 0, 0, 1, 1, 2, 3, 3, 4, 5]
    # Conservative fixed upper-bound Section-2 E, cl from certified beta=1.022 (strict upper bound for all beta <= 1.022!)
    E_ub = (1.01861, 1.03702, 1.07685)
    cl_ub = (0.01712, 0.03221, 0.18363)
    C_tup = (1.122, 1.073, 0.391)
    M_tup = (1.0072, 1.0072, 1.0440, 1.0155)
    rows = []
    for beta in [0.50, 0.65, 0.80, 0.90, 0.95, 1.00, 1.02, 1.022]:
        s3 = ymcore.section3_solve(
            beta, M_tup, C_tup, E_ub, cl_ub, max_eta,
            a_kp=0.0002, th43=0.55, th32=0.40, dmax=11, dmax_v=13,
            use_exact_k4_std=2, full_audit=True, exact_gmp_6j=True,
        )
        rho = max(s3["core_max"], s3["audit_37_max"])
        eps = (1.0 / rho - 1.0) if rho < 1.0 else 0.0
        rows.append({
            "beta_IR": beta,
            "core_max": round(s3["core_max"], 6),
            "audit_37_max": round(s3["audit_37_max"], 6),
            "rho_max": round(rho, 6),
            "eps_nl_max": round(eps, 6),
            "kt_verified": bool(s3["kt_verified"]),
            "ok_M": bool(s3["ok_M"]),
        })
        print(f"  [IR slack] beta={beta:5.3f}: rho_max={rho:.5f}, eps_nl_max=+{100*eps:.2f}% "
              f"(kt={s3['kt_verified']}, ok_M={s3['ok_M']})", flush=True)
    return rows


def compute_rg_flow_16():
    cal_betas = [0.1, 0.3, 0.5, 0.7, 0.85, 1.0, 1.25, 1.5, 1.75, 2.0, 2.25, 2.5, 3.0, 3.5, 4.0]
    su2_cal_P, su2_cal_W12, u1_cal_P = [], [], []
    lat8 = ymcore.Lattice4D(8, 8, 8, 8)
    for idx, b in enumerate(cal_betas):
        U = lat8.su2_cold()
        lat8.su2_heatbath(U, b, n_hb=25, n_or=2, seed=100 + idx, use_metal=True)
        ps, w12s = [], []
        for k in range(6):
            lat8.su2_heatbath(U, b, n_hb=3, n_or=2, seed=200 + 10 * idx + k, use_metal=True)
            wl = lat8.su2_wilson_loops(U, [(1, 1), (1, 2)])
            ps.append(wl[(1, 1)]); w12s.append(wl[(1, 2)])
        su2_cal_P.append(float(np.mean(ps))); su2_cal_W12.append(float(np.mean(w12s)))

        th = lat8.u1_cold()
        lat8.u1_metropolis(th, b, n_sweeps=35, n_or=2, seed=300 + idx)
        pu = []
        for k in range(6):
            lat8.u1_metropolis(th, b, n_sweeps=4, n_or=2, seed=400 + 10 * idx + k)
            pu.append(lat8.u1_wilson_loops(th, [(1, 1)])[(1, 1)])
        u1_cal_P.append(float(np.mean(pu)))
    lat8.close()

    def p2b_s(p):
        if p <= su2_cal_P[0]: return cal_betas[0] * max(0.0, p) / su2_cal_P[0]
        if p >= su2_cal_P[-1]: return cal_betas[-1]
        return float(np.interp(p, su2_cal_P, cal_betas))

    def p2w12_s(p):
        if p <= su2_cal_P[0]: return su2_cal_W12[0] * (max(0.0, p) / su2_cal_P[0]) ** 2
        if p >= su2_cal_P[-1]: return su2_cal_W12[-1]
        return float(np.interp(p, su2_cal_P, su2_cal_W12))

    def p2b_u(p):
        if p <= u1_cal_P[0]: return cal_betas[0] * max(0.0, p) / u1_cal_P[0]
        if p >= u1_cal_P[-1]: return cal_betas[-1]
        return float(np.interp(p, u1_cal_P, cal_betas))

    lat16 = ymcore.Lattice4D(16, 16, 16, 16)
    lat8 = ymcore.Lattice4D(8, 8, 8, 8)
    lat4 = ymcore.Lattice4D(4, 4, 4, 4)
    rows = []
    for idx, b in enumerate([1.50, 2.00, 2.25, 2.50, 3.00, 3.50, 4.00]):
        U = lat16.su2_cold()
        lat16.su2_heatbath(U, b, n_hb=30, n_or=2, seed=1000 + idx, use_metal=True)
        p0_s, p1_s, w12_1_s, p2_s, w12_2_s = [], [], [], [], []
        for k in range(6):
            lat16.su2_heatbath(U, b, n_hb=4, n_or=2, seed=1100 + 10 * idx + k, use_metal=True)
            p0_s.append(lat16.su2_wilson_loops(U, [(1, 1)])[(1, 1)])
            V1 = lat16.su2_block_2x(U, n_ape=2, alpha=0.30)
            wl1 = lat8.su2_wilson_loops(V1, [(1, 1), (1, 2)])
            p1_s.append(wl1[(1, 1)]); w12_1_s.append(wl1[(1, 2)])
            V2 = lat8.su2_block_2x(V1, n_ape=2, alpha=0.30)
            wl2 = lat4.su2_wilson_loops(V2, [(1, 1), (1, 2)])
            p2_s.append(wl2[(1, 1)]); w12_2_s.append(wl2[(1, 2)])

        th = lat16.u1_cold()
        lat16.u1_metropolis(th, b, n_sweeps=40, n_or=2, seed=2000 + idx)
        p0_u, p1_u, p2_u = [], [], []
        for k in range(6):
            lat16.u1_metropolis(th, b, n_sweeps=5, n_or=2, seed=2100 + 10 * idx + k)
            p0_u.append(lat16.u1_wilson_loops(th, [(1, 1)])[(1, 1)])
            t1 = lat16.u1_block_2x(th, n_ape=2, alpha=0.30)
            p1_u.append(lat8.u1_wilson_loops(t1, [(1, 1)])[(1, 1)])
            t2 = lat8.u1_block_2x(t1, n_ape=2, alpha=0.30)
            p2_u.append(lat4.u1_wilson_loops(t2, [(1, 1)])[(1, 1)])

        mp0s, mp1s, mp2s = float(np.mean(p0_s)), float(np.mean(p1_s)), float(np.mean(p2_s))
        mp0u, mp1u, mp2u = float(np.mean(p0_u)), float(np.mean(p1_u)), float(np.mean(p2_u))
        row = {
            "beta": b,
            "su2_P0": round(mp0s, 5), "su2_P1_8": round(mp1s, 5), "su2_beta1_eff": round(p2b_s(mp1s), 4),
            "su2_dW12_1": round(float(np.mean(w12_1_s)) - p2w12_s(mp1s), 5),
            "su2_P2_4": round(mp2s, 5), "su2_beta2_eff": round(p2b_s(mp2s), 4),
            "su2_dW12_2": round(float(np.mean(w12_2_s)) - p2w12_s(mp2s), 5),
            "u1_P0": round(mp0u, 5), "u1_P1_8": round(mp1u, 5), "u1_beta1_eff": round(p2b_u(mp1u), 4),
            "u1_P2_4": round(mp2u, 5), "u1_beta2_eff": round(p2b_u(mp2u), 4),
            "gate1_u1_flows_up": bool(mp1u > mp0u),
            "su2_flows_down": bool(mp1s < mp0s and mp2s < mp1s),
        }
        assert row["gate1_u1_flows_up"] and row["su2_flows_down"]
        rows.append(row)
        print(f"  [RG 16^4] beta={b:4.2f}: SU2 {b:.2f} -> {row['su2_beta1_eff']:.3f} -> {row['su2_beta2_eff']:.3f} "
              f"(dW12={row['su2_dW12_1']:+.4f}, {row['su2_dW12_2']:+.4f}) | "
              f"U1 {b:.2f} -> {row['u1_beta1_eff']:.3f} -> {row['u1_beta2_eff']:.3f} (UP!)", flush=True)
    lat16.close(); lat8.close(); lat4.close()
    return rows


def main():
    t0 = time.time()
    out_dir = ROOT / "results" / "ym-frontier-push"
    out_dir.mkdir(parents=True, exist_ok=True)
    ir = compute_ir_slack_curve()
    rg = compute_rg_flow_16()
    out = {
        "ir_basin_slack_curve": ir,
        "ape2_rg_flow_16_8_4": rg,
        "wall_seconds": round(time.time() - t0, 2),
    }
    out_path = out_dir / "rg_handoff_and_slack.json"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {out_path} in {out['wall_seconds']}s", flush=True)


if __name__ == "__main__":
    main()
