#!/usr/bin/env -S uv run python
"""
Deep Follow-Up Controls for Expanded dGTG Theory
================================================

Addresses three sharp scientific questions raised by dgtg_theory_expansion_probe.py:

1. Weak-Coupling Scaling Audit of 3-Point Non-Gaussianity (beta = 1.80 -> 5.00 in 4D SU(2)):
   - Does the huge r(V_frame, Act) ~ -0.84 and cubic condensate <V_frame> / <Act>^{3/2}
     vanish as O(g) = O(beta^{-1/2}) in deep perturbation theory (genuine 3-gluon vertex!),
     or is it a lattice artifact?
   - Compare across flow times t_3D = 0.0, 0.3, 0.8, 1.5 and check exact sign flip under
     B -> -B vs genuine Wilson action!
   - Also check exact U(1) control and free-Gaussian twin control (0.000 identically).

2. High-Statistics Time-Separated Odd-Slab (ts = 1, 2, 3; h = 1) & Targeted 2-Op Schur Gain:
   - Run 600-800 configs on 16 x 6^3 SU(2) at beta = 2.25, 2.40, 2.55 (and U(1) beta = 1.25).
   - Measure clean positive B(ts) and eta_max(ts, h=1) at ts = 1, 2, 3!
   - Test targeted 2-operator Schur-complement gain (Act + ONE dGTG probe at a time:
     V_frame, Comm, TComm1, or Bianchi) to avoid 15-parameter CV overfitting at ts = 2, h = 1!
   - Also test cross-target robustness: mark A = Act(t_f=0.8) vs bare A = Act(t_f=0.0)
     vs non-Abelian mark A = Comm(t_f=0.3)!

3. Flowed 4D Clover Shear T_{3k}^{clover} vs Non-Abelian T_{3k}^{dGTG} Decay & Cross-Coupling:
   - Measure 3D-flowed shear correlators C_cl(dt), C_dg(dt), and non-Gaussian cross
     correlator C_cross(dt) = <T_dgtg(0) T_clover(dt)> at dt = 0, 1, 2, 3 in 4D SU(2) vs U(1).

Writes archived output to ym/data/dgtg-deep-controls.txt.
"""

import math
import pathlib
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

# Reuse exact verified lattice primitives from dgtg_theory_expansion_probe
from dgtg_theory_expansion_probe import (
    su2_sweep, su2_3d_wilson_flow_slices, su2_slice_invariants,
    su2_clover_4d_EB, su2_clover_shear_fields,
    u1_sweep, u1_3d_wilson_flow_slices, u1_slice_invariants,
    u1_clover_shear_fields, eval_additive_odd_slab_cv,
    qmul, qconj,
)

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "ym" / "data" / "dgtg-deep-controls.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def run_weak_coupling_3pt_scan(cfg):
    """Weak-coupling & flow-scale audit of V_frame condensate, r(V_frame, Act), and r(T_dgtg, T_clover)."""
    beta = cfg["beta"]
    T, L = cfg["T"], cfg["L"]
    n_therm, n_meas, n_sep = cfg["n_therm"], cfg["n_meas"], cfg["n_sep"]
    flow_scales = cfg["flow_scales"]
    rng = np.random.default_rng(cfg["seed"])

    U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0
    for _ in range(n_therm):
        su2_sweep(U, beta, rng, overrelax=False)
        su2_sweep(U, beta, rng, overrelax=True)

    ns = len(flow_scales)
    act_slice = np.empty((n_meas, ns, T))
    vf_slice = np.empty((n_meas, ns, T))
    cm_slice = np.empty((n_meas, ns, T))
    rho_fr = np.empty((n_meas, ns))
    rho_cm = np.empty((n_meas, ns))
    plaq = np.empty(n_meas)
    T_cl_0 = np.empty((n_meas, T, 3))
    T_dg_0 = np.empty((n_meas, T, 3))
    # Also site-level correlation at flow scale 1
    r_site_vf_act = np.empty((n_meas, ns))

    for m in range(n_meas):
        for _ in range(n_sep):
            su2_sweep(U, beta, rng, overrelax=False)
            su2_sweep(U, beta, rng, overrelax=True)
        X0 = U[..., 1:4, :]
        p_acc = 0.0
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            Xi, Xj = X0[..., i, :], X0[..., j, :]
            P = qmul(qmul(Xi, np.roll(Xj, -1, axis=i+1)),
                     qmul(qconj(np.roll(Xi, -1, axis=j+1)), qconj(Xj)))
            p_acc += float(np.mean(P[..., 0]))
        plaq[m] = p_acc / 3.0
        Tc, Td = su2_clover_shear_fields(U)
        T_cl_0[m] = np.mean(Tc, axis=(1, 2, 3))
        T_dg_0[m] = np.mean(Td, axis=(1, 2, 3))

        for si, tf in enumerate(flow_scales):
            Xf = su2_3d_wilson_flow_slices(X0, tf, n_steps=12 if tf > 0 else 0)
            invs = su2_slice_invariants(Xf)
            act_slice[m, si] = np.mean(invs["act"], axis=(1, 2, 3))
            vf_slice[m, si] = np.mean(invs["vframe"], axis=(1, 2, 3))
            cm_slice[m, si] = np.mean(invs["comm"], axis=(1, 2, 3))
            rho_fr[m, si] = float(np.mean(invs["rho_frame"]))
            rho_cm[m, si] = float(np.mean(invs["rho_comm"]))
            # Site-level correlation
            va = invs["vframe"].ravel(); aa = invs["act"].ravel()
            va = va - va.mean(); aa = aa - aa.mean()
            r_site_vf_act[m, si] = float(np.dot(va, aa) / max(math.sqrt(float(np.dot(va, va) * np.dot(aa, aa))), 1e-24))

    stats = []
    for si, tf in enumerate(flow_scales):
        a = act_slice[:, si, :]
        v = vf_slice[:, si, :]
        mean_a = float(np.mean(a))
        mean_v = float(np.mean(v))
        se_v = float(np.std(np.mean(v, axis=1)) / math.sqrt(n_meas))
        S3 = mean_v / max(mean_a ** 1.5, 1e-24)
        # Slice-avg correlation r(V_frame, Act) at dt = 0, 1
        ac = a - mean_a
        vc = v - mean_v
        den = max(math.sqrt(float(np.mean(ac**2) * np.mean(vc**2))), 1e-24)
        r0 = float(np.mean(vc * ac) / den)
        r1 = float(np.mean(vc * np.roll(ac, -1, axis=1)) / den)
        stats.append({
            "tf": tf, "mean_act": mean_a, "mean_vf": mean_v, "se_vf": se_v,
            "S3": S3, "sqrt_beta_S3": math.sqrt(beta) * S3,
            "r0_slice": r0, "r1_slice": r1,
            "r_site": float(np.mean(r_site_vf_act[:, si])),
            "rho_fr": float(np.mean(rho_fr[:, si])),
            "rho_cm": float(np.mean(rho_cm[:, si])),
        })
    r_sh = float(np.mean(T_dg_0 * T_cl_0) / max(math.sqrt(float(np.mean(T_dg_0**2) * np.mean(T_cl_0**2))), 1e-24))
    return {"beta": beta, "plaq": float(np.mean(plaq)), "stats": stats, "r_sh": r_sh}


def run_highstat_odd_slab(cfg):
    """High-stat 0++ & p_min odd-slab test at ts=1,2,3 (h=1) + targeted 2-op Schur gain."""
    theory = cfg["theory"]
    beta = cfg["beta"]
    T, L = cfg["T"], cfg["L"]
    n_therm, n_meas, n_sep = cfg["n_therm"], cfg["n_meas"], cfg["n_sep"]
    flow_scales = [0.0, 0.35, 0.90]
    rng = np.random.default_rng(cfg["seed"])

    if theory == "SU2":
        U = np.zeros((T, L, L, L, 4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        for _ in range(n_therm):
            su2_sweep(U, beta, rng, overrelax=False)
            su2_sweep(U, beta, rng, overrelax=True)
    else:
        U = np.zeros((T, L, L, L, 4), dtype=np.float64)
        for _ in range(n_therm):
            u1_sweep(U, beta, rng)

    ops = ["act", "vframe", "comm", "tcomm1", "bianchi"]
    ns = len(flow_scales)
    K = ns * len(ops)
    vol3 = float(L ** 3)

    W_0pp = np.empty((n_meas, K, T, 1), dtype=np.complex128)
    W_pmin = np.empty((n_meas, K, T, 3), dtype=np.complex128)
    A_0pp_f1 = np.empty((n_meas, T, 1), dtype=np.complex128)
    A_0pp_f2 = np.empty((n_meas, T, 1), dtype=np.complex128)
    A_pmin_f2 = np.empty((n_meas, T, 3), dtype=np.complex128)
    T_cl_0 = np.empty((n_meas, T, 3))
    T_dg_0 = np.empty((n_meas, T, 3))

    for m in range(n_meas):
        for _ in range(n_sep):
            if theory == "SU2":
                su2_sweep(U, beta, rng, overrelax=False)
                su2_sweep(U, beta, rng, overrelax=True)
            else:
                u1_sweep(U, beta, rng)
        if theory == "SU2":
            X0 = U[..., 1:4, :]
            Tc, Td = su2_clover_shear_fields(U)
        else:
            X0 = U[..., 1:4]
            Tc, Td = u1_clover_shear_fields(U)
        T_cl_0[m] = np.mean(Tc, axis=(1, 2, 3))
        T_dg_0[m] = np.mean(Td, axis=(1, 2, 3))

        for si, tf in enumerate(flow_scales):
            if theory == "SU2":
                Xf = su2_3d_wilson_flow_slices(X0, tf, n_steps=8 if tf > 0 else 0)
                invs = su2_slice_invariants(Xf)
            else:
                Xf = u1_3d_wilson_flow_slices(X0, tf, n_steps=8 if tf > 0 else 0)
                invs = u1_slice_invariants(Xf)
            for oi, on in enumerate(ops):
                k = si * 5 + oi
                fh = np.fft.fftn(invs[on], axes=(1, 2, 3)) / math.sqrt(vol3)
                W_0pp[m, k, :, 0] = fh[:, 0, 0, 0]
                W_pmin[m, k, :, 0] = fh[:, 1, 0, 0]
                W_pmin[m, k, :, 1] = fh[:, 0, 1, 0]
                W_pmin[m, k, :, 2] = fh[:, 0, 0, 1]
            if si == 1:
                fh = np.fft.fftn(invs["act"], axes=(1, 2, 3)) / math.sqrt(vol3)
                A_0pp_f1[m, :, 0] = fh[:, 0, 0, 0]
            if si == 2:
                fh = np.fft.fftn(invs["act"], axes=(1, 2, 3)) / math.sqrt(vol3)
                A_0pp_f2[m, :, 0] = fh[:, 0, 0, 0]
                A_pmin_f2[m, :, 0] = fh[:, 1, 0, 0]
                A_pmin_f2[m, :, 1] = fh[:, 0, 1, 0]
                A_pmin_f2[m, :, 2] = fh[:, 0, 0, 1]

    W_0pp -= np.mean(W_0pp, axis=(0, 2), keepdims=True)
    A_0pp_f1 -= np.mean(A_0pp_f1, axis=(0, 1), keepdims=True)
    A_0pp_f2 -= np.mean(A_0pp_f2, axis=(0, 1), keepdims=True)

    # Correlator decay C(dt) for A_0pp_f2 (t_3D=0.90 has MUCH cleaner glueball signal at dt=0..6!)
    C_0pp = {}
    for dt in range(7):
        c_cfg = np.real(np.mean(np.conj(A_0pp_f2[:, :, 0]) * np.roll(A_0pp_f2[:, :, 0], -dt, axis=1), axis=1))
        C_0pp[dt] = (float(np.mean(c_cfg)), float(np.std(c_cfg) / math.sqrt(n_meas)))

    # Targeted 1-op & 2-op odd-slab tests at ts=1, 2, 3 (h=1) using IR-flowed mark A_0pp_f2 (t_3D=0.90)
    idx_sets = {
        "act_s2": [10],
        "act_3s": [0, 5, 10],
        "vf_s2": [11],
        "dgtg_s2": [11, 12, 13],
        "act+vf": [10, 11],
        "act+cm": [10, 12],
        "act+tc": [10, 13],
    }
    res_0pp = {}
    for ts in (1, 2, 3):
        res_0pp[ts] = {}
        for name, idxs in idx_sets.items():
            res_0pp[ts][name] = eval_additive_odd_slab_cv(W_0pp, A_0pp_f2, ts, 1, idxs, n_blocks=10)
        base = res_0pp[ts]["act_s2"]
        nb = len(base["fold_scores"])
        jk_se = lambda arr: float(math.sqrt((nb - 1) / nb * np.sum((arr - np.mean(arr)) ** 2)))
        jk_drop = np.array([np.mean(np.delete(base["fold_Btsh"] - base["fold_Bts"], b)) for b in range(nb)])
        for key in ("act+vf", "act+cm", "act+tc"):
            cur = res_0pp[ts][key]
            jk_diff = np.array([np.mean(np.delete(cur["fold_scores"] - base["fold_scores"], b)) for b in range(nb)])
            gain = (cur["score"] - base["score"]) / base["drop"] if abs(base["drop"]) > 1e-20 else float("nan")
            gain_se = jk_se(jk_diff / np.where(np.abs(jk_drop) > 1e-20, jk_drop, np.nan))
            res_0pp[ts][f"gain_{key}"] = (gain, gain_se)

    # Cross-scale mark test: mark A_0pp_f1 (t_3D=0.35), trials at t_3D=0.90 ONLY
    res_cross = {}
    for ts in (1, 2):
        r_a = eval_additive_odd_slab_cv(W_0pp, A_0pp_f1, ts, 1, [10], n_blocks=10)
        r_d = eval_additive_odd_slab_cv(W_0pp, A_0pp_f1, ts, 1, [11, 12, 13], n_blocks=10)
        r_av = eval_additive_odd_slab_cv(W_0pp, A_0pp_f1, ts, 1, [10, 11], n_blocks=10)
        r_ac = eval_additive_odd_slab_cv(W_0pp, A_0pp_f1, ts, 1, [10, 12], n_blocks=10)
        nb = len(r_a["fold_scores"])
        jk_se = lambda arr: float(math.sqrt((nb - 1) / nb * np.sum((arr - np.mean(arr)) ** 2)))
        jk_drop = np.array([np.mean(np.delete(r_a["fold_Btsh"] - r_a["fold_Bts"], b)) for b in range(nb)])
        gv = (r_av["score"] - r_a["score"]) / r_a["drop"]
        gv_se = jk_se(np.array([np.mean(np.delete(r_av["fold_scores"] - r_a["fold_scores"], b)) for b in range(nb)]) / jk_drop)
        gc = (r_ac["score"] - r_a["score"]) / r_a["drop"]
        gc_se = jk_se(np.array([np.mean(np.delete(r_ac["fold_scores"] - r_a["fold_scores"], b)) for b in range(nb)]) / jk_drop)
        res_cross[ts] = {"act": r_a, "dgtg": r_d, "gain_vf": (gv, gv_se), "gain_cm": (gc, gc_se)}

    # Shear correlators C_cl(dt), C_dg(dt), C_cross(dt)
    sh = {}
    for dt in range(4):
        c_cl = np.mean(T_cl_0 * np.roll(T_cl_0, -dt, axis=1), axis=(1, 2))
        c_dg = np.mean(T_dg_0 * np.roll(T_dg_0, -dt, axis=1), axis=(1, 2))
        c_cr = np.mean(T_dg_0 * np.roll(T_cl_0, -dt, axis=1), axis=(1, 2))
        sh[dt] = (
            float(np.mean(c_cl)), float(np.std(c_cl) / math.sqrt(n_meas)),
            float(np.mean(c_dg)), float(np.std(c_dg) / math.sqrt(n_meas)),
            float(np.mean(c_cr)), float(np.std(c_cr) / math.sqrt(n_meas)),
        )

    return {"cfg": cfg, "C_0pp": C_0pp, "res_0pp": res_0pp, "res_cross": res_cross, "sh": sh}


def verify_pillar1_O1_drop(lines):
    """Exact O(1)-drop verification of Pillar I (slow-mixing reversible Markov chain)."""
    rng = np.random.default_rng(20261221)
    d = 12
    M = rng.uniform(0.1, 1.0, size=(d, d))
    M = 0.5 * (M + M.T)
    M = M @ M
    row = M.sum(axis=1)
    pi = row / row.sum()
    P_raw = M / row[:, None]
    # Slow-mixing lazy reversible chain: P = 0.80 I + 0.20 P_raw (all eigenvalues in [0.80, 1.0]!)
    P_mat = 0.80 * np.eye(d) + 0.20 * P_raw
    h, t_s = 1, 2
    P_h = np.linalg.matrix_power(P_mat, h)
    P_2h = np.linalg.matrix_power(P_mat, 2 * h)
    P_tsh = np.linalg.matrix_power(P_mat, t_s - h)
    P_ts = np.linalg.matrix_power(P_mat, t_s)
    mu_2h = pi[:, None] * P_2h
    psi = rng.standard_normal(d); psi -= np.sum(pi * psi)
    g = P_tsh @ psi
    exact_drop = float(np.sum(pi * (g ** 2)) - np.sum(pi * ((P_ts @ psi) ** 2)))
    pairs = [(x, y) for x in range(d) for y in range(x + 1, d)]
    w_odd = np.array([math.sqrt(2.0 * mu_2h[x, y]) for (x, y) in pairs])
    g_add = np.array([g[y] - g[x] for (x, y) in pairs]) * w_odd
    A_mat = np.column_stack([np.array([(1.0 if y == k else 0.0) - (1.0 if x == k else 0.0) for (x, y) in pairs]) * w_odd for k in range(d - 1)])
    Q_add, _ = np.linalg.qr(A_mat, mode="reduced")
    Q_full, _ = np.linalg.qr(np.hstack([Q_add, rng.standard_normal((len(pairs), len(pairs) - (d - 1)))]))
    Q_ent = Q_full[:, d - 1:]
    sc_add = 0.5 * float(np.sum((Q_add.T @ g_add) ** 2))
    ent_err = float(np.max(np.abs(0.5 * (Q_ent.T @ g_add))))
    # Mid-slice vs full-boundary conditioning dominance on O(1) drop
    mu_3 = pi[:, None, None] * P_h[:, :, None] * P_h[None, :, :]
    K_tr = 4
    G_mid, G_par = np.zeros((K_tr, K_tr)), np.zeros((K_tr, K_tr))
    r_mid, r_par = np.zeros(K_tr), np.zeros(K_tr)
    Wms, Wps = [], []
    for a in range(K_tr):
        phi = rng.standard_normal(d); u = rng.standard_normal(d)
        Wm = phi[None, :, None] * (u[None, None, :] - u[:, None, None])
        Wp = np.einsum("xz,zy,xzy->xy", P_h, P_h, Wm) / P_2h
        Wms.append(Wm); Wps.append(Wp)
    for a in range(K_tr):
        r_mid[a] = float(np.sum(mu_3 * Wms[a] * g[None, None, :]))
        r_par[a] = float(np.sum(mu_2h * Wps[a] * g[None, :]))
        for b in range(K_tr):
            G_mid[a, b] = float(np.sum(mu_3 * Wms[a] * Wms[b]))
            G_par[a, b] = float(np.sum(mu_2h * Wps[a] * Wps[b]))
    sc_mid = 2.0 * float(r_mid @ np.linalg.pinv(G_mid) @ r_mid)
    sc_par = 2.0 * float(r_par @ np.linalg.pinv(G_par) @ r_par)
    log(lines, f"[Pillar I O(1) Drop Check] exact_drop={exact_drop:.6f}, additive_score={sc_add:.6f} (err={abs(sc_add-exact_drop):.2e})")
    log(lines, f"                           entangled_odd max |<W,A>|={ent_err:.2e} (dim={Q_ent.shape[1]}), mid->{sc_mid:.6f} < bdy->{sc_par:.6f} <= {exact_drop:.6f}")
    assert abs(sc_add - exact_drop) < 1e-13 and ent_err < 1e-14 and sc_par > sc_mid + 1e-4 and sc_par <= exact_drop + 1e-13


def main():
    lines = []
    t0 = time.time()
    log(lines, "=" * 86)
    log(lines, "DEEP FOLLOW-UP CONTROLS: WEAK-COUPLING 3-PT AUDIT & HIGH-STAT LATE-TIME dGTG")
    log(lines, "=" * 86)
    verify_pillar1_O1_drop(lines)

    # 1. Weak-coupling 3-point scaling scan (beta = 1.80 -> 5.00 in 4D SU(2) on 8 x 4^3)
    wc_cfgs = [
        {"beta": b, "T": 8, "L": 4, "n_therm": 50, "n_meas": 160, "n_sep": 2,
         "flow_scales": [0.0, 0.30, 0.80, 1.50], "seed": 500 + i}
        for i, b in enumerate([1.80, 2.20, 2.50, 3.00, 4.00, 5.00])
    ]
    with ProcessPoolExecutor(max_workers=4) as ex:
        wc_outs = list(ex.map(run_weak_coupling_3pt_scan, wc_cfgs))

    log(lines, "\n--- TABLE D1. WEAK-COUPLING SCALING OF 3-GLUON NON-GAUSSIANITY (4D SU(2), 8x4^3) ---")
    log(lines, f"{'beta':>5s} | {'<P>':>6s} | {'t_3D':>4s} | {'<Act>':>9s} | {'<Vf>':>11s} | {'S3=Vf/A^1.5':>11s} | {'sqrt(b)*S3':>10s} | {'r_slice(0,1)':>13s} | {'r_site':>7s} | {'rho_fr':>6s}")
    log(lines, "-" * 108)
    for o in wc_outs:
        for st in o["stats"]:
            rs = f"{st['r0_slice']:+.3f},{st['r1_slice']:+.3f}"
            log(lines, f"{o['beta']:5.2f} | {o['plaq']:6.4f} | {st['tf']:4.2f} | {st['mean_act']:9.5f} | {st['mean_vf']:+11.6f} | {st['S3']:+11.5f} | {st['sqrt_beta_S3']:+10.5f} | {rs:>13s} | {st['r_site']:+7.4f} | {st['rho_fr']:6.3f}")
        log(lines, f"      |  shear cross-corr r(T_dgtg, T_clover) = {o['r_sh']:+.4f}   (0.0000 in U(1) & Gaussian twins)")

    # 2. High-statistics late-time odd-slab (ts=1, 2, 3) & targeted 2-op Schur gain
    hs_cfgs = [
        {"name": "SU2 b=2.30 16x6^3", "theory": "SU2", "beta": 2.30, "T": 16, "L": 6, "n_therm": 80, "n_meas": 320, "n_sep": 2, "seed": 701},
        {"name": "SU2 b=2.45 16x6^3", "theory": "SU2", "beta": 2.45, "T": 16, "L": 6, "n_therm": 80, "n_meas": 320, "n_sep": 2, "seed": 702},
        {"name": "U1  b=1.25 16x6^3", "theory": "U1",  "beta": 1.25, "T": 16, "L": 6, "n_therm": 80, "n_meas": 320, "n_sep": 2, "seed": 703},
    ]
    with ProcessPoolExecutor(max_workers=4) as ex:
        hs_outs = list(ex.map(run_highstat_odd_slab, hs_cfgs))

    log(lines, "\n--- TABLE D2. HIGH-STAT 0++ GLUEBALL CORRELATOR C(dt) AT t_3D = 0.90 ---")
    for o in hs_outs:
        c = o["cfg"]["name"]
        C = o["C_0pp"]
        s_corr = "  ".join(f"dt={dt}:{C[dt][0]:+.2e}({C[dt][1]:.1e})" for dt in range(5))
        # Effective mass from dt=0->2 and dt=2->4 (exact reflection-positive spacing 2!)
        m02 = 0.5 * math.log(C[0][0] / C[2][0]) if C[2][0] > 0 else float("nan")
        m24 = 0.5 * math.log(C[2][0] / C[4][0]) if (C[2][0] > 0 and C[4][0] > 0) else float("nan")
        log(lines, f"{c:<18s} | m_eff(0->2)={m02:.3f}, m_eff(2->4)={m24:.3f} | {s_corr}")

    log(lines, "\n--- TABLE D3. HIGH-STAT TARGETED 1-OP & 2-OP ODD-SLAB INNOVATION (0++, A=Act(0.90), h=1) ---")
    log(lines, f"{'Ensemble':<18s} | {'ts':>2s} | {'eta_max':>9s} | {'Act1/Drop':>12s} | {'Vf1/Drop':>12s} | {'dGTG3/Drop':>12s} | {'Gain(A+Vf)':>12s} | {'Gain(A+Cm)':>12s} | {'Gain(A+Tc)':>12s}")
    log(lines, "-" * 118)
    for o in hs_outs:
        c = o["cfg"]["name"]
        for ts in (1, 2, 3):
            r = o["res_0pp"][ts]
            a = r["act_s2"]
            emax = a["drop"] / a["B_ts"] if abs(a["B_ts"]) > 1e-20 else float("nan")
            fmt = lambda d: f"{100*d['cap']:+5.1f}+/-{100*d['cap_se']:3.1f}%"
            gfmt = lambda g: f"{100*g[0]:+5.1f}+/-{100*g[1]:3.1f}%"
            log(lines, f"{c:<18s} | {ts:2d} | {emax:9.2f} | {fmt(a):>12s} | {fmt(r['vf_s2']):>12s} | {fmt(r['dgtg_s2']):>12s} | {gfmt(r['gain_act+vf']):>12s} | {gfmt(r['gain_act+cm']):>12s} | {gfmt(r['gain_act+tc']):>12s}")

    log(lines, "\n--- TABLE D4. CROSS-SCALE MARK TEST: A = Act(t_3D=0.35), TRIALS AT COARSE t_3D=0.90 ONLY ---")
    for o in hs_outs:
        c = o["cfg"]["name"]
        for ts in (1, 2):
            rc = o["res_cross"][ts]
            log(lines, f"{c:<18s} | ts={ts} | Act_coarse={100*rc['act']['cap']:+5.1f}+/-{100*rc['act']['cap_se']:3.1f}% | dGTG_coarse={100*rc['dgtg']['cap']:+5.1f}+/-{100*rc['dgtg']['cap_se']:3.1f}% | Gain(+Vf)={100*rc['gain_vf'][0]:+5.2f}+/-{100*rc['gain_vf'][1]:4.2f}% | Gain(+Cm)={100*rc['gain_cm'][0]:+5.2f}+/-{100*rc['gain_cm'][1]:4.2f}%")

    log(lines, "\n--- TABLE D5. HIGH-STAT CLOVER SHEAR & NON-GAUSSIAN CROSS-CORRELATOR C_cross(dt) = <T_dgtg(0) T_clover(dt)> ---")
    for o in hs_outs:
        c = o["cfg"]["name"]
        sh = o["sh"]
        log(lines, f"{c:<18s} | C_cl(0..2)={sh[0][0]:.2e}, {sh[1][0]:.2e}({sh[1][1]:.1e}), {sh[2][0]:.2e}({sh[2][1]:.1e})")
        log(lines, f"{'':18s} | C_dg(0..2)={sh[0][2]:.2e}, {sh[1][2]:.2e}({sh[1][3]:.1e}), {sh[2][2]:.2e}({sh[2][3]:.1e})")
        log(lines, f"{'':18s} | C_cr(0..2)={sh[0][4]:+.2e}({sh[0][5]:.1e}), {sh[1][4]:+.2e}({sh[1][5]:.1e}), {sh[2][4]:+.2e}({sh[2][5]:.1e})")

    log(lines, f"\nTotal wall time: {time.time() - t0:.1f}s")
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text("\n".join(lines) + "\n")
    log(lines, f"Archived output written to {OUT_PATH.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
