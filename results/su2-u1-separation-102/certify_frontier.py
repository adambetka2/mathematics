#!/usr/bin/env python3
"""
Certified 4D Wilson SU(2) vs U(1) Frontier Certifier (powered 100% by ymcore).

Combines TWO rigorous structural theorems beyond the beta = 1.026 baseline:
  1. Canonical BFS Zero-Root-Chord, Zero-First-Child-Chord & 2-Source Edge-Pin
     Theorem (Section 3, bfs_mode = 2 + exact K_4 std mode 2 + exact GMP 6j^2,
     DMAX = 11, DMAX_V = 13, full AUDIT 37).
  2. Sharp Cauchy-Schwarz S^3 Peeling Factorization (Section 2, P_4state_sharp
     + universal sharp Peter-Weyl C_om + hardware FE_UPWARD Collatz-Wielandt +
     outward-rounded Metal/NEON 192-col propagation + native ymcore C11
     FE_UPWARD bn_id-simple-cycle DFS through exact_m_max).
  3. Mandatory Section 4 Gate-1 Negative Controls (4D U(1) DFT divergence +
     Haar-matched Abelianized SU(2) continuous global failure).

Zero ad-hoc C compilation: every compute and directed-rounding kernel runs
natively inside libymcore.dylib.
"""

import argparse
import json
import math
import pathlib
import sys
import time
import numpy as np
from scipy.sparse import csr_matrix, lil_matrix
from scipy.special import iv

_SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
_REPO_ROOT = _SCRIPT_DIR.parents[1]
sys.path.insert(0, str(_REPO_ROOT / "ymcore" / "python"))

import ymcore
from ymcore.beta_cert import (
    _bessel_upper,
    compute_P_4state_sharp,
    compute_section_1_fast,
    default_mu_cert_1022,
    eval_F_slots_exact,
    verify_section_0,
    verify_sharp_com_rational,
)
from ymcore.lean_cert import enforce_gate1_controls


def pack_mu_tables(mu2, mu2_2nd, mu1):
    """Serialize non-zero symmetric MU witness tables cleanly to JSON-friendly dict."""
    d2 = {}
    for kv in range(1, 5):
        for ka in range(1, 5):
            for kb in range(ka, 5):
                if mu2[kv, ka, kb] > 0.0:
                    d2[f"{kv},{ka},{kb}"] = round(float(mu2[kv, ka, kb]), 8)
    d2n = {}
    for ka in range(1, 5):
        for kb in range(ka, 5):
            if mu2_2nd[ka, kb] > 0.0:
                d2n[f"{ka},{kb}"] = round(float(mu2_2nd[ka, kb]), 9)
    d1 = {}
    for kv in range(1, 5):
        for kp in range(1, 5):
            if mu1[kv, kp] > 0.0:
                d1[f"{kv},{kp}"] = round(float(mu1[kv, kp]), 8)
    return {"mu2": d2, "mu2_2nd": d2n, "mu1": d1}


def unpack_mu_tables(d):
    mu2 = np.zeros((5, 5, 5), dtype=np.float64)
    mu2_2nd = np.zeros((5, 5), dtype=np.float64)
    mu1 = np.zeros((5, 5), dtype=np.float64)
    for k, v in d["mu2"].items():
        kv, ka, kb = (int(x) for x in k.split(","))
        mu2[kv, ka, kb] = mu2[kv, kb, ka] = float(v)
    for k, v in d["mu2_2nd"].items():
        ka, kb = (int(x) for x in k.split(","))
        mu2_2nd[ka, kb] = mu2_2nd[kb, ka] = float(v)
    for k, v in d["mu1"].items():
        kv, kp = (int(x) for x in k.split(","))
        mu1[kv, kp] = float(v)
    return mu2, mu2_2nd, mu1


def run_section_2_frontier(
    beta, c_tup, M_tup, a_kp, th_mc, p_act_cap,
    mu2_cert, mu2_2nd_cert, mu1_cert,
    om1_ex, om2_ex_ratio, cm_BL,
    lam12_lt, lam1_lt, lam32_lt, sq4_arr, u3_arr,
    graph, tx,
    M_EXACT=48, M_Q_END=140, exact_m_max=12, exact_indep_max=12,
    rigor_mode="cert-cpu", assert_pass=True,
):
    t0_s2 = time.time()
    c4, c3, c2 = c_tup
    M43, M33, M32, M22 = M_tup
    ea = math.exp(a_kp)
    nE = graph.nE
    u12 = float(iv(2, beta) / iv(1, beta))
    u1 = float(iv(3, beta) / iv(1, beta))
    u32 = float(iv(4, beta) / iv(1, beta))
    I1_b = float(iv(1, beta))
    lam_raw_arr = np.array([
        0.0, 0.0, 0.0,
        float(iv(2, 3 * beta) / iv(1, 3 * beta)),
        float(iv(2, 4 * beta) / iv(1, 4 * beta)),
        float(iv(2, 5 * beta) / iv(1, 5 * beta)),
    ], dtype=np.float64)

    lam12_lt_k7 = np.asarray(lam12_lt, dtype=np.float64)
    lam1_lt_k7 = np.asarray(lam1_lt, dtype=np.float64)
    lam32_lt_k7 = np.asarray(lam32_lt, dtype=np.float64)
    lam12_s_arr = np.array([
        0.0, 0.0, 0.0,
        float(max(lam12_lt_k7[4], lam12_lt_k7[5]) ** 2),
        float(max(lam12_lt_k7[2], lam12_lt_k7[3]) ** 2),
        float(max(lam12_lt_k7[0], lam12_lt_k7[1]) ** 2),
    ], dtype=np.float64)
    lam1_s_k7 = {
        3: float(max(lam1_lt_k7[4], lam1_lt_k7[5]) ** 2),
        4: float(max(lam1_lt_k7[2], lam1_lt_k7[3]) ** 2),
        5: float(max(lam1_lt_k7[0], lam1_lt_k7[1]) ** 2),
    }
    lam32_s_k7 = {
        3: float(max(lam32_lt_k7[4], lam32_lt_k7[5]) ** 2),
        4: float(max(lam32_lt_k7[2], lam32_lt_k7[3]) ** 2),
        5: float(max(lam32_lt_k7[0], lam32_lt_k7[1]) ** 2),
    }
    M_by_lt = np.array([1.0, 1.0, M22, M32, M33, M43], dtype=np.float64)
    lt_to_s = [5, 5, 4, 4, 3, 3]
    c_arr = np.array([0.0, 0.0, c2, c3, c4], dtype=np.float64)
    c_by_k = {4: c4, 3: c3, 2: c2, 1: 0.0}

    e_u = graph.e_u; e_v = graph.e_v; e_bd = graph.e_bd
    e_lt = graph.e_lt; e_kv = graph.e_kv; e_ku = graph.e_ku; e_spl = graph.e_spl
    by_u = [[] for _ in range(256)]
    for ei in range(nE):
        by_u[int(e_u[ei])].append(ei)
    adj_top = [[] for _ in range(nE)]
    for ei in range(nE):
        ui = int(e_u[ei]); vi = int(e_v[ei]); bd1 = int(e_bd[ei])
        for ej in by_u[vi]:
            if int(e_v[ej]) == ui:
                continue
            adj_top[ei].append((ej, int(e_bd[ej]) != bd1))

    # Sharp Cauchy-Schwarz S^3 Peeling (proved universally for all t >= 2 in Lean 4)
    P1_4s = compute_P_4state_sharp(1, 4, alpha=8.0)
    P2_4s = compute_P_4state_sharp(2, 2, alpha=8.0)
    P1_t2 = compute_P_4state_sharp(2, 4, alpha=8.0)
    P1_t3 = compute_P_4state_sharp(3, 4, alpha=8.0)
    Plim_4 = [21.25 ** q for q in range(5)]

    assert 0.0 < th_mc <= 0.5
    thb = 1.0 - th_mc
    step_rat_t2_q = [P1_t3[q] / P1_t2[q] for q in range(5)]
    prev_P = P1_t2
    for t_chk in range(3, 51):
        cur_P = compute_P_4state_sharp(t_chk, 4, alpha=8.0)
        for q_chk in range(5):
            assert cur_P[q_chk] >= prev_P[q_chk] - 1e-12
            assert cur_P[q_chk] <= Plim_4[q_chk] + 1e-12
            assert cur_P[q_chk] / prev_P[q_chk] <= step_rat_t2_q[q_chk] + 1e-12
        prev_P = cur_P

    U_im = [1.0, 2.0]
    for _ in range(28):
        U_im.append(2.0 * U_im[-1] + U_im[-2])

    delta_even_lt = np.zeros(6, dtype=np.float64)
    for lt in range(6):
        s = lt_to_s[lt]
        val = sum(
            (d * d) * M_by_lt[lt] * ea * (float(iv(d, beta)) / I1_b)
            * ((float(iv(d, s * beta)) / float(iv(1, s * beta))) ** 0.5)
            for d in range(5, 26, 2)
        )
        t27 = (27 * 27) * M_by_lt[lt] * ea * (_bessel_upper(27, beta) / I1_b)
        assert t27 / (1.0 - 0.05) < 1e-12
        delta_even_lt[lt] = val + 1e-12

    w1_edge = M_by_lt[e_lt] * ea * u1 * lam1_lt_k7[e_lt]
    w_ear_step = w1_edge + delta_even_lt[e_lt]
    T1 = np.full(nE, 0.14, dtype=np.float64)
    sw1_by_e = c_arr[e_kv] * (3.0 ** (2.0 / 3.0)) * ea * u1 / 3.0
    for _ in range(60):
        fac = w_ear_step * (1.0 + math.sqrt(3.0) * T1 + 4.5 * T1 * T1)
        T1 = np.array([
            sum((fac[ej] * sw1_by_e[ei]) if is_sw else fac[ej] for ej, is_sw in adj_top[ei])
            for ei in range(nE)
        ])
    T1 = T1 * (1.0 + 1e-10) + 1e-12
    fac_chk = w_ear_step * (1.0 + math.sqrt(3.0) * T1 + 4.5 * T1 * T1)
    T1_chk = np.array([
        sum((fac_chk[ej] * sw1_by_e[ei]) if is_sw else fac_chk[ej] for ej, is_sw in adj_top[ei])
        for ei in range(nE)
    ])
    assert np.all(T1_chk <= T1), f"T1 post-fixed-point check failed: max={float(np.max(T1_chk - T1))}"

    w1_by_lt = {lt: float(np.max(w1_edge[e_lt == lt])) for lt in range(6)}
    ear_by_lt = {lt: float(np.max((w_ear_step * T1)[e_lt == lt])) for lt in range(6)}
    d0_by_lt = {lt: 1.0 + float(delta_even_lt[lt]) for lt in range(6)}

    ch_1 = {
        0: [], 1: [w1_by_lt[5]], 2: [w1_by_lt[3]] * 2,
        3: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3]], 4: [w1_by_lt[0]] * 3 + [w1_by_lt[1]],
    }
    ch_0 = {
        0: [], 1: [d0_by_lt[5]], 2: [d0_by_lt[3]] * 2,
        3: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3]], 4: [d0_by_lt[0]] * 3 + [d0_by_lt[1]],
    }
    er_1 = {
        0: [], 1: [ear_by_lt[5]], 2: [ear_by_lt[3]] * 2,
        3: [ear_by_lt[1], ear_by_lt[3], ear_by_lt[3]], 4: [ear_by_lt[0]] * 3 + [ear_by_lt[1]],
    }
    er_0 = {0: [], 1: [1.0], 2: [1.0] * 2, 3: [1.0] * 3, 4: [1.0] * 4}
    sw_1 = {
        4: [w1_by_lt[5]] * 2, 3: [w1_by_lt[3], w1_by_lt[3], w1_by_lt[4]],
        2: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3], w1_by_lt[2]],
    }
    sw_0 = {
        4: [d0_by_lt[5]] * 2, 3: [d0_by_lt[3], d0_by_lt[3], d0_by_lt[4]],
        2: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3], d0_by_lt[2]],
    }

    all_slot_cfgs = [
        (ch_1[d_][:r] + er_1[d_][r:], ch_0[d_][:r] + er_0[d_][r:])
        for d_ in (1, 2, 3, 4) for r in range(d_ + 1)
    ] + [(sw_1[k], sw_0[k]) for k in (2, 3, 4)]
    c_step_t2_thb = [step_rat_t2_q[q] ** thb for q in range(5)]
    R_s1_all = 1.0
    R_inf_box = 1.0
    for s1_cfg, s0_cfg in all_slot_cfgs:
        n_c = len(s1_cfg)
        W_q = [0.0] * (n_c + 1)
        for mask in range(1 << n_c):
            qc = mask.bit_count(); pw = 1.0
            for i_c in range(n_c):
                pw *= s1_cfg[i_c] if ((mask >> i_c) & 1) else s0_cfg[i_c]
            W_q[qc] += pw
        den_t1 = sum(W_q[q] * (om1_ex[q] ** th_mc) * (P1_4s[q] ** thb) for q in range(n_c + 1))
        num_t1 = sum(W_q[q] * (om1_ex[q] ** th_mc) * (P1_t2[q] ** thb) for q in range(n_c + 1))
        R_t1_cfg = (num_t1 / den_t1) + 1e-12
        amax = [W_q[q] * (om1_ex[q] ** th_mc) * (Plim_4[q] ** thb) for q in range(n_c + 1)]
        lo_b, hi_b = 1.0, max(c_step_t2_thb[:n_c + 1])
        for _ in range(60):
            mid_b = 0.5 * (lo_b + hi_b)
            lhs_b = sum(amax[q] * max(0.0, c_step_t2_thb[q] - mid_b) for q in range(1, n_c + 1))
            if lhs_b <= (mid_b - 1.0) * W_q[0]:
                hi_b = mid_b
            else:
                lo_b = mid_b
        hi_b += 1e-12
        assert sum(amax[q] * max(0.0, c_step_t2_thb[q] - hi_b) for q in range(1, n_c + 1)) <= (hi_b - 1.0) * W_q[0]
        R_s1_all = max(R_s1_all, R_t1_cfg, hi_b)
        num_inf = sum(W_q[q] * (om1_ex[q] ** th_mc) * (Plim_4[q] ** thb) for q in range(n_c + 1))
        R_inf_box = max(R_inf_box, (num_inf / den_t1) + 1e-12)
    r_s1_P = R_s1_all ** (1.0 / thb)
    r_inf_P = R_inf_box ** (1.0 / thb)

    r11s, rwts = [], []
    for lt in range(6):
        s = lt_to_s[lt]
        w2 = u12 * lam12_lt_k7[lt]
        r11 = rwt = 0.0
        for k in range(2, 14):
            d_ = 2 * k
            u_d = float(iv(d_, beta) / I1_b)
            lsq = float(lam32_lt_k7[lt]) if d_ == 4 else float((iv(d_, s * beta) / iv(1, s * beta)) ** 0.5)
            C_om = math.sqrt(8.0) if k == 2 else (5.03 if k == 3 else 19.0 * float(k * k))
            C_P = (k / 2.0) * (4.0 + 8.0 * r_s1_P) if k == 2 else (k / 2.0) * U_im[2 * k - 1] * r_inf_P
            term = (u_d * lsq / w2) * (C_om ** th_mc) * (C_P ** thb)
            r11 += term; rwt += k * term
        u28_ub = _bessel_upper(28, beta) / I1_b
        ch28_ub = ((19.0 * 14.0 * 14.0) ** th_mc) * ((7.0 * ((1.0 + math.sqrt(2.0)) ** 28) * r_inf_P) ** thb)
        t28_ub = (u28_ub / w2) * ch28_ub
        assert 14.0 * t28_ub / (1.0 - 0.05) < 1e-12
        r11s.append(r11 + 1e-12); rwts.append(rwt + 1e-12)

    r_max = max(r11s); rwt_max = max(rwts)
    disc = math.sqrt((1.0 - r_max) ** 2 + 4.0 * (p_act_cap ** 2) * r_max)
    lam_2ch = 0.5 * ((1.0 + r_max) + disc)
    lam_2ch_lo = 0.5 * ((1.0 + r_max) - disc)
    c_phi = p_act_cap * math.sqrt(r_max); s_phi = lam_2ch - 1.0
    nrm_phi = math.hypot(c_phi, s_phi); c_phi /= nrm_phi; s_phi /= nrm_phi
    kap = rwt_max / r_max
    Dpp = c_phi * c_phi + kap * s_phi * s_phi
    Dmm = s_phi * s_phi + kap * c_phi * c_phi
    Dpm = (kap - 1.0) * s_phi * c_phi
    eta_2ch = lam_2ch_lo / lam_2ch
    root_odd_fac = Dpp * Dpp + 2.0 * Dpm * Dpm * eta_2ch + Dmm * Dmm * (eta_2ch ** 4)
    w_e_base = M_by_lt[e_lt] * ea * u12 * lam12_lt_k7[e_lt] * lam_2ch

    def make_ch(csq):
        Fch_by_k = {
            kv: [
                eval_F_slots_exact(
                    ch_1[5 - kv][:min(r, 5 - kv)] + er_1[5 - kv][min(r, 5 - kv):],
                    ch_0[5 - kv][:min(r, 5 - kv)] + er_0[5 - kv][min(r, 5 - kv):],
                    csq,
                )
                for r in range(5)
            ]
            for kv in (1, 2, 3, 4)
        }
        g_t = {
            d: [math.log(eval_F_slots_exact(ch_1[d][:r] + er_1[d][r:], ch_0[d][:r] + er_0[d][r:], csq)) for r in range(d + 1)]
            for d in (1, 2, 3, 4)
        }
        rat = [0.0] * 65
        for N in range(1, 65):
            remD = 2 * cm_BL[N]; remV = N; tot = 0.0
            for d, cap in ((4, 8), (3, 24), (2, 24), (1, 8)):
                cnt = min(cap, remV)
                if cnt == 0: continue
                remV -= cnt
                fc = min(cnt, remD // d)
                tot += fc * g_t[d][d]
                remD -= fc * d
                ld = cnt - fc
                if ld > 0:
                    if remD > 0:
                        tot += g_t[d][remD]; remD = 0; ld -= 1
                    tot += ld * g_t[d][0]
            rat[N] = tot / N
        asymp = math.exp(max(rat[1:]))
        def fm(m): return math.exp(max(rat[1:min(m, 64) + 1]) * m)
        swm = {k: eval_F_slots_exact(sw_1[k], sw_0[k], csq) for k in (2, 3, 4)}
        return Fch_by_k, asymp, fm, swm

    csq1_mc = [(om1_ex[q] ** th_mc) * (P1_4s[q] ** thb) for q in range(5)]
    csq2_mc = [(om2_ex_ratio[q] ** th_mc) * (P2_4s[q] ** thb) for q in range(3)]
    att_pen = (math.sqrt(2.0)) ** th_mc
    att_pen_23 = (math.sqrt(10.0) / 2.0) ** th_mc
    Fch_s, asymp_s, f_ch_s, sw_m_s = make_ch(om1_ex)
    Fch_m, asymp_m, f_ch_m, sw_m_m = make_ch(csq1_mc)
    upg_k1 = max(eval_F_slots_exact([w1_by_lt[0]] * q, [d0_by_lt[0]] * q, csq2_mc) /
                 eval_F_slots_exact([w1_by_lt[0]] * q, [d0_by_lt[0]] * q, csq1_mc) for q in (0, 1, 2))
    upg_k2 = max(eval_F_slots_exact([w1_by_lt[1]] * q, [d0_by_lt[1]] * q, csq2_mc) /
                 eval_F_slots_exact([w1_by_lt[1]] * q, [d0_by_lt[1]] * q, csq1_mc) for q in (0, 1))
    upg_map = {4: 1.0, 3: 1.0, 2: upg_k2, 1: upg_k1}

    w_f_chk = {
        1: [lam12_lt_k7[0] * lam_2ch] * 3 + [lam12_lt_k7[1] * lam_2ch] * 3,
        2: [lam12_lt_k7[1] * lam_2ch, M22 * lam12_lt_k7[2] * lam_2ch, M22 * lam12_lt_k7[2] * lam_2ch,
            M32 * lam12_lt_k7[3] * lam_2ch, M32 * lam12_lt_k7[3] * lam_2ch],
        3: [M32 * lam12_lt_k7[3] * lam_2ch, M32 * lam12_lt_k7[3] * lam_2ch,
            M33 * lam12_lt_k7[4] * lam_2ch, M43 * lam12_lt_k7[5] * lam_2ch],
        4: [M43 * lam12_lt_k7[5] * lam_2ch] * 3,
    }
    vis = {}
    for k_v in (1, 2, 3, 4):
        ws = w_f_chk[k_v]
        sf = (c_by_k[k_v] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_m.get(k_v, 1.0)) * (k_v - 1) * sum(ws)
        wr = max(
            ((sum(ws) - ws[i] - ws[j1] - ws[j2]) + sf) / ((sum(ws) - ws[i]) + sf)
            for i in range(len(ws)) for j1 in range(len(ws)) for j2 in range(j1 + 1, len(ws))
            if j1 != i and j2 != i
        )
        vis[k_v] = (wr * (4.0 ** th_mc) * upg_map[k_v]) / asymp_m
    vis_t3 = (0.200 * (4.0 ** th_mc)) / asymp_m
    max_vis = max(vis.values())
    if assert_pass:
        assert max_vis < 1.0 and vis_t3 < 1.0
    print(f"  [2C] sharp CS peeling (th={th_mc:.3f}): lam_2ch={lam_2ch:.5f}, root_odd={root_odd_fac:.5f}, "
          f"asymp_m={asymp_m:.5f}, max_vis={max_vis:.5f}", flush=True)

    g_nosw = np.ones((5, 5, 5), dtype=np.float64)
    g_sw = np.ones((5, 5, 5), dtype=np.float64)
    for ka in range(1, 5):
        for kb in range(ka, 5):
            g_nosw[1, ka, kb] = g_nosw[1, kb, ka] = 1.0 + mu2_cert[1, ka, kb] + mu2_2nd_cert[ka, kb]
            for kv in (2, 3, 4):
                g_nosw[kv, ka, kb] = g_nosw[kv, kb, ka] = math.exp(mu2_cert[kv, ka, kb])
    for kv in (2, 3, 4):
        for ku in range(1, 5):
            for kw in range(1, 5):
                g_sw[kv, ku, kw] = math.exp(mu1_cert[kv, ku] + mu1_cert[kv, kw])

    max_p_act = 0.0
    for kv in (1, 2, 3, 4):
        f_max = Fch_m[kv][5 - kv] * float(np.max(g_nosw[kv]))
        max_p_act = max(max_p_act, (f_max - 1.0) / f_max)
        if kv >= 2:
            fs_max = sw_m_m[kv] * float(np.max(g_sw[kv]))
            max_p_act = max(max_p_act, (fs_max - 1.0) / fs_max)
    if assert_pass:
        assert max_p_act <= p_act_cap, f"max_p_act={max_p_act:.5f} > cap={p_act_cap:.5f}"

    ec_kv = e_kv[graph.uniq_last_e]
    q7_ku = e_ku[graph.q_se7]; q7_kv = e_kv[graph.q_se7]
    q7_kw = ec_kv[graph.last_e_orb7_ecidx[graph.q_cols7]]
    q7_ka = np.minimum(q7_ku, q7_kw); q7_kb = np.maximum(q7_ku, q7_kw)

    l1_ku = e_ku[graph.lift_e4]; l1_kv = e_kv[graph.lift_e4]; l1_kw = e_kv[graph.lift_e5]
    l1_ka = np.minimum(l1_ku, l1_kw); l1_kb = np.maximum(l1_ku, l1_kw)
    l2_ku = e_ku[graph.lift_e5]; l2_kv = e_kv[graph.lift_e5]; l2_kw = ec_kv[graph.last_e_orb7_ecidx]
    l2_ka = np.minimum(l2_ku, l2_kw); l2_kb = np.maximum(l2_ku, l2_kw)

    sw_m_arr = np.array([1.0, 1.0, sw_m_m[2], sw_m_m[3], sw_m_m[4]], dtype=np.float64)
    sw_s_arr = np.array([1.0, 1.0, sw_m_s[2], sw_m_s[3], sw_m_s[4]], dtype=np.float64)
    sw_base = c_arr[e_kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_arr[e_kv]
    sw_base0 = c_arr[e_kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_s_arr[e_kv]
    q_dat_m = np.where(
        graph.q_sw7 != 0,
        w_e_base[graph.q_se7] * sw_base[graph.q_se7] * g_sw[q7_kv, q7_ku, q7_kw],
        w_e_base[graph.q_se7] * g_nosw[q7_kv, q7_ka, q7_kb],
    )
    q_dat_u = np.where(
        graph.q_sw7 != 0,
        w_e_base[graph.q_se7] * sw_base0[graph.q_se7],
        w_e_base[graph.q_se7],
    )
    assert float(np.min(q_dat_m - q_dat_u)) >= -1e-14

    t_cw = time.time()
    M7_sccT = csr_matrix(
        (q_dat_m[graph.edge_ok7 != 0], (graph.c_scc7, graph.r_scc7)),
        shape=(graph.n_scc7, graph.n_scc7),
    ).tocsr()
    rho_rig, u_cert7 = ymcore.collatz_wielandt(
        M7_sccT.indptr, M7_sccT.indices, M7_sccT.data,
        warmup_iters=45, max_iters=25, tol=1e-5, certified_upward=True,
    )
    rho_tail = rho_rig * asymp_m
    del M7_sccT
    if assert_pass:
        assert rho_tail < 0.995, f"rho_tail={rho_tail:.5f}"
    print(f"  [2E] ymcore FE_UPWARD Collatz-Wielandt: rho={rho_rig:.5f}, rho_tail={rho_tail:.5f} ({time.time()-t_cw:.2f}s)", flush=True)

    u_full7 = np.zeros(graph.n_orb7, dtype=np.float64)
    u_full7[graph.scc_idx7] = u_cert7
    in_scc_mask = graph.in_scc7 != 0
    if np.any(~in_scc_mask):
        M7_allT = csr_matrix((q_dat_m, (graph.q_cols7, graph.q_rows7)), shape=(graph.n_orb7, graph.n_orb7)).tocsr()
        for _ in range(15):
            u_full7[~in_scc_mask] = (M7_allT @ u_full7)[~in_scc_mask] / rho_rig
        mu_chk = M7_allT @ u_full7
        nz_u = u_full7 > 0.0
        if np.any(~nz_u):
            assert float(np.max(mu_chk[~nz_u])) == 0.0
        assert float(np.max(mu_chk[nz_u] / u_full7[nz_u])) <= rho_rig + 1e-10
        del M7_allT
    u_orb_sums7 = graph.e_stab_sz * np.bincount(graph.last_e_orb7_ecidx, weights=u_full7, minlength=9)

    t_prop = time.time()
    wl1_u = np.where(graph.lift_sw1 != 0, w_e_base[graph.lift_e4] * sw_base0[graph.lift_e4], w_e_base[graph.lift_e4])
    wl2_u = np.where(graph.lift_sw2 != 0, w_e_base[graph.lift_e5] * sw_base0[graph.lift_e5], w_e_base[graph.lift_e5])
    ex_u_lo, U0_lo, U1_lo, _, _ = tx.propagate_192(
        M_EXACT, -1, rigor_mode, q_dat_u, graph.lift_srat * wl1_u * wl2_u, w_e_base, sw_base0, None, None,
    )
    u_tail_by_m, _, _ = tx.propagate_tail_f64(M_EXACT, M_Q_END, -1, q_dat_u, U0_lo, U1_lo)

    wl1_m = np.where(
        graph.lift_sw1 != 0,
        w_e_base[graph.lift_e4] * sw_base[graph.lift_e4] * g_sw[l1_kv, l1_ku, l1_kw],
        w_e_base[graph.lift_e4] * g_nosw[l1_kv, l1_ka, l1_kb],
    )
    wl2_m = np.where(
        graph.lift_sw2 != 0,
        w_e_base[graph.lift_e5] * sw_base[graph.lift_e5] * g_sw[l2_kv, l2_ku, l2_kw],
        w_e_base[graph.lift_e5] * g_nosw[l2_kv, l2_ka, l2_kb],
    )
    ex_v_hi, V0_hi, V1_hi, v_mix, _ = tx.propagate_192(
        M_EXACT, +1, rigor_mode, q_dat_m, graph.lift_srat * wl1_m * wl2_m, w_e_base, sw_base, g_nosw, g_sw,
    )
    v_tail_by_m, V0_end, V1_end = tx.propagate_tail_f64(M_EXACT, M_Q_END, +1, q_dat_m, V0_hi, V1_hi)
    dt_prop = time.time() - t_prop

    for mc in range(exact_m_max + 2, M_EXACT + 1, 2):
        assert float(np.min(ex_v_hi[mc] - ex_u_lo[mc])) >= 0.0

    tail_split = np.zeros((9, 9, 2), dtype=np.float64)
    tail_nr = np.zeros((9, 9, 2), dtype=np.float64)
    for mc in range(M_EXACT + 2, M_Q_END + 1, 2):
        v0, v1 = v_tail_by_m[mc]; u0, u1_ = u_tail_by_m[mc]
        assert float(np.min(v0 - u0)) >= 0.0 and float(np.min(v1 - u1_)) >= 0.0
        fm = f_ch_m(mc); fms = f_ch_s(mc); fnr = f_ch_m(mc - 1)
        tail_split[:, :, 0] += v0 * fm - u0 * (fm - fms)
        tail_split[:, :, 1] += v1 * fm - u1_ * (fm - fms)
        tail_nr[:, :, 0] += v0 * fnr
        tail_nr[:, :, 1] += v1 * fnr

    n_rem_even = max(0, (512 - M_Q_END) // 2)
    geom_fin = (rho_tail ** 2) * (1.0 - (rho_tail ** (2 * n_rem_even))) / (1.0 - rho_tail ** 2) if n_rem_even > 0 else 0.0
    nz_u = u_full7 > 0.0
    if np.any(~nz_u):
        assert float(np.max(V0_end[~nz_u])) == 0.0 and float(np.max(V1_end[~nz_u])) == 0.0
    alphas = np.maximum(
        np.max(V0_end[nz_u] / u_full7[nz_u, None], axis=0),
        np.max(V1_end[nz_u] / u_full7[nz_u, None], axis=0),
    )
    cw_full = alphas[:, None] * u_orb_sums7[None, :] * f_ch_m(M_Q_END) * geom_fin
    cw_nr = alphas[:, None] * u_orb_sums7[None, :] * f_ch_m(M_Q_END - 1) * geom_fin
    tail_split[:, :, 0] += cw_full; tail_split[:, :, 1] += cw_full
    tail_nr[:, :, 0] += cw_nr; tail_nr[:, :, 1] += cw_nr
    print(f"  [2F] ymcore ({tx.active_backend}/{rigor_mode}) M_EXACT={M_EXACT} + tail in {dt_prop:.2f}s "
          f"(v_mix=[{min(v_mix):.4f},{max(v_mix):.4f}], cw_max={float(np.max(cw_full)):.2e})", flush=True)

    t_2g = time.time()
    w_edge_50 = M_by_lt[e_lt] * ea * u12 * lam_2ch
    sw_base_v = np.array([0.0, 0.0] + [c_by_k[kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 for kv in (2, 3, 4)], dtype=np.float64)
    Fch_m_arr = np.zeros((5, 5), dtype=np.float64)
    Fch_s_arr = np.zeros((5, 5), dtype=np.float64)
    for kv in (1, 2, 3, 4):
        Fch_m_arr[kv] = Fch_m[kv]
        Fch_s_arr[kv] = Fch_s[kv]
    sw_m_vec = np.array([1.0, 1.0, sw_m_m[2], sw_m_m[3], sw_m_m[4]], dtype=np.float64)
    sw_s_vec = np.array([1.0, 1.0, sw_m_s[2], sw_m_s[3], sw_m_s[4]], dtype=np.float64)

    dfs_res, total_dfs_hits = graph.exact_cycles_dfs(
        exact_m_max, exact_indep_max, w_edge_50, w_edge_50,
        sw_base_v, g_nosw, g_sw, Fch_m_arr, Fch_s_arr, sw_m_vec, sw_s_vec,
        lam12_s_arr, lam_raw_arr, sq4_arr, u3_arr,
    )

    cl1_lookup = {(int(e_bd[i]), int(e_u[i]), int(e_v[i])): i for i in range(nE)}
    e_canon_rep_val = np.min(graph.G_e, axis=0)
    e_canon_g0 = np.array([int(np.flatnonzero(graph.G_e[:, e] == e_canon_rep_val[e])[0]) for e in range(nE)], dtype=np.int32)

    def simple_mat(dval, u_j, lam_d):
        m_ = lil_matrix((nE, nE), dtype=np.float64)
        for i in range(nE):
            ku = int(e_ku[i]); kv = int(e_kv[i])
            wi = M_by_lt[e_lt[i]] * ea * u_j * (lam_d[int(e_spl[i])] ** 0.5)
            sw = c_arr[kv] * (dval ** (2.0 / 3.0)) * ea * u_j / float(dval) * sw_m_arr[kv]
            for j, is_sw in adj_top[i]:
                kw = int(e_kv[j])
                m_[i, j] = (wi * sw * g_sw[kv, ku, kw]) if is_sw else (wi * g_nosw[kv, ku, kw])
        return m_.tocsr()

    mat1 = simple_mat(3, u1, lam1_s_k7)
    mat32 = simple_mat(4, u32, lam32_s_k7)

    def cw_tail_small(mat, E0, sids_A, in_bB, u_j, lam_d, f_ch_fn, m_max):
        n = mat.shape[0]; u = np.ones(n, dtype=np.float64)
        for _ in range(40):
            nu = mat.T @ u; mx = float(np.max(nu))
            if mx == 0.0: break
            u = nu / mx
        u = np.maximum(u, 1e-12)
        rho_m = float(np.max((mat.T @ u) / u)) + 1e-12
        rt_m = rho_m * (f_ch_fn(64) ** (1.0 / 64.0))
        assert rt_m < 0.95
        degA = E0.shape[1]; sp = cl = 0.0; cur = E0.copy()
        for m in range(1, m_max + 1):
            cur = mat.T @ cur
            if m >= 4 and m % 2 == 0:
                sp += (sum(cur[sids_A[col], col] for col in range(degA)) / 2.0) * f_ch_fn(m)
            if in_bB and m >= 3 and m % 2 == 1:
                for col in range(degA):
                    un = int(e_v[sids_A[col]])
                    for j in in_bB:
                        if int(e_u[j]) == un: continue
                        cl += cur[j, col] * (M_by_lt[e_lt[j]] * ea * u_j * (lam_d[int(e_spl[j])] ** 0.5)) * f_ch_fn(m + 1)
        alpha_c = np.max(cur / u[:, None], axis=0)
        sp_tail = 0.5 * sum(alpha_c[col] * u[sids_A[col]] for col in range(degA)) * f_ch_fn(m_max) * (rt_m ** 2) / (1.0 - rt_m ** 2)
        cl_tail = 0.0
        if in_bB:
            max_w = max(M_by_lt[e_lt[j]] * ea * u_j * (lam_d[int(e_spl[j])] ** 0.5) for j in in_bB)
            cl_tail = float(np.sum(alpha_c)) * sum(u[j] for j in in_bB) * max_w * f_ch_fn(m_max + 1) * (rt_m / (1.0 - rt_m ** 2))
        return sp + sp_tail, cl + cl_tail

    pure_ge5 = 0.0
    max_g_all = max(float(np.max(g_nosw)), float(np.max(g_sw)))
    for d_ in range(5, 25):
        rd = 6.0 * max(M_tup) * ea * float(iv(d_, beta) / I1_b) * float((iv(d_, 5 * beta) / iv(1, 5 * beta)) ** 0.5) * asymp_m * max_g_all
        assert rd < 0.35
        pure_ge5 += (d_ * d_) * (rd ** 4) / (1.0 - rd * rd)
    r25_ub = 6.0 * max(M_tup) * ea * (_bessel_upper(25, beta) / I1_b) * asymp_m * max_g_all
    assert (25 * 25) * (r25_ub ** 4) / (1.0 - 0.05) < 1e-12
    pure_ge5 += 1e-12

    mu2_req = np.zeros((5, 5, 5), dtype=np.float64)
    mu2_2nd_req = np.zeros((5, 5), dtype=np.float64)
    mu1_req = np.zeros((5, 5), dtype=np.float64)
    E_out = {}; cl_out = {}

    def v2i(v): return ((v[0] * 4 + v[1]) * 4 + v[2]) * 4 + v[3]

    for vn, vpt, kv0 in (("k4", (0, 0, 0, 0), 4), ("k3", (1, 0, 0, 0), 3),
                         ("k2", (1, 1, 0, 0), 2), ("k1", (1, 1, 1, 0), 1)):
        vi = v2i(vpt); sids = by_u[vi]
        bds_v = sorted(set(int(e_bd[s]) for s in sids))
        bA_id = bds_v[0]; bB_id = bds_v[1] if kv0 >= 2 else -1
        e0_A = [s for s in sids if int(e_bd[s]) == bA_id]
        degA = len(e0_A); nk = [int(e_kv[s]) for s in e0_A]
        Sf = dfs_res[kv0]["Sf"].copy(); Snr = dfs_res[kv0]["Snr"].copy()
        cle = dfs_res[kv0]["cle"].copy(); clnre = dfs_res[kv0]["clnre"].copy()

        in_A_es = [cl1_lookup[(bA_id, int(e_v[e0_A[j]]), vi)] for j in range(degA)]
        in_B_es = [(int(e_u[ej]), ej) for ej in range(nE) if bB_id >= 0 and int(e_v[ej]) == vi and int(e_bd[ej]) == bB_id]
        for col in range(degA):
            e0 = e0_A[col]; ec_i = int(graph.e_orb_idx[e0]); gc_ = int(e_canon_g0[e0]); w1_ = int(e_v[e0])
            for jc in range(degA):
                if jc == col: continue
                ej = in_A_es[jc]; ej_c = int(graph.G_e[gc_, ej]); wj = float(w_e_base[ej])
                af = sum(
                    (ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj
                    for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                ) + tail_split[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                an = sum(
                    ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj
                    for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                ) + tail_nr[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                Sf[col, jc] += 0.5 * af; Snr[col, jc] += 0.5 * an
            if bB_id >= 0:
                for uj, ej in in_B_es:
                    if uj == w1_: continue
                    ej_c = int(graph.G_e[gc_, ej]); wj = float(w_e_base[ej])
                    af = sum(
                        (ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj
                        for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                    ) + tail_split[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                    an = sum(
                        ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj
                        for mc in range(exact_m_max + 2, M_EXACT + 1, 2)
                    ) + tail_nr[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                    cle[col] += af; clnre[col] += an

        E0 = np.zeros((nE, degA), dtype=np.float64)
        for col, sid in enumerate(e0_A): E0[sid, col] = 1.0
        in_bB = [j for j in range(nE) if bB_id >= 0 and int(e_v[j]) == vi and int(e_bd[j]) == bB_id]
        sp1, cl1 = cw_tail_small(mat1, E0, e0_A, in_bB, u1, lam1_s_k7, f_ch_m, m_max=30)
        sp32, _ = cw_tail_small(mat32, E0, e0_A, [], u32, lam32_s_k7, f_ch_m, m_max=20)
        eh = 9.0 * sp1 + 16.0 * sp32 + 2.0 * pure_ge5
        sw_ef = (
            4.0 * root_odd_fac * (kv0 - 1) * c_by_k[kv0] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0
            * sw_m_m[kv0] * (float(np.max(g_sw[kv0])) ** 0.5)
        ) if kv0 >= 2 else 0.0
        pc = att_pen * upg_map[kv0]
        for p in range(degA):
            kp = nk[p]; r1 = [i for i in range(degA) if i != p]
            v1_ = pc * (4.0 * root_odd_fac * float(np.sum(Snr[np.ix_(r1, r1)])) + eh + sw_ef * float(np.sum(clnre[r1])))
            if v1_ > mu1_req[kv0, kp]: mu1_req[kv0, kp] = v1_
            for q in range(p + 1, degA):
                kq = nk[q]; ka, kb = (kp, kq) if kp <= kq else (kq, kp)
                r2 = [i for i in range(degA) if i not in (p, q)]
                v2_ = pc * (4.0 * root_odd_fac * float(np.sum(Snr[np.ix_(r2, r2)])) + eh + sw_ef * float(np.sum(clnre[r2])))
                if v2_ > mu2_req[kv0, ka, kb]: mu2_req[kv0, ka, kb] = mu2_req[kv0, kb, ka] = v2_
                if kv0 == 1:
                    a, b_, c_, d_ = r2
                    pw = lambda i, j: 4.0 * root_odd_fac * (Snr[i, j] + Snr[j, i])
                    v2n = (att_pen * att_pen_23 * upg_map[1]) * (
                        pw(a, b_) * pw(c_, d_) + pw(a, c_) * pw(b_, d_) + pw(a, d_) * pw(b_, c_)
                    ) + 0.5 * (eh ** 2)
                    if v2n > mu2_2nd_req[ka, kb]: mu2_2nd_req[ka, kb] = mu2_2nd_req[kb, ka] = v2n

        E_out[kv0] = 1.0 + 4.0 * root_odd_fac * float(np.sum(Sf)) + eh
        b212 = (1.0 / c_by_k[kv0] if kv0 >= 2 else 0.0) * (2.0 ** (1.0 / 3.0))
        b21 = (1.0 / c_by_k[kv0] if kv0 >= 2 else 0.0) * (3.0 ** (1.0 / 3.0))
        cl_out[kv0] = (2.0 * root_odd_fac * b212 * float(np.sum(cle)) + 3.0 * b21 * cl1 + 2.0 * pure_ge5) if kv0 >= 2 else 0.0

    max_rat = max(
        float(np.max(mu2_req / np.maximum(1e-12, mu2_cert))),
        float(np.max(mu2_2nd_req / np.maximum(1e-12, mu2_2nd_cert))),
        float(np.max(mu1_req / np.maximum(1e-12, mu1_cert))),
    )
    ok_mc = bool(np.all(mu2_req <= mu2_cert) and np.all(mu2_2nd_req <= mu2_2nd_cert) and np.all(mu1_req <= mu1_cert))
    dt_2g = time.time() - t_2g
    dt_s2 = time.time() - t0_s2
    print(f"  [2G] ymcore FE_UPWARD DFS (m<={exact_m_max}, indep<={exact_indep_max}, hits={total_dfs_hits:,d}): "
          f"max_rat={max_rat:.5f}, ok_mc={ok_mc} (2G={dt_2g:.2f}s, total S2={dt_s2:.2f}s)", flush=True)
    if assert_pass:
        assert ok_mc and max_rat <= 1.0, f"MU contraction failed: max_rat={max_rat:.5f}"
    timings = {"prop": dt_prop, "dfs_2g": dt_2g, "s2_total": dt_s2}
    return (E_out, cl_out, rho_rig, rho_tail, max_rat, max_p_act, max_vis, total_dfs_hits,
            (mu2_req, mu2_2nd_req, mu1_req), asymp_m, timings)


def main():
    ap = argparse.ArgumentParser(description="Certified 4D Wilson SU(2) vs U(1) Frontier Runner (ymcore).")
    ap.add_argument("--beta", type=float, default=1.045)
    ap.add_argument("--c4", type=float, default=1.132)
    ap.add_argument("--c3", type=float, default=1.072)
    ap.add_argument("--c2", type=float, default=0.390)
    ap.add_argument("--m43", type=float, default=1.0095)
    ap.add_argument("--m32", type=float, default=1.0460)
    ap.add_argument("--m22", type=float, default=1.0150)
    ap.add_argument("--th43", type=float, default=0.55)
    ap.add_argument("--th32", type=float, default=0.40)
    ap.add_argument("--p-act-cap", type=float, default=0.2200)
    ap.add_argument("--th-mc", type=float, default=0.375)
    ap.add_argument("--mu-scale", type=float, default=1.0)
    ap.add_argument("--mu-json", type=str, default=None, help="Load custom MU witness JSON (or 'mu_witness' key)")
    ap.add_argument("--m-exact", type=int, default=48)
    ap.add_argument("--exact-m-max", type=int, default=12)
    ap.add_argument("--exact-indep-max", type=int, default=10)
    ap.add_argument("--bfs-mode", type=int, default=2, choices=[0, 1, 2])
    ap.add_argument("--n-sub-iv", type=int, default=2400)
    ap.add_argument("--dmax", type=int, default=11)
    ap.add_argument("--dmax-v", type=int, default=13)
    ap.add_argument("--backend", choices=["auto", "cpu", "metal"], default="auto")
    ap.add_argument("--mode", choices=["cert-gpu", "cert-cpu", "explore"], default="cert-cpu")
    ap.add_argument("--cache-dir", type=str, default=str(_REPO_ROOT / ".scratch" / "ymcore_cache"))
    ap.add_argument("--json-out", type=str, default=None)
    args = ap.parse_args()

    t_all = time.time()
    ymcore.init(0)
    st = ymcore.self_test()
    print("=" * 78, flush=True)
    print(f"ymcore 4D SU(2) Frontier Certifier (beta={args.beta}, mode={args.mode}, bfs_mode={args.bfs_mode}, "
          f"P-cores={st['pcore_threads']}, metal={st['metal_device']} ok={st['metal_ok']})", flush=True)
    print("=" * 78, flush=True)

    (max_eta, om1_ex, om2_ex_ratio, cm_BL), t_s0 = verify_section_0()
    n_com_splits, t_s0b = verify_sharp_com_rational()
    use_iv = (args.mode != "explore")
    lam12_lt, lam1_lt, lam32_lt, _, _, max_iv_def, t_s1 = compute_section_1_fast(
        args.beta, K=7, use_iv=use_iv, n_sub_iv=args.n_sub_iv,
    )
    _, _, sq4_arr, u3_arr = ymcore.su2_sq4_u3_tables(args.beta, n_th=721, n_al=37)

    t_g0 = time.time()
    graph = ymcore.SymGraph.hypercube_no8(L=4, mem_depth=7, cache_dir=args.cache_dir, reorder_bfs=True)
    t_geom = time.time() - t_g0
    backend = "cpu" if args.mode == "cert-cpu" else args.backend
    tx = ymcore.TransferEngine(graph, backend=backend)

    if args.mu_json:
        raw = json.load(open(args.mu_json))
        mu_d = raw["mu_witness"] if "mu_witness" in raw else raw
        MU2, MU2_2ND, MU1 = unpack_mu_tables(mu_d)
    else:
        MU2, MU2_2ND, MU1 = default_mu_cert_1022(scale=args.mu_scale, scale_2nd=args.mu_scale * args.mu_scale)

    C_TUP = (args.c4, args.c3, args.c2)
    M_TUP = (args.m43, args.m43, args.m32, args.m22)
    A_KP = 0.0002

    (E_out, cl_out, rho_rig, rho_tail, max_rat, max_p_act, max_vis,
     dfs_hits, mu_reqs, asymp_m, t2) = run_section_2_frontier(
        args.beta, C_TUP, M_TUP, A_KP, args.th_mc, args.p_act_cap,
        MU2, MU2_2ND, MU1, om1_ex, om2_ex_ratio, cm_BL,
        lam12_lt, lam1_lt, lam32_lt, sq4_arr, u3_arr,
        graph, tx, M_EXACT=args.m_exact, M_Q_END=140,
        exact_m_max=args.exact_m_max, exact_indep_max=args.exact_indep_max,
        rigor_mode=args.mode, assert_pass=True,
    )

    s3 = ymcore.section3_solve(
        args.beta, M_TUP, C_TUP,
        (E_out[4], E_out[3], E_out[2]), (cl_out[4], cl_out[3], cl_out[2]),
        max_eta, a_kp=A_KP, th43=args.th43, th32=args.th32,
        dmax=args.dmax, dmax_v=args.dmax_v,
        use_exact_k4_std=2, full_audit=True, exact_gmp_6j=True,
        bfs_mode=args.bfs_mode,
    )
    print(f"  [3] ymcore exact GMP 6j^2 (DMAX={args.dmax}, DMAX_V={args.dmax_v}, bfs_mode={args.bfs_mode}) in {s3['wall_sec']:.2f}s: "
          f"std4_ub={s3['std4_ub']:.4f}, core_max={s3['core_max']:.5f}, "
          f"audit_37_max={s3['audit_37_max']:.5f} ({s3['audit_37_worst'][0]}), "
          f"kt={s3['kt_verified']}, ok_M={s3['ok_M']}", flush=True)
    assert s3["converged"] and s3["kt_verified"] and s3["ok_M"] and s3["core_max"] < 1.0 and s3["audit_37_max"] < 1.0

    ctrl = ymcore.section4_controls(args.beta, C_TUP)
    print(f"  [4] ymcore Gate-1 controls in {ctrl['wall_sec']:.3f}s: "
          f"exact_su2={tuple(round(x, 4) for x in ctrl['exact_su2_bare'])}, "
          f"ab43_inf={ctrl['global_inf_ab43']:.5f} > 1.0", flush=True)

    wall_total = time.time() - t_all
    summary = {
        "beta": args.beta,
        "backend": tx.active_backend,
        "rigor_mode": args.mode,
        "bfs_mode": args.bfs_mode,
        "peeling_mode": "sharp_cauchy_schwarz_s3",
        "credits": list(C_TUP),
        "M_used": list(M_TUP),
        "M_req": list(s3["M_req"]),
        "th43": args.th43,
        "th32": args.th32,
        "a_kp": A_KP,
        "th_mc": args.th_mc,
        "asymp_m": asymp_m,
        "p_act": max_p_act,
        "p_act_cap": args.p_act_cap,
        "max_vis": max_vis,
        "use_iv": use_iv,
        "max_iv_lp_deficit": max_iv_def,
        "m_exact": args.m_exact,
        "exact_m_max": args.exact_m_max,
        "exact_indep_max": args.exact_indep_max,
        "dfs_directed_hits": dfs_hits,
        "sharp_com_splits_verified": n_com_splits,
        "sharp_com_rule": "1 (k=1), 2*sqrt(2) (k=2), 503/100 (k=3), 19*k^2 (k>=4)",
        "rho_rig": rho_rig,
        "rho_tail": rho_tail,
        "max_rat": max_rat,
        "mu_witness": pack_mu_tables(MU2, MU2_2ND, MU1),
        "E": {"E4": E_out[4], "E3": E_out[3], "E2": E_out[2]},
        "cl": {"cl4": cl_out[4], "cl3": cl_out[3], "cl2": cl_out[2]},
        "std4_ub_exact_6j2": s3["std4_ub"],
        "core_5": s3["core_5"],
        "core_max": s3["core_max"],
        "audit_37": s3["audit_37"],
        "audit_37_max": s3["audit_37_max"],
        "audit_37_worst": s3["audit_37_worst"],
        "dmax": args.dmax,
        "dmax_v": args.dmax_v,
        "controls": {k: v for k, v in ctrl.items() if k != "wall_sec"},
        "timings_sec": {
            "section_0": round(t_s0 + t_s0b, 3),
            "section_1_mpfr_iv": round(t_s1, 3),
            "symgraph_build_or_load": round(t_geom, 3),
            "section_2_prop_192_tail": round(t2["prop"], 3),
            "section_2_dfs_2g": round(t2["dfs_2g"], 3),
            "section_2_total": round(t2["s2_total"], 3),
            "section_3_6j2": round(s3["wall_sec"], 3),
            "section_4_controls": round(ctrl["wall_sec"], 3),
            "wall_total": round(wall_total, 3),
        },
        "wall_seconds": wall_total,
    }
    enforce_gate1_controls(summary)

    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(summary, f, indent=2)

    print("=" * 78, flush=True)
    print(f"CERTIFIED FRONTIER SUMMARY (beta={args.beta}, backend={tx.active_backend}, mode={args.mode}):", flush=True)
    print(f"  credits        : c = {C_TUP}", flush=True)
    print(f"  link norms     : M_req = {tuple(round(x, 5) for x in s3['M_req'])} <= M_used = {M_TUP}", flush=True)
    print(f"  no-8-ALL (dir) : rho = {rho_rig:.5f}, rho_tail = {rho_tail:.5f} < 1, max_rat = {max_rat:.5f} <= 1", flush=True)
    print(f"  Wigner 6j^2    : core_max = {s3['core_max']:.5f} < 1, audit_37_max = {s3['audit_37_max']:.5f} < 1", flush=True)
    print(f"  Gate-1 control : U(1) diverges, Abelianized K4&K3 global inf >= {ctrl['global_inf_ab43']:.5f} > 1", flush=True)
    print(f"  wall time      : {wall_total:.2f}s", flush=True)
    print("=" * 78, flush=True)

    tx.close()
    graph.close()


if __name__ == "__main__":
    main()
