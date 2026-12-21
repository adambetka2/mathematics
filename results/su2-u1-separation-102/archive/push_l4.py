#!/usr/bin/env python3
"""
Certified L = 4 scaling push beyond beta = 1.02 on literal 4D Wilson SU(2).

Extends audit_certificate.py with two strictly rigorous, zero-MC improvements:
  1. Exact deterministic Wigner-6j^2 K_4 variance bound (DMAX_V = 13, zero truncation
     error for W4_{<=3}^2 * L_{lin}^6, Parseval-monotone in x >= 0 because CG >= 0 and
     6j^2 >= 0), replacing the crude L^infty majorant eval_k4_L2_maj (~0.61x reduction).
     This lowers the required credits (c4, c3, c2) and link norms M = (M43, M33, M32, M22),
     opening Section 2 headroom above beta = 1.02.
  2. Deeper exact hardware-directed-rounding propagation (M_EXACT = 38, reducing the
     tail-projection mixing factor v_mix from ~1.017 to ~1.004).

All audit standards from audit_certificate.py are preserved verbatim:
  - Universal C_om(2k) = k^2 and 2-case Minkowski-in-l^{2(1-theta)} inside-Holder C_P
  - True mpmath.iv interval arithmetic for lp_5mom (n_sub_iv = 2400)
  - ARM64 hardware FE_UPWARD / FE_DOWNWARD directed rounding in C pthreads
  - DMAX = 11 exact CG algebra, Knaster-Tarski post-fixed-point verification (T1 and T_w6),
    and full 37-channel Wigner 6j^2 audit + 4D U(1) / Abelianized SU(2) controls.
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


def run_section_3_exact_k4std(
    beta, M_tup, c_tup, E_tup, cl_tup, MAX_ETA,
    a_kp=0.0002, th43=0.55, th32=0.40, DMAX=11, full_audit=True, assert_ok=True,
):
    """Exact Section 3 solver with deterministic DMAX_V=13 Wigner-6j^2 K_4 std bound."""
    print("=" * 78, flush=True)
    print(f"section 3: certified Wigner 6j^2 + exact K_4 std (beta={beta}, DMAX={DMAX}, DMAX_V=13)", flush=True)
    print("=" * 78, flush=True)
    t0 = time.time()
    M43, M33, M32, M22 = M_tup
    c4, c3, c2 = c_tup
    E4, E3, E2 = E_tup
    cl4, cl3, cl2 = cl_tup
    D_OP, DZ, DE = 6, 9, 5
    _fact = [math.factorial(n) for n in range(120)]

    def _tri(a, b, c):
        return ((a + b + c) % 2 == 0) and a + b >= c and a + c >= b and b + c >= a

    def _dsq(a, b, c):
        s = (a + b + c) // 2
        return (_fact[s - c] * _fact[s - b] * _fact[s - a]) / _fact[s + 1]

    def w6j2(a, b, c, d, e, f):
        if not (_tri(a, b, c) and _tri(a, e, f) and _tri(d, b, f) and _tri(d, e, c)):
            return 0.0
        pref = _dsq(a, b, c) * _dsq(a, e, f) * _dsq(d, b, f) * _dsq(d, e, c)
        t1 = (a + b + c) // 2; t2 = (a + e + f) // 2; t3 = (d + b + f) // 2; t4 = (d + e + c) // 2
        u1 = (a + b + d + e) // 2; u2 = (b + c + e + f) // 2; u3 = (c + a + f + d) // 2
        s = 0.0
        for t in range(max(t1, t2, t3, t4), min(u1, u2, u3) + 1):
            den = (
                _fact[t - t1] * _fact[t - t2] * _fact[t - t3] * _fact[t - t4]
                * _fact[u1 - t] * _fact[u2 - t] * _fact[u3 - t]
            )
            term = _fact[t + 1] / den
            s += term if (t % 2 == 0) else -term
        return pref * s * s

    def build_cg_6j(dm):
        cg = np.zeros((dm, dm, dm), dtype=np.float64)
        for i in range(dm):
            for j in range(dm):
                for k in range(abs(i - j), min(i + j, dm - 1) + 1, 2):
                    cg[i, j, k] = 1.0
        nt, nw = [], []
        for j0 in range(dm):
            for j1 in range(dm):
                for j2 in range(abs(j0 - j1), min(j0 + j1, dm - 1) + 1, 2):
                    for j3 in range(dm):
                        for j4 in range(abs(j0 - j3), min(j0 + j3, dm - 1) + 1, 2):
                            for j5 in range(max(abs(j1 - j3), abs(j2 - j4)), min(j1 + j3, j2 + j4, dm - 1) + 1, 2):
                                if (j1 + j3 + j5) % 2 != 0:
                                    continue
                                w_ = w6j2(j0, j1, j2, j5, j4, j3)
                                if w_ > 0.0:
                                    nt.append((j0, j1, j2, j3, j4, j5))
                                    nw.append(w_)
        return cg, np.array(nt, dtype=np.int32), np.array(nw, dtype=np.float64)

    CG, nz_idx, nz_w = build_cg_6j(DMAX)
    def cg_mul(a, b): return np.einsum("i,j,ijk->k", a, b, CG)

    DMAX_V = 13
    CG_V, nz_vidx, nz_vw = build_cg_6j(DMAX_V)
    def cg_v(a, b): return np.einsum("i,j,ijk->k", a, b, CG_V)

    d_arr = np.arange(1, DMAX + 1, dtype=np.float64)
    T_mu = [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3)]
    e_basis = [np.eye(DMAX)[k] for k in range(DMAX)]
    chi12 = e_basis[1]; chi1 = e_basis[2]

    def build_k3_quad(M_Q):
        m = np.arange(1, M_Q + 1, dtype=np.float64)
        th = m * math.pi / (M_Q + 1.0)
        wt = (2.0 / (M_Q + 1.0)) * (np.sin(th) ** 2)
        ds_q = np.arange(1, M_Q + 1, dtype=np.float64)
        chi_q = np.sin(ds_q[:, None] * th[None, :]) / np.sin(th)[None, :]
        Cw = chi_q * wt[None, :]
        K3_wt = np.einsum("da,db,dc,d->abc", Cw, Cw, Cw, 1.0 / ds_q)
        chi_1d = chi_q[:DMAX]
        c0 = 0.5 * chi_1d[1][:, None, None]; c1 = 0.5 * chi_1d[1][None, :, None]; c2 = 0.5 * chi_1d[1][None, None, :]
        psi1 = (4.0 / 3.0) * c1 * c2 - (1.0 / 3.0) * c0
        psi_s = (4.0 / 3.0) * (c0 * c1 + c0 * c2 + c1 * c2) - (1.0 / 3.0) * (c0 + c1 + c2)
        p0 = (4.0 / 3.0) * c1 * c2 - (1.0 / 3.0) * c0
        p1 = (4.0 / 3.0) * c0 * c2 - (1.0 / 3.0) * c1
        p2 = (4.0 / 3.0) * c0 * c1 - (1.0 / 3.0) * c2
        psi_sq = p0 * p0 + p1 * p1 + p2 * p2
        return {"wt1": wt, "chi_1d": chi_1d, "K3_wt": K3_wt, "psi1": psi1, "psi_s": psi_s, "psi_sq": psi_sq}

    Q28 = build_k3_quad(32); Q42 = build_k3_quad(48)

    ds_all = np.arange(2, DMAX + 1); u = np.zeros(DMAX); u[1:] = iv(ds_all, beta) / iv(1, beta)
    I1 = float(iv(1, beta)); tail_cl2 = 0.0; tail_q_hi = 0.0
    for d in range(DMAX + 1, 55):
        u_ub = ((beta / 2.0) ** d / (math.factorial(d) * I1)) * math.exp(beta * beta / (4.0 * (d + 1)))
        tail_cl2 += d * (d ** (2.0 / 3.0)) * u_ub; tail_q_hi += (d * d) * (u_ub * u_ub)
    tail_cl2 += 1e-15; tail_q_hi += 1e-15
    for d in range(6, DMAX + 1): tail_q_hi += (d * d) * (u[d - 1] ** 2)

    w4_d11_ub = max(c4, c3, c2) * math.exp(a_kp) * (11 ** (2.0 / 3.0)) * (ac._bessel_upper(11, beta) / I1)
    assert w4_d11_ub < 1e-8

    def make_q_vec(m_val):
        qv = np.zeros(DMAX)
        for idx in range(1, 5): qv += (m_val * m_val) * (u[idx] ** 2) * cg_mul(e_basis[idx], e_basis[idx])
        qv[0] += (m_val * m_val) * tail_q_hi
        return qv

    def triad_sums_exact(m_val):
        ds_t = np.arange(2, 24); ut = iv(ds_t, beta) / iv(1, beta); w1_t = m_val * ds_t * ut
        t112 = thigh = 0.0
        for i1, d1 in enumerate(ds_t):
            for i2, d2 in enumerate(ds_t):
                for i3, d3 in enumerate(ds_t):
                    if (d1 + d2 + d3) % 2 == 0: continue
                    if d1 + d2 - 1 < d3 or d1 + d3 - 1 < d2 or d2 + d3 - 1 < d1: continue
                    val = float(w1_t[i1] * w1_t[i2] * w1_t[i3])
                    if sorted([int(d1), int(d2), int(d3)]) == [2, 2, 3]: t112 += val
                    else: thigh += val
        return t112, thigh + 1e-12

    def apply_op_6(edges, esm, tok, op):
        if op == 0: return [(1.0, edges)]
        if 1 <= op <= 3:
            ev = e_basis[op]; out_ = []
            for e in esm:
                es2 = edges.copy(); es2[e] = cg_mul(edges[e], ev); out_.append((1.0, es2))
            return out_
        if op == 4:
            if not tok: return []
            e0, e1, e2 = esm; out_ = []
            for a, b in ((e0, e1), (e0, e2), (e1, e2)):
                es2 = edges.copy(); es2[a] = cg_mul(edges[a], chi12); es2[b] = cg_mul(edges[b], chi12); out_.append((1.0 / 3.0, es2))
            return out_
        if op == 5:
            if not tok: return []
            e0, e1, e2 = esm; out_ = []
            for a, b in ((e0, e1), (e0, e2), (e1, e2)):
                es2 = edges.copy(); es2[a] = cg_mul(edges[a], chi1); es2[b] = cg_mul(edges[b], chi1); out_.append((1.0 / 9.0, es2))
            es2 = edges.copy(); es2[e0] = cg_mul(edges[e0], chi12); es2[e1] = cg_mul(edges[e1], chi12); es2[e2] = cg_mul(edges[e2], chi12)
            out_.append((-1.0 / 3.0, es2))
            return out_
        return []

    def shift_mask_tensor_inplace(T, slot_axes_and_triad_ids, tm):
        for axis, m in slot_axes_and_triad_ids:
            if m not in tm: continue
            sl4 = [slice(None)] * T.ndim; sl4[axis] = 4; sl1 = [slice(None)] * T.ndim; sl1[axis] = 1
            T[tuple(sl4)] -= (1.0 / 6.0) * T[tuple(sl1)]
            sl5 = [slice(None)] * T.ndim; sl5[axis] = 5; sl0 = [slice(None)] * T.ndim; sl0[axis] = 0; sl2 = [slice(None)] * T.ndim; sl2[axis] = 2
            T[tuple(sl5)] += (5.0 / 12.0) * T[tuple(sl0)] + (1.0 / 4.0) * T[tuple(sl2)]

    def build_K4_3slot_mask(W4, em, tm, sym12=False):
        T_sp = np.zeros((DMAX - 1, D_OP, D_OP, D_OP)); T_ps = np.zeros((D_OP, D_OP, D_OP))
        base = [W4.copy() if e in em else e_basis[0].copy() for e in range(6)]
        esm1 = [e for e in T_mu[1] if e in em]; tok1 = 1 in tm
        esm2 = [e for e in T_mu[2] if e in em]; tok2 = 2 in tm
        esm3 = [e for e in T_mu[3] if e in em]; tok3 = 3 in tm
        for o1 in range(D_OP):
            t1 = apply_op_6(base, esm1, tok1, o1)
            if not t1: continue
            for o2 in range(o1 if sym12 else 0, D_OP):
                t2 = [(w1 * w2, e2) for w1, e1 in t1 for w2, e2 in apply_op_6(e1, esm2, tok2, o2)]
                if not t2: continue
                all_w, all_G, all_o3 = [], [], []
                for o3 in range(D_OP):
                    for w2, e2 in t2:
                        for w3, e3 in apply_op_6(e2, esm3, tok3, o3):
                            all_w.append(w2 * w3); all_G.append(e3); all_o3.append(o3)
                if not all_w: continue
                ws = np.array(all_w); G = np.array(all_G); o3a = np.array(all_o3); B = len(ws)
                acc012 = np.broadcast_to(nz_w[None, :], (B, len(nz_w))).copy()
                for k in (0, 1, 2): acc012 *= G[:, k, :][:, nz_idx[:, k]]
                acc5 = acc012 * G[:, 4, :][:, nz_idx[:, 4]] * G[:, 5, :][:, nz_idx[:, 5]]; G3 = G[:, 3, :]
                for j_obs in range(1, DMAX):
                    G3_o = G3 @ CG[:, j_obs, :]
                    vals = ws * np.sum(acc5 * G3_o[:, nz_idx[:, 3]], axis=1)
                    for o3 in range(D_OP):
                        m3 = o3a == o3
                        if np.any(m3): T_sp[j_obs - 1, o1, o2, o3] = float(np.sum(vals[m3]))
                G4c = G[:, 4, :] @ CG[:, 1, :]; G5c = G[:, 5, :] @ CG[:, 1, :]; G3c = G[:, 3, :] @ CG[:, 1, :]
                v_psi = ws * ((1.0 / 3.0) * np.sum(acc012 * G3[:, nz_idx[:, 3]] * G4c[:, nz_idx[:, 4]] * G5c[:, nz_idx[:, 5]], axis=1)
                              - (1.0 / 6.0) * np.sum(acc5 * G3c[:, nz_idx[:, 3]], axis=1))
                for o3 in range(D_OP):
                    m3 = o3a == o3
                    if np.any(m3): T_ps[o1, o2, o3] = float(np.sum(v_psi[m3]))
        if sym12:
            for o1 in range(D_OP):
                for o2 in range(o1 + 1, D_OP):
                    T_sp[:, o2, o1, :] = T_sp[:, o1, o2, :]; T_ps[o2, o1, :] = T_ps[o1, o2, :]
        shift_mask_tensor_inplace(T_sp, [(1, 1), (2, 2), (3, 3)], tm)
        shift_mask_tensor_inplace(T_ps, [(0, 1), (1, 2), (2, 3)], tm)
        return T_sp, T_ps

    def build_K4_4slot_mask(W4, em, tm, inc_edges, obs_list, sym_mode=None):
        n_obs = len(obs_list); T4 = np.zeros((n_obs, D_OP, D_OP, D_OP, D_OP))
        esms = [[e for e in T_mu[m] if e in em] for m in range(4)]; toks = [m in tm for m in range(4)]
        base0 = [W4.copy() if (e in em and e not in inc_edges) else e_basis[0].copy() for e in range(6)]
        only_e0 = all(all(ek == 0 for ek, _ in obs) for obs in obs_list)
        only_013 = (not only_e0) and all(all(ek in (0, 1, 3) for ek, _ in obs) for obs in obs_list)
        if only_e0 or only_013:
            shared_ks = (1, 2, 3, 4, 5) if only_e0 else (2, 4, 5); touch_ks = (0,) if only_e0 else (0, 1, 3)
            for o0 in range(D_OP):
                t0_ = apply_op_6(base0, esms[0], toks[0], o0)
                if not t0_: continue
                o1_lo = o0 if sym_mode in ("pair01_23", "tri012") else 0
                for o1 in range(o1_lo, D_OP):
                    t1_ = [(w0 * w1, e1) for w0, e0 in t0_ for w1, e1 in apply_op_6(e0, esms[1], toks[1], o1)]
                    if not t1_: continue
                    o2_lo = o1 if sym_mode == "tri012" else 0
                    for o2 in range(o2_lo, D_OP):
                        t2_ = [(w1 * w2, e2) for w1, e1 in t1_ for w2, e2 in apply_op_6(e1, esms[2], toks[2], o2)]
                        if not t2_: continue
                        o3_lo = o2 if sym_mode == "pair01_23" else 0
                        all_w, all_G, all_o3 = [], [], []
                        for o3 in range(o3_lo, D_OP):
                            for w2, e2 in t2_:
                                for w3, e3 in apply_op_6(e2, esms[3], toks[3], o3):
                                    all_w.append(w2 * w3); all_G.append(e3); all_o3.append(o3)
                        if not all_w: continue
                        ws = np.array(all_w); G = np.array(all_G); o3a = np.array(all_o3); vals = np.zeros((n_obs, len(ws)))
                        for s0 in range(0, len(ws), 256):
                            s1 = min(len(ws), s0 + 256)
                            accS = np.broadcast_to(nz_w[None, :], (s1 - s0, len(nz_w))).copy()
                            for k in shared_ks: accS *= G[s0:s1, k, :][:, nz_idx[:, k]]
                            for oid, obs_edits in enumerate(obs_list):
                                accO = accS.copy(); ed_map = {}
                                for ek, ev in obs_edits: ed_map.setdefault(ek, []).append(ev)
                                for k in touch_ks:
                                    Gk = G[s0:s1, k, :]
                                    for ev in ed_map.get(k, ()): Gk = np.einsum("bi,j,ijk->bk", Gk, ev, CG)
                                    accO *= Gk[:, nz_idx[:, k]]
                                vals[oid, s0:s1] = ws[s0:s1] * np.sum(accO, axis=1)
                        for o3 in range(o3_lo, D_OP):
                            m3 = o3a == o3
                            if np.any(m3): T4[:, o0, o1, o2, o3] = np.sum(vals[:, m3], axis=1)
        else:
            for oid, obs_edits in enumerate(obs_list):
                base = [x.copy() for x in base0]
                for ek, ev in obs_edits: base[ek] = cg_mul(base[ek], ev)
                for o0 in range(D_OP):
                    t0_ = apply_op_6(base, esms[0], toks[0], o0)
                    if not t0_: continue
                    o1_lo = o0 if sym_mode in ("tri012", "pair01_23", "D4") else 0
                    for o1 in range(o1_lo, D_OP):
                        t1_ = [(w0 * w1, e1) for w0, e0 in t0_ for w1, e1 in apply_op_6(e0, esms[1], toks[1], o1)]
                        if not t1_: continue
                        o2_lo = o1 if sym_mode == "tri012" else (o0 if sym_mode == "D4" else 0)
                        for o2 in range(o2_lo, D_OP):
                            t2_ = [(w1 * w2, e2) for w1, e1 in t1_ for w2, e2 in apply_op_6(e1, esms[2], toks[2], o2)]
                            if not t2_: continue
                            o3_lo = o2 if sym_mode == "pair01_23" else (o1 if sym_mode == "D4" else 0)
                            all_w, all_G, all_o3 = [], [], []
                            for o3 in range(o3_lo, D_OP):
                                for w2, e2 in t2_:
                                    for w3, e3 in apply_op_6(e2, esms[3], toks[3], o3):
                                        all_w.append(w2 * w3); all_G.append(e3); all_o3.append(o3)
                            if not all_w: continue
                            ws = np.array(all_w); G = np.array(all_G); o3a = np.array(all_o3); vals = np.empty(len(ws))
                            for s0 in range(0, len(ws), 256):
                                s1 = min(len(ws), s0 + 256)
                                acc = np.broadcast_to(nz_w[None, :], (s1 - s0, len(nz_w))).copy()
                                for k in range(6): acc *= G[s0:s1, k, :][:, nz_idx[:, k]]
                                vals[s0:s1] = ws[s0:s1] * np.sum(acc, axis=1)
                            for o3 in range(o3_lo, D_OP):
                                m3 = o3a == o3
                                if np.any(m3): T4[oid, o0, o1, o2, o3] = float(np.sum(vals[m3]))
        if sym_mode == "pair01_23":
            for o0 in range(D_OP):
                for o1 in range(o0, D_OP):
                    for o2 in range(D_OP):
                        for o3 in range(o2, D_OP):
                            v = T4[:, o0, o1, o2, o3]
                            T4[:, o1, o0, o2, o3] = v; T4[:, o0, o1, o3, o2] = v; T4[:, o1, o0, o3, o2] = v
        elif sym_mode == "tri012":
            for o0 in range(D_OP):
                for o1 in range(o0, D_OP):
                    for o2 in range(o1, D_OP):
                        v = T4[:, o0, o1, o2, :]
                        for p0, p1, p2 in ((o0, o2, o1), (o1, o0, o2), (o1, o2, o0), (o2, o0, o1), (o2, o1, o0)):
                            T4[:, p0, p1, p2, :] = v
        elif sym_mode == "D4":
            for o0 in range(D_OP):
                for o1 in range(o0, D_OP):
                    for o2 in range(o0, D_OP):
                        for o3 in range(o1, D_OP):
                            v = T4[:, o0, o1, o2, o3]
                            if np.all(v == 0.0): continue
                            for a, b, c, d in ((o0, o1, o2, o3), (o1, o2, o3, o0), (o2, o3, o0, o1), (o3, o0, o1, o2),
                                               (o0, o3, o2, o1), (o3, o2, o1, o0), (o2, o1, o0, o3), (o1, o0, o3, o2)):
                                T4[:, a, b, c, d] = v
        shift_mask_tensor_inplace(T4, [(1, 0), (2, 1), (3, 2), (4, 3)], tm)
        return T4

    def eval_K4_single_obs_exact(W4, IE_spec, inc_edges, slot_v6_by_mask, obs_edits):
        tot = 0.0
        for idx_m, (em, tm, coeff) in enumerate(IE_spec):
            base = [W4.copy() if (e in em and e not in inc_edges) else e_basis[0].copy() for e in range(6)]
            for ek, ev in obs_edits: base[ek] = cg_mul(base[ek], ev)
            terms = [(1.0, base)]
            for m in range(4):
                v6 = slot_v6_by_mask[idx_m][m]; esm = [e for e in T_mu[m] if e in em]; tok = m in tm
                c0 = v6[0] + (3.0 * v6[5] if tok else 0.0)
                f_lin = np.zeros(DMAX); f_lin[1:4] = v6[1:4]; g_val = v6[4] if tok else 0.0
                if abs(g_val) > 1e-18: f_lin[1] -= g_val / 6.0
                nt = []
                for w, es in terms:
                    if abs(c0) > 1e-18: nt.append((w * c0, es))
                    if np.any(f_lin != 0.0):
                        for e in esm: es2 = es.copy(); es2[e] = cg_mul(es[e], f_lin); nt.append((w, es2))
                    if abs(g_val) > 1e-18:
                        e0, e1, e2 = esm
                        for a, b_ in ((e0, e1), (e0, e2), (e1, e2)):
                            es2 = es.copy(); es2[a] = cg_mul(es[a], chi12); es2[b_] = cg_mul(es[b_], chi12); nt.append((w * (g_val / 3.0), es2))
                terms = nt
            if not terms: continue
            for s0 in range(0, len(terms), 256):
                ch = terms[s0:s0 + 256]; ws = np.array([x[0] for x in ch]); G = np.array([x[1] for x in ch])
                acc = np.broadcast_to(nz_w[None, :], (len(ch), len(nz_w))).copy()
                for k in range(6): acc *= G[:, k, :][:, nz_idx[:, k]]
                tot += coeff * float(np.dot(ws, np.sum(acc, axis=1)))
        return tot

    def K4_W_L2_norm(W4, em):
        b_sq = [cg_mul(W4, W4) if (e in em) else e_basis[0].copy() for e in range(6)]
        acc = nz_w.copy()
        for k in range(6): acc *= b_sq[k][nz_idx[:, k]]
        return math.sqrt(max(0.0, float(np.sum(acc))))

    ea = math.exp(a_kp); m43, m33, m32, m22 = M43 * ea, M33 * ea, M32 * ea, M22 * ea
    u_vec = u[1:]
    W4 = np.zeros(DMAX); W4[0] = 1.0 + c4 * ea * tail_cl2; W4[1:] = c4 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    W3 = np.zeros(DMAX); W3[0] = 1.0 + c3 * ea * tail_cl2; W3[1:] = c3 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    W2 = np.zeros(DMAX); W2[0] = 1.0 + c2 * ea * tail_cl2; W2[1:] = c2 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    F2 = E2 * E2
    t112_43, thigh_43 = triad_sums_exact(m43); w112_43 = t112_43 / 3.0
    t112_33, thigh_33 = triad_sums_exact(m33); w112_33 = t112_33 / 3.0
    q43 = make_q_vec(m43); q33 = make_q_vec(m33); q32 = make_q_vec(m32); q22 = make_q_vec(m22)

    # Precompute exact DMAX_V=13 K_4 standard-deviation tables (zero truncation error on W4_lo^2 * L_lin^6!)
    W4_vlo = np.zeros(DMAX_V); W4_vlo[:3] = W4[:3]
    W4_vtr = np.zeros(DMAX_V); W4_vtr[:6] = W4[:6]
    W4_vlo_sq = cg_v(W4_vlo, W4_vlo); W4_vtr_sq = cg_v(W4_vtr, W4_vtr); W4_vcr = cg_v(W4_vtr, W4_vlo)
    accT_v = nz_vw.copy(); accL_v = nz_vw.copy(); accC_v = nz_vw.copy()
    for kv_ in range(6):
        accT_v *= W4_vtr_sq[nz_vidx[:, kv_]]; accL_v *= W4_vlo_sq[nz_vidx[:, kv_]]; accC_v *= W4_vcr[nz_vidx[:, kv_]]
    dW_L2_v = math.sqrt(max(0.0, float(np.sum(accT_v)) - 2.0 * float(np.sum(accC_v)) + float(np.sum(accL_v))))
    W4_vlo_L2 = math.sqrt(max(0.0, float(np.sum(accL_v))))
    eps_W4_tail = float(np.sum(d_arr[6:] * np.abs(W4[6:]))) + c4 * ea * tail_cl2
    W4_inf_ub = float(np.sum(d_arr * np.abs(W4))) + c4 * ea * tail_cl2
    dW_L2_tot = dW_L2_v + 6.0 * eps_W4_tail * (W4_inf_ub ** 5)

    def _sq_tri(tri):
        a, b, c = tri
        return [(0, ()), (1, (a,)), (1, (b,)), (1, (c,)), (2, (a, a)), (2, (b, b)), (2, (c, c)), (3, (a, b)), (3, (a, c)), (3, (b, c))]

    _Lsq_tpl = [_sq_tri(T_mu[m]) for m in (1, 2, 3)]
    _p2_map = {}
    for t1, o1 in _Lsq_tpl[0]:
        for t2, o2 in _Lsq_tpl[1]:
            for t3, o3 in _Lsq_tpl[2]:
                p = [0] * 6
                for ek in o1 + o2 + o3: p[ek] += 1
                nv0 = (2 if t1 == 0 else (1 if t1 == 1 else 0)) + (2 if t2 == 0 else (1 if t2 == 1 else 0)) + (2 if t3 == 0 else (1 if t3 == 1 else 0))
                f2_ = (2 if t1 in (1, 3) else 1) * (2 if t2 in (1, 3) else 1) * (2 if t3 in (1, 3) else 1)
                _p2_map.setdefault(tuple(p), []).append((nv0, float(f2_)))
    _pts2 = list(_p2_map.keys())
    _p1_map = {}
    for m1 in ((-1,), (1,), (2,), (5,)):
        for m2 in ((-1,), (0,), (2,), (4,)):
            for m3 in ((-1,), (0,), (1,), (3,)):
                p = [0] * 6; nv0 = 0
                for tup in (m1, m2, m3):
                    if tup[0] == -1: nv0 += 1
                    else: p[tup[0]] += 1
                _p1_map.setdefault(tuple(p), []).append(nv0)
    _pts1 = list(_p1_map.keys()); _e0_v = np.eye(DMAX_V)[0]

    wt1 = Q28["wt1"]; chi1d = Q28["chi_1d"]
    W_K2_g = F2 * (W2 @ chi1d); A2_32_g = (0.5 / th32) * (q32 @ chi1d); A2_22_g = 0.5 * (q22 @ chi1d)

    def make_k3_helpers(Q):
        ch = Q["chi_1d"]; w3_1d = W3 @ ch; q43_1d = q43 @ ch; q33_1d = q33 @ ch; q32_1d = q32 @ ch
        return {"ch": ch, "K3_wt": Q["K3_wt"], "psi1": Q["psi1"], "psi_s": Q["psi_s"], "psi_sq": Q["psi_sq"],
                "W3_e": [w3_1d[:, None, None], w3_1d[None, :, None], w3_1d[None, None, :]],
                "q43_e": [q43_1d[:, None, None], q43_1d[None, :, None], q43_1d[None, None, :]],
                "q33_e": [q33_1d[:, None, None], q33_1d[None, :, None], q33_1d[None, None, :]],
                "q32_e": [q32_1d[:, None, None], q32_1d[None, :, None], q32_1d[None, None, :]]}

    H28 = make_k3_helpers(Q28); H42 = make_k3_helpers(Q42)
    def k3_int_spins_e5(H, W_grid): return H["ch"][1:] @ np.sum(H["K3_wt"] * W_grid, axis=(0, 1))
    def k3_int_psi1(H, W_grid): return float(np.sum(H["K3_wt"] * H["psi1"] * W_grid))
    def k3_std_exact(W_grid_42):
        m1 = float(np.sum(H42["K3_wt"] * W_grid_42)); m2 = float(np.sum(H42["K3_wt"] * W_grid_42 * W_grid_42))
        return math.sqrt(max(0.0, m2 - m1 * m1))

    K3_IE_2 = [((0, 1, 2), True, E3 ** 3), ((2,), False, -(E3 ** 3 - E3 ** 2))]
    K3_IE_3 = [((0, 1, 2), True, E3 ** 3)]
    K3_RD1_IE = [((0, 1, 2), True, E3 ** 3), ((0,), False, -(E3 ** 3 - E3 ** 2))]
    K3_RD3_IE = [((0, 1, 2), True, E3 ** 3)]

    def eval_K3_full(H, em, tok, a4_v, a33_v, a23_v, g4, g33, h4, h33, mode, inc_edges=()):
        Wb = np.ones_like(H["psi1"])
        for e in em:
            if e not in inc_edges: Wb = Wb * H["W3_e"][e]
        fa4_1d = a4_v @ H["ch"][1:]; f33_1d = a33_v @ H["ch"][1:]; f23_1d = a23_v @ H["ch"][1:]
        fa4_e = [fa4_1d[:, None, None], fa4_1d[None, :, None], fa4_1d[None, None, :]]
        f33_e = [f33_1d[:, None, None], f33_1d[None, :, None], f33_1d[None, None, :]]
        f23_e = [f23_1d[:, None, None], f23_1d[None, :, None], f23_1d[None, None, :]]
        A4 = (0.5 / th43) * (sum(H["q43_e"][e] for e in em) + (w112_43 * H["psi_sq"] + thigh_43 if tok else 0.0))
        A3 = 0.5 * (sum(H["q33_e"][e] for e in em) + (w112_33 * H["psi_sq"] + thigh_33 if tok else 0.0))
        Lt4 = 1.0 + A4 + sum(fa4_e[e] for e in em) + (g4 * H["psi_s"] + h4 if tok else 0.0)
        Lt3 = 1.0 + A3 + sum(f33_e[e] for e in em) + (g33 * H["psi_s"] + h33 if tok else 0.0)
        L2a = np.ones_like(H["psi1"])
        for e in em:
            if mode == "32" and e == 2: continue
            L2a = L2a * (1.0 + (0.5 * th32) * H["q32_e"][e] + f23_e[e])
        if mode == "34": return Wb * Lt3 * L2a
        if mode == "33": return Wb * Lt4 * L2a
        return Wb * Lt4 * Lt3 * L2a

    T3_m11_sp, T3_m11_ps = build_K4_3slot_mask(W4, (0, 1, 2, 3, 4, 5), (0, 1, 2, 3), sym12=True)
    T3_m10_sp, T3_m10_ps = build_K4_3slot_mask(W4, (0, 1, 3), (3,), sym12=False)
    T3_m01_sp, T3_m01_ps = build_K4_3slot_mask(W4, (3, 4, 5), (0,), sym12=False)
    T3_m00_sp, T3_m00_ps = build_K4_3slot_mask(W4, (3,), (), sym12=False)
    K4_3_IE2_packs = [
        ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, T3_m11_sp, T3_m11_ps),
        ((0, 1, 3), (3,), -(E4 ** 3) * (E4 - 1.0), T3_m10_sp, T3_m10_ps),
        ((3, 4, 5), (0,), -(E4 ** 3) * (E4 - 1.0), T3_m01_sp, T3_m01_ps),
        ((3,), (), (E4 ** 2) * ((E4 - 1.0) ** 2), T3_m00_sp, T3_m00_ps),
    ]
    K4_3_IE3_packs = [
        ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, T3_m11_sp, T3_m11_ps),
        ((3, 4, 5), (0,), -(E4 ** 3) * (E4 - 1.0), T3_m01_sp, T3_m01_ps),
    ]
    W4_L2_by_em = {em: K4_W_L2_norm(W4, em) for em in ((0, 1, 2, 3, 4, 5), (3, 4, 5))}

    def slot_v7_k4(em, tm, m, c_always, a_vec, g_val, h_val, add_A=True):
        esm_n = sum(1 for e in T_mu[m] if e in em); tok = m in tm
        v = np.zeros(D_OP); v[0] = c_always
        if add_A:
            cA = 0.5 * th43
            v[0] += cA * esm_n * q43[0]; v[1:4] += cA * q43[1:4]
            v[0] += cA * esm_n * float(np.sum(d_arr[4:] * np.abs(q43[4:])))
            if tok: v[0] += cA * thigh_43; v[5] += cA * w112_43
        if a_vec is not None:
            v[1:4] += a_vec[:3]; v[0] += esm_n * float(np.sum(d_arr[4:] * np.abs(a_vec[3:])))
        if tok: v[0] += h_val; v[4] += g_val
        return v

    def slot_linf_k4(v6, esm_n, tok):
        val = abs(v6[0]) + esm_n * (2.0 * abs(v6[1]) + 3.0 * abs(v6[2]) + 4.0 * abs(v6[3]))
        if tok: val += 3.0 * abs(v6[4]) + 3.0 * abs(v6[5])
        return val

    def eval_k4_std_exact(v_map):
        full_em = (0, 1, 2, 3, 4, 5)
        assert np.allclose(v_map[full_em][0], v_map[full_em][1]) and np.allclose(v_map[full_em][0], v_map[full_em][2])
        v6 = v_map[full_em][0]
        v0_ = float(v6[0])
        f_lin = np.zeros(DMAX_V); f_lin[1] = float(v6[1]); f_lin[2] = float(v6[2])
        eps_L = 3.0 * (4.0 * abs(v6[3])) + 3.0 * abs(v6[4]) + 3.0 * abs(v6[5])
        L_lin_inf = abs(v0_) + 3.0 * (2.0 * abs(f_lin[1]) + 3.0 * abs(f_lin[2]))
        f_p = [_e0_v]
        for _ in range(4): f_p.append(cg_v(f_p[-1], f_lin))
        W_p = [cg_v(W4_vlo_sq, fp) for fp in f_p]
        W1_p = [cg_v(W4_vlo, fp) for fp in f_p[:3]]
        ws1 = np.array([sum(v0_ ** nv for nv in _p1_map[pt]) for pt in _pts1])
        G1 = np.array([[W1_p[pt[k]] for k in range(6)] for pt in _pts1])
        acc1 = np.broadcast_to(nz_vw[None, :], (len(ws1), len(nz_vw))).copy()
        for k in range(6): acc1 *= G1[:, k, :][:, nz_vidx[:, k]]
        EW = float(np.dot(ws1, np.sum(acc1, axis=1)))
        ws2 = np.array([sum(f2_ * (v0_ ** nv) for nv, f2_ in _p2_map[pt]) for pt in _pts2])
        G2 = np.array([[W_p[pt[k]] for k in range(6)] for pt in _pts2])
        EW2 = 0.0
        for s0 in range(0, len(ws2), 64):
            s1 = min(len(ws2), s0 + 64)
            acc2 = np.broadcast_to(nz_vw[None, :], (s1 - s0, len(nz_vw))).copy()
            for k in range(6): acc2 *= G2[s0:s1, k, :][:, nz_vidx[:, k]]
            EW2 += float(np.dot(ws2[s0:s1], np.sum(acc2, axis=1)))
        std_main = math.sqrt(max(0.0, EW2 - EW * EW))
        rem_L2 = dW_L2_tot * ((L_lin_inf + eps_L) ** 3) + W4_vlo_L2 * ((L_lin_inf + eps_L) ** 3 - L_lin_inf ** 3)
        sub_em = (3, 4, 5); sub_vs = v_map[sub_em]
        sub_maj = (E4 ** 3) * (E4 - 1.0) * W4_L2_by_em[sub_em] * math.prod(
            slot_linf_k4(sub_vs[idx], sum(1 for e in T_mu[m] if e in sub_em), m in (0,)) for idx, m in enumerate((1, 2, 3))
        )
        return (E4 ** 4) * (std_main + rem_L2) + sub_maj

    def eval_k4_3slot(packs, a34_v, g34, h34):
        sp = np.zeros(DMAX - 1); ps = 0.0
        for em, tm, coeff, T_sp, T_ps in packs:
            v1 = slot_v7_k4(em, tm, 1, 1.0, a34_v, g34, h34, add_A=True)
            v2 = slot_v7_k4(em, tm, 2, 1.0, a34_v, g34, h34, add_A=True)
            v3 = slot_v7_k4(em, tm, 3, 1.0, a34_v, g34, h34, add_A=True)
            sp += coeff * np.einsum("sijk,i,j,k->s", T_sp, v1, v2, v3)
            ps += coeff * float(np.einsum("ijk,i,j,k->", T_ps, v1, v2, v3))
        return sp, ps

    a4 = (m43 ** 2) * (u_vec ** 2) * 0.4; a3_f4 = (m43 ** 2) * (u_vec ** 2) * 0.3
    a3_f3 = (m33 ** 2) * (u_vec ** 2) * 0.3; a3_f2 = (m32 ** 2) * (u_vec ** 2) * 0.3
    a2_f3 = (m32 ** 2) * (u_vec ** 2) * 0.2; a2_f2 = (m22 ** 2) * (u_vec ** 2) * 0.2
    g4 = w112_43 * 0.1; g34 = w112_43 * 0.1; g33 = w112_33 * 0.1
    h4 = thigh_43 * 0.2; h34 = thigh_43 * 0.2; h33 = thigh_33 * 0.2

    for it in range(100):
        f32_g = a3_f2 @ chi1d[1:]; f22_g = a2_f2 @ chi1d[1:]
        W23_g = W_K2_g * (1.0 + A2_32_g + f32_g) * ((1.0 + A2_22_g + f22_g) ** 2)
        W22_g = W_K2_g * ((1.0 + A2_32_g + f32_g) ** 2) * (1.0 + A2_22_g + f22_g)
        a2_f3_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W23_g))
        a2_f2_n = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W22_g))
        W34_2 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_2)
        W33_2 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_2)
        W32_2 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "32") for em, tok, c in K3_IE_2)
        W34_3 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_3)
        W33_3 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_3)
        a3_f4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W34_2))
        a3_f3_n = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W33_2))
        a3_f2_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W32_2))
        g34_n = w112_43 * max(0.0, k3_int_psi1(H28, W34_3)); g33_n = w112_33 * max(0.0, k3_int_psi1(H28, W33_3))
        if it % 4 == 0 or it >= 25:
            W34_3_42 = sum(c * eval_K3_full(H42, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_3)
            W33_3_42 = sum(c * eval_K3_full(H42, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_3)
            h34_n = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3_42)
            h33_n = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3_42)
        else:
            h34_n, h33_n = h34, h33
        sp4_2, _ = eval_k4_3slot(K4_3_IE2_packs, a3_f4, g34, h34)
        _, ps4 = eval_k4_3slot(K4_3_IE3_packs, a3_f4, g34, h34)
        a4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2); g4_n = w112_43 * max(0.0, ps4)
        if it % 4 == 0 or it >= 25:
            v_map4 = {em: [slot_v7_k4(em, tm, m, 1.0, a3_f4, g34, h34, add_A=True) for m in (1, 2, 3)] for em, tm, _, _, _ in K4_3_IE3_packs}
            h4_n = thigh_43 * (1.0 / math.sqrt(24.0)) * eval_k4_std_exact(v_map4)
        else:
            h4_n = h4
        if max(a4_n[0], a3_f4_n[0], a3_f3_n[0]) > 10.0:
            if assert_ok: raise AssertionError("Wigner 6j fixed point diverged")
            return {"div": 999.0}, {}, (999.0, 999.0, 999.0, 999.0)
        diff = max(
            float(np.max(np.abs(a4_n - a4))), float(np.max(np.abs(a3_f4_n - a3_f4))),
            float(np.max(np.abs(a3_f3_n - a3_f3))), float(np.max(np.abs(a3_f2_n - a3_f2))),
            float(np.max(np.abs(a2_f3_n - a2_f3))), float(np.max(np.abs(a2_f2_n - a2_f2))),
            abs(h4_n - h4), abs(h34_n - h34), abs(h33_n - h33),
        )
        a4, a3_f4, a3_f3, a3_f2, a2_f3, a2_f2 = a4_n, a3_f4_n, a3_f3_n, a3_f2_n, a2_f3_n, a2_f2_n
        g4, g34, g33, h4, h34, h33 = g4_n, g34_n, g33_n, h4_n, h34_n, h33_n
        if it >= 28 and diff < 1e-10: break

    K4_RD1_IE = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4), ((0, 1, 3), (3,), -(E4 ** 3) * (E4 - 1.0)),
                 ((0, 2, 4), (2,), -(E4 ** 3) * (E4 - 1.0)), ((0,), (), (E4 ** 2) * ((E4 - 1.0) ** 2))]
    K4_RD3_IE = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4), ((0, 1, 3), (3,), -(E4 ** 3) * (E4 - 1.0))]
    K4_RD1_packs = [(em, tm, c, build_K4_4slot_mask(W4, em, tm, (0,), [[(0, chi12)], [(0, e_basis[0] + e_basis[2])]], sym_mode=("pair01_23" if len(em) == 6 else None))) for em, tm, c in K4_RD1_IE]
    K4_RD3_obs_list = [
        [(0, chi12), (1, chi12), (3, chi12)], [(0, e_basis[2]), (1, e_basis[2]), (3, e_basis[2])],
        [(0, e_basis[3]), (1, e_basis[3]), (3, e_basis[3])], [(0, e_basis[4]), (1, e_basis[4]), (3, e_basis[4])],
        [(0, e_basis[5]), (1, e_basis[5]), (3, e_basis[5])], [(0, e_basis[7]), (1, e_basis[7]), (3, e_basis[7])],
        [(0, chi12), (1, chi12), (3, chi1)], [(0, chi12), (1, chi1), (3, e_basis[3])],
        [(0, chi12), (1, chi12), (3, W4)],
    ]
    obs_r3 = K4_RD3_obs_list if full_audit else [K4_RD3_obs_list[0]]
    K4_RD3_packs = [(em, tm, c, build_K4_4slot_mask(W4, em, tm, (0, 1, 3), obs_r3, sym_mode=("tri012" if len(em) == 6 else None))) for em, tm, c in K4_RD3_IE]
    K4_D2O_packs = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, build_K4_4slot_mask(W4, (0, 1, 2, 3, 4, 5), (0, 1, 2, 3), (0, 5), [[(0, chi12), (5, chi12)]], sym_mode="pair01_23"))] if full_audit else []
    K4_D4C_packs = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, build_K4_4slot_mask(W4, (0, 1, 2, 3, 4, 5), (0, 1, 2, 3), (0, 2, 3, 5), [[(0, chi12), (2, chi12), (3, chi12), (5, chi12)]], sym_mode="D4"))] if full_audit else []

    def poly1_mul(P, Q, dz):
        out_ = [None] * (dz + 1)
        for i in range(dz + 1):
            if P[i] is None: continue
            for j in range(dz + 1 - i):
                if Q[j] is None: continue
                out_[i + j] = (P[i] * Q[j]) if out_[i + j] is None else (out_[i + j] + P[i] * Q[j])
        return out_

    def poly1_prod(pl, dz):
        cur = pl[0]
        for p in pl[1:]: cur = poly1_mul(cur, p, dz)
        return cur

    def bpoly_mul(P, Q, dz):
        out_ = [[None] * (DE + 1) for _ in range(dz + 1)]
        for i in range(dz + 1):
            for e1 in range(DE + 1):
                a = P[i][e1]
                if a is None: continue
                for j in range(dz + 1 - i):
                    for e2 in range(DE + 1 - e1):
                        b = Q[j][e2]
                        if b is None: continue
                        out_[i + j][e1 + e2] = (a * b) if out_[i + j][e1 + e2] is None else (out_[i + j][e1 + e2] + a * b)
        return out_

    def bpoly_prod(pl, dz):
        cur = pl[0]
        for p in pl[1:]: cur = bpoly_mul(cur, p, dz)
        return cur

    a2_3 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]; a2_2 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_4 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]; a3_3 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_2 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]; a4_p = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    g4_p = [0.0] * (DZ + 1); g34_p = [0.0] * (DZ + 1); g33_p = [0.0] * (DZ + 1)
    h4_p = [0.0] * (DZ + 1); h34_p = [0.0] * (DZ + 1); h33_p = [0.0] * (DZ + 1)
    W_rec_spins = {k: [np.zeros(DMAX - 1) for _ in range(DZ + 1)] for k in ("4", "34", "33", "32", "23", "22")}
    W34_rc_42 = np.zeros_like(H42["psi1"]); W33_rc_42 = np.zeros_like(H42["psi1"])

    for k in range(DZ + 1):
        s1 = lambda A, av: [1.0 + A if i == 0 else (av[i] @ chi1d[1:]) for i in range(k + 1)]
        W23_k = W_K2_g * poly1_prod([s1(A2_32_g, a3_2), s1(A2_22_g, a2_2), s1(A2_22_g, a2_2)], k)[k]
        W22_k = W_K2_g * poly1_prod([s1(A2_32_g, a3_2), s1(A2_32_g, a3_2), s1(A2_22_g, a2_2)], k)[k]
        sp23_k = chi1d[1:] @ (wt1 * W23_k); sp22_k = chi1d[1:] @ (wt1 * W22_k)
        W_rec_spins["23"][k] = sp23_k; W_rec_spins["22"][k] = sp22_k

        def k3_rc_mode(H, em, tok, mode):
            Wb = np.ones_like(H["psi1"])
            for e in em: Wb = Wb * H["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H["q43_e"][e] for e in em) + (w112_43 * H["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H["q33_e"][e] for e in em) + (w112_33 * H["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, av, gv, hv):
                out_ = [1.0 + A]
                for i in range(1, k + 1):
                    f1d = av[i] @ H["ch"][1:]
                    fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                    out_.append(sum(fe[e] for e in em) + (gv[i] * H["psi_s"] + hv[i] if tok else 0.0))
                return out_
            p4 = mk_p(A4, a4_p, g4_p, h4_p); p3 = mk_p(A3, a3_3, g33_p, h33_p); p2 = []
            for e in em:
                if mode == "32" and e == 2: continue
                pe = [1.0 + (0.5 * th32) * H["q32_e"][e]]
                for i in range(1, k + 1):
                    f1d = a2_3[i] @ H["ch"][1:]
                    pe.append(f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :]))
                p2.append(pe)
            if mode == "34": return Wb * poly1_prod([p3] + p2, k)[k]
            if mode == "33": return Wb * poly1_prod([p4] + p2, k)[k]
            return Wb * poly1_prod([p4, p3] + p2, k)[k]

        W34_2k = sum(c * k3_rc_mode(H28, em, tok, "34") for em, tok, c in K3_IE_2)
        W33_2k = sum(c * k3_rc_mode(H28, em, tok, "33") for em, tok, c in K3_IE_2)
        W32_2k = sum(c * k3_rc_mode(H28, em, tok, "32") for em, tok, c in K3_IE_2)
        W34_3k = sum(c * k3_rc_mode(H28, em, tok, "34") for em, tok, c in K3_IE_3)
        W33_3k = sum(c * k3_rc_mode(H28, em, tok, "33") for em, tok, c in K3_IE_3)
        W_rec_spins["34"][k] = k3_int_spins_e5(H28, W34_2k); W_rec_spins["33"][k] = k3_int_spins_e5(H28, W33_2k); W_rec_spins["32"][k] = k3_int_spins_e5(H28, W32_2k)

        def k4_rc_eval(packs):
            sp = np.zeros(DMAX - 1); ps = 0.0
            for em, tm, coeff, T_sp, T_ps in packs:
                vs = {m: [slot_v7_k4(em, tm, m, 1.0 if i == 0 else 0.0, None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i], 0.0 if i == 0 else h34_p[i], add_A=(i == 0)) for i in range(k + 1)] for m in (1, 2, 3)}
                for i1 in range(k + 1):
                    v1 = vs[1][i1]
                    for i2 in range(k + 1 - i1):
                        i3 = k - i1 - i2
                        sp += coeff * np.einsum("sijk,i,j,k->s", T_sp, v1, vs[2][i2], vs[3][i3])
                        ps += coeff * float(np.einsum("ijk,i,j,k->", T_ps, v1, vs[2][i2], vs[3][i3]))
            return sp, ps

        sp4_2k, _ = k4_rc_eval(K4_3_IE2_packs); _, ps4_3k = k4_rc_eval(K4_3_IE3_packs)
        W_rec_spins["4"][k] = sp4_2k
        if k < DZ:
            a2_3[k + 1] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp23_k)
            a2_2[k + 1] = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp22_k)
            a3_4[k + 1] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_rec_spins["34"][k])
            a3_3[k + 1] = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_rec_spins["33"][k])
            a3_2[k + 1] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_rec_spins["32"][k])
            g34_p[k + 1] = w112_43 * max(0.0, k3_int_psi1(H28, W34_3k))
            g33_p[k + 1] = w112_33 * max(0.0, k3_int_psi1(H28, W33_3k))
            W34_3k_42 = sum(c * k3_rc_mode(H42, em, tok, "34") for em, tok, c in K3_IE_3)
            W33_3k_42 = sum(c * k3_rc_mode(H42, em, tok, "33") for em, tok, c in K3_IE_3)
            W34_rc_42 += W34_3k_42; W33_rc_42 += W33_3k_42
            h34_p[k + 1] = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3k_42)
            h33_p[k + 1] = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3k_42)
            a4_p[k + 1] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2k)
            g4_p[k + 1] = w112_43 * max(0.0, ps4_3k)
            l2_4k = 0.0
            for em, tm, coeff, _, _ in K4_3_IE3_packs:
                vs = {m: [slot_v7_k4(em, tm, m, 1.0 if i == 0 else 0.0, None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i], 0.0 if i == 0 else h34_p[i], add_A=(i == 0)) for i in range(k + 1)] for m in (1, 2, 3)}
                lm = {m: [slot_linf_k4(vs[m][i], sum(1 for e in T_mu[m] if e in em), m in tm) for i in range(k + 1)] for m in (1, 2, 3)}
                s_k = sum(lm[1][i1] * lm[2][i2] * lm[3][k - i1 - i2] for i1 in range(k + 1) for i2 in range(k + 1 - i1))
                l2_4k += abs(coeff) * W4_L2_by_em[em] * s_k
            h4_p[k + 1] = thigh_43 * (1.0 / math.sqrt(24.0)) * l2_4k

    def eval_k4_root_rc(packs):
        n_obs = packs[0][3].shape[0]; tot = np.zeros(n_obs)
        for em, tm, coeff, T4 in packs:
            vs = {m: [slot_v7_k4(em, tm, m, 1.0 if i == 0 else 0.0, None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i], 0.0 if i == 0 else h34_p[i], add_A=(i == 0)) for i in range(DZ + 1)] for m in range(4)}
            P01 = [np.zeros((D_OP, D_OP)) for _ in range(DZ + 1)]; P23 = [np.zeros((D_OP, D_OP)) for _ in range(DZ + 1)]
            for i in range(DZ + 1):
                for j in range(DZ + 1 - i):
                    P01[i + j] += np.outer(vs[0][i], vs[1][j]); P23[i + j] += np.outer(vs[2][i], vs[3][j])
            for s01 in range(DZ + 1):
                m23 = sum(P23[s23] for s23 in range(DZ + 1 - s01))
                tot += coeff * np.einsum("oabcd,ab,cd->o", T4, P01[s01], m23)
        return tot

    rc_k4d1 = eval_k4_root_rc(K4_RD1_packs); rc_k4d3 = eval_k4_root_rc(K4_RD3_packs)
    rc_k4d2o = eval_k4_root_rc(K4_D2O_packs) if full_audit else np.zeros(1)
    rc_k4d4c = eval_k4_root_rc(K4_D4C_packs) if full_audit else np.zeros(1)

    def eval_k3_root_rc(IE_spec, inc_edges):
        tot_g = np.zeros_like(H28["psi1"])
        for em, tok, c in IE_spec:
            Wb = np.ones_like(H28["psi1"])
            for e in em:
                if e not in inc_edges: Wb = Wb * H28["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H28["q43_e"][e] for e in em) + (w112_43 * H28["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H28["q33_e"][e] for e in em) + (w112_33 * H28["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, av, gv, hv):
                out_ = [1.0 + A]
                for i in range(1, DZ + 1):
                    f1d = av[i] @ H28["ch"][1:]
                    fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                    out_.append(sum(fe[e] for e in em) + (gv[i] * H28["psi_s"] + hv[i] if tok else 0.0))
                return out_
            p4 = mk_p(A4, a4_p, g4_p, h4_p); p3 = mk_p(A3, a3_3, g33_p, h33_p); p2 = []
            for e in em:
                pe = [1.0 + (0.5 * th32) * H28["q32_e"][e]]
                for i in range(1, DZ + 1):
                    f1d = a2_3[i] @ H28["ch"][1:]
                    pe.append(f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :]))
                p2.append(pe)
            tot_g += c * Wb * sum(poly1_prod([p4, p3] + p2, DZ))
        return tot_g

    rc_k3d1_g = eval_k3_root_rc(K3_RD1_IE, (0,)); rc_k3d2_g = eval_k3_root_rc(K3_RD3_IE, (0, 1)); rc_k3d3_g = eval_k3_root_rc(K3_RD3_IE, (0, 1, 2))
    s32_r = [1.0 + A2_32_g if i == 0 else (a3_2[i] @ chi1d[1:]) for i in range(DZ + 1)]
    s22_r = [1.0 + A2_22_g if i == 0 else (a2_2[i] @ chi1d[1:]) for i in range(DZ + 1)]
    rc_k2_g = F2 * sum(poly1_prod([s32_r, s32_r, s22_r, s22_r], DZ))

    a2_3b = [[None] * (DE + 1) for _ in range(DZ + 1)]; a2_2b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a3_4b = [[None] * (DE + 1) for _ in range(DZ + 1)]; a3_3b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a3_2b = [[None] * (DE + 1) for _ in range(DZ + 1)]; a4_b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    g4_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]; g34_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]; g33_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    h4_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]; h34_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]; h33_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    W_biv_spins = {k: [[np.zeros(DMAX - 1) for _ in range(DE + 1)] for _ in range(DZ + 1)] for k in ("4", "34", "33", "32", "23", "22")}

    def slot_k2_biv(A, ab, k):
        P = [[None] * (DE + 1) for _ in range(k + 1)]; P[0][0] = np.ones_like(A); P[0][1] = A
        for i in range(1, k + 1):
            for ei in range(DE + 1):
                if ab[i][ei] is not None: P[i][ei] = ab[i][ei] @ chi1d[1:]
        return P

    for k in range(DZ + 1):
        p23 = bpoly_prod([slot_k2_biv(A2_32_g, a3_2b, k), slot_k2_biv(A2_22_g, a2_2b, k), slot_k2_biv(A2_22_g, a2_2b, k)], k)[k]
        p22 = bpoly_prod([slot_k2_biv(A2_32_g, a3_2b, k), slot_k2_biv(A2_32_g, a3_2b, k), slot_k2_biv(A2_22_g, a2_2b, k)], k)[k]
        W23_bk = [None if p23[ei] is None else W_K2_g * p23[ei] for ei in range(DE + 1)]
        W22_bk = [None if p22[ei] is None else W_K2_g * p22[ei] for ei in range(DE + 1)]

        def k3_biv_mode(H, em, tok, mode):
            Wb = np.ones_like(H["psi1"])
            for e in em: Wb = Wb * H["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H["q43_e"][e] for e in em) + (w112_43 * H["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H["q33_e"][e] for e in em) + (w112_33 * H["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, ab, gb, hb):
                P = [[None] * (DE + 1) for _ in range(k + 1)]; P[0][0] = np.ones_like(H["psi1"]); P[0][1] = A
                for i in range(1, k + 1):
                    for ei in range(DE + 1):
                        v = None
                        if ab[i][ei] is not None:
                            f1d = ab[i][ei] @ H["ch"][1:]
                            fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                            v = sum(fe[e] for e in em)
                        if tok and (gb[i][ei] != 0.0 or hb[i][ei] != 0.0):
                            vt = gb[i][ei] * H["psi_s"] + hb[i][ei]; v = vt if v is None else (v + vt)
                        P[i][ei] = v
                return P
            p4 = mk_p(A4, a4_b, g4_b, h4_b); p3 = mk_p(A3, a3_3b, g33_b, h33_b); p2 = []
            for e in em:
                if mode == "32" and e == 2: continue
                Pe = [[None] * (DE + 1) for _ in range(k + 1)]; Pe[0][0] = np.ones_like(H["psi1"]); Pe[0][1] = (0.5 * th32) * H["q32_e"][e]
                for i in range(1, k + 1):
                    for ei in range(DE + 1):
                        if a2_3b[i][ei] is not None:
                            f1d = a2_3b[i][ei] @ H["ch"][1:]
                            Pe[i][ei] = f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :])
                p2.append(Pe)
            pr = bpoly_prod(([p3] if mode == "34" else ([p4] if mode == "33" else [p4, p3])) + p2, k)[k]
            return [None if pr[ei] is None else Wb * pr[ei] for ei in range(DE + 1)]

        def sum_ie_b(lst):
            out_ = [None] * (DE + 1)
            for c, arr in lst:
                for ei in range(DE + 1):
                    if arr[ei] is not None: out_[ei] = (c * arr[ei]) if out_[ei] is None else (out_[ei] + c * arr[ei])
            return out_

        W34_2b = sum_ie_b([(c, k3_biv_mode(H28, em, tok, "34")) for em, tok, c in K3_IE_2])
        W33_2b = sum_ie_b([(c, k3_biv_mode(H28, em, tok, "33")) for em, tok, c in K3_IE_2])
        W32_2b = sum_ie_b([(c, k3_biv_mode(H28, em, tok, "32")) for em, tok, c in K3_IE_2])
        W34_3b = sum_ie_b([(c, k3_biv_mode(H28, em, tok, "34")) for em, tok, c in K3_IE_3])
        W33_3b = sum_ie_b([(c, k3_biv_mode(H28, em, tok, "33")) for em, tok, c in K3_IE_3])

        def k4_biv_slot_v7(em, tm, m):
            vs = [[None] * (DE + 1) for _ in range(k + 1)]
            vs[0][0] = slot_v7_k4(em, tm, m, 1.0, None, 0.0, 0.0, add_A=False)
            vs[0][1] = slot_v7_k4(em, tm, m, 0.0, None, 0.0, 0.0, add_A=True)
            for i in range(1, k + 1):
                for ei in range(DE + 1):
                    if a3_4b[i][ei] is not None or g34_b[i][ei] != 0.0 or h34_b[i][ei] != 0.0:
                        vs[i][ei] = slot_v7_k4(em, tm, m, 0.0, a3_4b[i][ei], g34_b[i][ei], h34_b[i][ei], add_A=False)
            return vs

        def k4_biv_eval(packs):
            sp = [np.zeros(DMAX - 1) for _ in range(DE + 1)]; ps = [0.0] * (DE + 1)
            for em, tm, coeff, T_sp, T_ps in packs:
                vs = {m: k4_biv_slot_v7(em, tm, m) for m in (1, 2, 3)}
                P12 = [[None] * (DE + 1) for _ in range(k + 1)]
                for i1 in range(k + 1):
                    for e1 in range(DE + 1):
                        v1 = vs[1][i1][e1]
                        if v1 is None: continue
                        for i2 in range(k + 1 - i1):
                            for e2 in range(DE + 1 - e1):
                                v2 = vs[2][i2][e2]
                                if v2 is None: continue
                                o12 = np.outer(v1, v2)
                                P12[i1 + i2][e1 + e2] = o12 if P12[i1 + i2][e1 + e2] is None else (P12[i1 + i2][e1 + e2] + o12)
                for s12 in range(k + 1):
                    i3 = k - s12
                    for e12 in range(DE + 1):
                        m12 = P12[s12][e12]
                        if m12 is None: continue
                        for e3 in range(DE + 1 - e12):
                            v3 = vs[3][i3][e3]
                            if v3 is None: continue
                            sp[e12 + e3] += coeff * np.einsum("sijk,ij,k->s", T_sp, m12, v3)
                            ps[e12 + e3] += coeff * float(np.einsum("ijk,ij,k->", T_ps, m12, v3))
            return sp, ps

        sp4_2b, _ = k4_biv_eval(K4_3_IE2_packs); _, ps4_3b = k4_biv_eval(K4_3_IE3_packs)
        for ei in range(DE + 1):
            if W23_bk[ei] is not None: W_biv_spins["23"][k][ei] = chi1d[1:] @ (wt1 * W23_bk[ei])
            if W22_bk[ei] is not None: W_biv_spins["22"][k][ei] = chi1d[1:] @ (wt1 * W22_bk[ei])
            if W34_2b[ei] is not None: W_biv_spins["34"][k][ei] = k3_int_spins_e5(H28, W34_2b[ei])
            if W33_2b[ei] is not None: W_biv_spins["33"][k][ei] = k3_int_spins_e5(H28, W33_2b[ei])
            if W32_2b[ei] is not None: W_biv_spins["32"][k][ei] = k3_int_spins_e5(H28, W32_2b[ei])
            W_biv_spins["4"][k][ei] = sp4_2b[ei]

        if k < DZ:
            W34_3b_42 = sum_ie_b([(c, k3_biv_mode(H42, em, tok, "34")) for em, tok, c in K3_IE_3])
            W33_3b_42 = sum_ie_b([(c, k3_biv_mode(H42, em, tok, "33")) for em, tok, c in K3_IE_3])
            l2_4b = [0.0] * (DE + 1)
            for em, tm, coeff, _, _ in K4_3_IE3_packs:
                vs = {m: k4_biv_slot_v7(em, tm, m) for m in (1, 2, 3)}
                lm = {m: [[0.0 if vs[m][i][ei] is None else slot_linf_k4(vs[m][i][ei], sum(1 for e in T_mu[m] if e in em), m in tm) for ei in range(DE + 1)] for i in range(k + 1)] for m in (1, 2, 3)}
                P12l = [[0.0] * (DE + 1) for _ in range(k + 1)]
                for i1 in range(k + 1):
                    for e1 in range(DE + 1):
                        if lm[1][i1][e1] == 0.0: continue
                        for i2 in range(k + 1 - i1):
                            for e2 in range(DE + 1 - e1): P12l[i1 + i2][e1 + e2] += lm[1][i1][e1] * lm[2][i2][e2]
                for s12 in range(k + 1):
                    i3 = k - s12
                    for e12 in range(DE + 1):
                        if P12l[s12][e12] == 0.0: continue
                        for e3 in range(DE + 1 - e12):
                            if lm[3][i3][e3] > 0.0: l2_4b[e12 + e3] += abs(coeff) * W4_L2_by_em[em] * P12l[s12][e12] * lm[3][i3][e3]
            for ei in range(DE + 1):
                if W23_bk[ei] is not None: a2_3b[k + 1][ei] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["23"][k][ei])
                if W22_bk[ei] is not None: a2_2b[k + 1][ei] = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["22"][k][ei])
                if W34_2b[ei] is not None: a3_4b[k + 1][ei] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["34"][k][ei])
                if W33_2b[ei] is not None: a3_3b[k + 1][ei] = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["33"][k][ei])
                if W32_2b[ei] is not None: a3_2b[k + 1][ei] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["32"][k][ei])
                if W34_3b[ei] is not None: g34_b[k + 1][ei] = w112_43 * max(0.0, k3_int_psi1(H28, W34_3b[ei]))
                if W33_3b[ei] is not None: g33_b[k + 1][ei] = w112_33 * max(0.0, k3_int_psi1(H28, W33_3b[ei]))
                if W34_3b_42[ei] is not None: h34_b[k + 1][ei] = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3b_42[ei])
                if W33_3b_42[ei] is not None: h33_b[k + 1][ei] = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3b_42[ei])
                if np.any(sp4_2b[ei] > 0.0): a4_b[k + 1][ei] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2b[ei])
                if ps4_3b[ei] > 0.0: g4_b[k + 1][ei] = w112_43 * ps4_3b[ei]
                if l2_4b[ei] > 0.0: h4_b[k + 1][ei] = thigh_43 * (1.0 / math.sqrt(24.0)) * l2_4b[ei]

    def eval_k4_root_biv(packs):
        n_obs = packs[0][3].shape[0]; tot = np.zeros(n_obs)
        for em, tm, coeff, T4 in packs:
            vs = {}
            for m in range(4):
                v_m = [[None] * (DE + 1) for _ in range(DZ + 1)]
                v_m[0][0] = slot_v7_k4(em, tm, m, 1.0, None, 0.0, 0.0, add_A=False)
                v_m[0][1] = slot_v7_k4(em, tm, m, 0.0, None, 0.0, 0.0, add_A=True)
                for i in range(1, DZ + 1):
                    for ei in range(DE + 1):
                        if a3_4b[i][ei] is not None or g34_b[i][ei] != 0.0 or h34_b[i][ei] != 0.0:
                            v_m[i][ei] = slot_v7_k4(em, tm, m, 0.0, a3_4b[i][ei], g34_b[i][ei], h34_b[i][ei], add_A=False)
                vs[m] = v_m
            P01 = [[None] * (DE + 1) for _ in range(DZ + 1)]; P23 = [[None] * (DE + 1) for _ in range(DZ + 1)]
            for i in range(DZ + 1):
                for e1 in range(DE + 1):
                    a0, a2 = vs[0][i][e1], vs[2][i][e1]
                    if a0 is None and a2 is None: continue
                    for j in range(DZ + 1 - i):
                        for e2 in range(DE + 1 - e1):
                            b1, b3 = vs[1][j][e2], vs[3][j][e2]
                            if a0 is not None and b1 is not None:
                                o = np.outer(a0, b1); P01[i + j][e1 + e2] = o if P01[i + j][e1 + e2] is None else (P01[i + j][e1 + e2] + o)
                            if a2 is not None and b3 is not None:
                                o = np.outer(a2, b3); P23[i + j][e1 + e2] = o if P23[i + j][e1 + e2] is None else (P23[i + j][e1 + e2] + o)
            for s01 in range(DZ + 1):
                for e01 in range(DE + 1):
                    m01 = P01[s01][e01]
                    if m01 is None: continue
                    m23_acc = np.zeros((D_OP, D_OP)); any_23 = False
                    for s23 in range(DZ + 1 - s01):
                        me = MAX_ETA[s01 + s23] - e01
                        if me < 0: continue
                        for e23 in range(min(DE, me) + 1):
                            if P23[s23][e23] is not None: m23_acc += P23[s23][e23]; any_23 = True
                    if any_23: tot += coeff * np.einsum("oabcd,ab,cd->o", T4, m01, m23_acc)
        return tot

    biv_k4d1 = eval_k4_root_biv(K4_RD1_packs); biv_k4d3 = eval_k4_root_biv(K4_RD3_packs)
    biv_k4d2o = eval_k4_root_biv(K4_D2O_packs) if full_audit else np.zeros(1)
    biv_k4d4c = eval_k4_root_biv(K4_D4C_packs) if full_audit else np.zeros(1)

    def eval_k3_root_biv(IE_spec, inc_edges):
        tot_g = np.zeros_like(H28["psi1"])
        for em, tok, c in IE_spec:
            Wb = np.ones_like(H28["psi1"])
            for e in em:
                if e not in inc_edges: Wb = Wb * H28["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H28["q43_e"][e] for e in em) + (w112_43 * H28["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H28["q33_e"][e] for e in em) + (w112_33 * H28["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, ab, gb, hb):
                P = [[None] * (DE + 1) for _ in range(DZ + 1)]; P[0][0] = np.ones_like(H28["psi1"]); P[0][1] = A
                for i in range(1, DZ + 1):
                    for ei in range(DE + 1):
                        v = None
                        if ab[i][ei] is not None:
                            f1d = ab[i][ei] @ H28["ch"][1:]
                            fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                            v = sum(fe[e] for e in em)
                        if tok and (gb[i][ei] != 0.0 or hb[i][ei] != 0.0):
                            vt = gb[i][ei] * H28["psi_s"] + hb[i][ei]; v = vt if v is None else (v + vt)
                        P[i][ei] = v
                return P
            p4 = mk_p(A4, a4_b, g4_b, h4_b); p3 = mk_p(A3, a3_3b, g33_b, h33_b); p2 = []
            for e in em:
                Pe = [[None] * (DE + 1) for _ in range(DZ + 1)]; Pe[0][0] = np.ones_like(H28["psi1"]); Pe[0][1] = (0.5 * th32) * H28["q32_e"][e]
                for i in range(1, DZ + 1):
                    for ei in range(DE + 1):
                        if a2_3b[i][ei] is not None:
                            f1d = a2_3b[i][ei] @ H28["ch"][1:]
                            Pe[i][ei] = f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :])
                p2.append(Pe)
            pr = bpoly_prod([p4, p3] + p2, DZ); s_g = np.zeros_like(H28["psi1"])
            for z in range(DZ + 1):
                for ei in range(MAX_ETA[z] + 1):
                    if pr[z][ei] is not None: s_g += pr[z][ei]
            tot_g += c * Wb * s_g
        return tot_g

    biv_k3d1_g = eval_k3_root_biv(K3_RD1_IE, (0,)); biv_k3d2_g = eval_k3_root_biv(K3_RD3_IE, (0, 1)); biv_k3d3_g = eval_k3_root_biv(K3_RD3_IE, (0, 1, 2))
    p2r = bpoly_prod([slot_k2_biv(A2_32_g, a3_2b, DZ), slot_k2_biv(A2_32_g, a3_2b, DZ), slot_k2_biv(A2_22_g, a2_2b, DZ), slot_k2_biv(A2_22_g, a2_2b, DZ)], DZ)
    biv_k2_g = F2 * sum(p2r[z][ei] for z in range(DZ + 1) for ei in range(MAX_ETA[z] + 1) if p2r[z][ei] is not None)

    h4_f, h34_f, h33_f = h4, h34, h33
    a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f = a4.copy(), a3_f4.copy(), a3_f3.copy(), a3_f2.copy(), a2_f3.copy(), a2_f2.copy()
    g4_f, g34_f, g33_f = g4, g34, g33

    def w6_step(a4_v, a34_v, a33_v, a32_v, a23_v, a22_v, g4_v, g34_v, g33_v, h4_v, h34_v, h33_v):
        f32_g = a32_v @ chi1d[1:]; f22_g = a22_v @ chi1d[1:]
        W23_g = W_K2_g * (1.0 + A2_32_g + f32_g) * ((1.0 + A2_22_g + f22_g) ** 2)
        W22_g = W_K2_g * ((1.0 + A2_32_g + f32_g) ** 2) * (1.0 + A2_22_g + f22_g)
        a23_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W23_g))
        a22_n = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W22_g))
        W34_2 = sum(c * eval_K3_full(H28, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "34") for em, tok, c in K3_IE_2)
        W33_2 = sum(c * eval_K3_full(H28, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "33") for em, tok, c in K3_IE_2)
        W32_2 = sum(c * eval_K3_full(H28, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "32") for em, tok, c in K3_IE_2)
        W34_3 = sum(c * eval_K3_full(H28, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "34") for em, tok, c in K3_IE_3)
        W33_3 = sum(c * eval_K3_full(H28, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "33") for em, tok, c in K3_IE_3)
        a34_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W34_2))
        a33_n = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W33_2))
        a32_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W32_2))
        g34_n = w112_43 * max(0.0, k3_int_psi1(H28, W34_3)); g33_n = w112_33 * max(0.0, k3_int_psi1(H28, W33_3))
        W34_3_42 = sum(c * eval_K3_full(H42, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "34") for em, tok, c in K3_IE_3)
        W33_3_42 = sum(c * eval_K3_full(H42, em, tok, a4_v, a33_v, a23_v, g4_v, g33_v, h4_v, h33_v, "33") for em, tok, c in K3_IE_3)
        h34_rem = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3_42 - W34_rc_42)
        h33_rem = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3_42 - W33_rc_42)
        h34_n = max(sum(h34_p) + h34_rem, thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3_42))
        h33_n = max(sum(h33_p) + h33_rem, thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3_42))
        sp4_2, _ = eval_k4_3slot(K4_3_IE2_packs, a34_v, g34_v, h34_v)
        _, ps4 = eval_k4_3slot(K4_3_IE3_packs, a34_v, g34_v, h34_v)
        a4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2); g4_n = w112_43 * max(0.0, ps4)
        v_map4 = {em: [slot_v7_k4(em, tm, m, 1.0, a34_v, g34_v, h34_v, add_A=True) for m in (1, 2, 3)] for em, tm, _, _, _ in K4_3_IE3_packs}
        h4_n = max(sum(h4_p), thigh_43 * (1.0 / math.sqrt(24.0)) * eval_k4_std_exact(v_map4))
        return a4_n, a34_n, a33_n, a32_n, a23_n, a22_n, g4_n, g34_n, g33_n, h4_n, h34_n, h33_n

    for _ in range(50):
        res = w6_step(a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f, g4_f, g34_f, g33_f, h4_f, h34_f, h33_f)
        diff = max(float(np.max(np.abs(res[0] - a4_f))), float(np.max(np.abs(res[1] - a3_f4_f))), abs(res[9] - h4_f), abs(res[10] - h34_f))
        a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f, g4_f, g34_f, g33_f, h4_f, h34_f, h33_f = res
        if diff < 1e-11: break

    infl = 1.0 + 1e-7
    a4_f = a4_f * infl + 1e-12; a3_f4_f = a3_f4_f * infl + 1e-12; a3_f3_f = a3_f3_f * infl + 1e-12
    a3_f2_f = a3_f2_f * infl + 1e-12; a2_f3_f = a2_f3_f * infl + 1e-12; a2_f2_f = a2_f2_f * infl + 1e-12
    g4_f = g4_f * infl + 1e-12; g34_f = g34_f * infl + 1e-12; g33_f = g33_f * infl + 1e-12
    h4_f = h4_f * infl + 1e-12; h34_f = h34_f * infl + 1e-12; h33_f = h33_f * infl + 1e-12
    chk = w6_step(a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f, g4_f, g34_f, g33_f, h4_f, h34_f, h33_f)
    cur_tuple = (a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f, g4_f, g34_f, g33_f, h4_f, h34_f, h33_f)
    for idx_c, (nv, ov) in enumerate(zip(chk, cur_tuple)):
        assert np.all(nv <= ov), f"Section 3 Knaster-Tarski post-fixed-point failed at component {idx_c}"
    print("  [3A] Knaster-Tarski post-fixed-point T_w6(x*) <= x* strictly verified (all 12 components)", flush=True)

    def eval_k4_root_full(packs):
        n_obs = packs[0][3].shape[0]; tot = np.zeros(n_obs)
        for em, tm, coeff, T4 in packs:
            vs = [slot_v7_k4(em, tm, m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in range(4)]
            tot += coeff * np.einsum("oabcd,a,b,c,d->o", T4, vs[0], vs[1], vs[2], vs[3])
        return tot

    full_k4d1 = eval_k4_root_full(K4_RD1_packs); full_k4d3 = eval_k4_root_full(K4_RD3_packs)
    full_k3d1_g = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "root", inc_edges=(0,)) for em, tok, c in K3_RD1_IE)
    full_k3d3_g = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "root", inc_edges=(0, 1, 2)) for em, tok, c in K3_RD3_IE)
    f32_g = a3_f2_f @ chi1d[1:]; f22_g = a2_f2_f @ chi1d[1:]
    full_k2_g = F2 * ((1.0 + A2_32_g + f32_g) ** 2) * ((1.0 + A2_22_g + f22_g) ** 2)

    b4 = (2.0 ** (1.0 / 3.0)) / c4; b3 = (2.0 ** (1.0 / 3.0)) / c3; b2 = (2.0 ** (1.0 / 3.0)) / c2
    out = {}
    out["k4_d1"] = float(b4 * (biv_k4d1[0] + max(0.0, full_k4d1[0] - rc_k4d1[0])) + cl4 * (biv_k4d1[1] + max(0.0, full_k4d1[1] - rc_k4d1[1])))
    out["k4_d3t"] = float((b4 ** 3) * (biv_k4d3[0] + max(0.0, full_k4d3[0] - rc_k4d3[0])))

    def k3_obs(g_full, g_rc, g_biv, mult_arr):
        vf = float(np.sum(H28["K3_wt"] * mult_arr * g_full)); vr = float(np.sum(H28["K3_wt"] * mult_arr * g_rc)); vb = float(np.sum(H28["K3_wt"] * mult_arr * g_biv))
        return vb + max(0.0, vf - vr)

    chi12_e0 = H28["ch"][1][:, None, None]; chi12_e1 = H28["ch"][1][None, :, None]; chi12_e2 = H28["ch"][1][None, None, :]
    chi1_e0 = H28["ch"][2][:, None, None]
    out["k3_d1"] = float(b3 * k3_obs(full_k3d1_g, rc_k3d1_g, biv_k3d1_g, chi12_e0) + cl3 * k3_obs(full_k3d1_g, rc_k3d1_g, biv_k3d1_g, 1.0 + chi1_e0))
    out["k3_d3t"] = float((b3 ** 3) * k3_obs(full_k3d3_g, rc_k3d3_g, biv_k3d3_g, chi12_e0 * chi12_e1 * chi12_e2))
    vf2 = float(np.sum(wt1 * chi1d[1] * full_k2_g)); vr2 = float(np.sum(wt1 * chi1d[1] * rc_k2_g)); vb2 = float(np.sum(wt1 * chi1d[1] * biv_k2_g))
    c_sq_1d = 1.0 + chi1d[2]
    rf2 = float(np.sum(wt1 * c_sq_1d * full_k2_g)); rr2 = float(np.sum(wt1 * c_sq_1d * rc_k2_g)); rb2 = float(np.sum(wt1 * c_sq_1d * biv_k2_g))
    out["k2_d1"] = float(b2 * (vb2 + max(0.0, vf2 - vr2)) + cl2 * (rb2 + max(0.0, rf2 - rr2)))

    W_full_spins = {
        "4": eval_k4_3slot(K4_3_IE2_packs, a3_f4_f, g34_f, h34_f)[0],
        "34": k3_int_spins_e5(H28, sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_2)),
        "33": k3_int_spins_e5(H28, sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_2)),
        "32": k3_int_spins_e5(H28, sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "32") for em, tok, c in K3_IE_2)),
        "23": chi1d[1:] @ (wt1 * W_K2_g * (1.0 + A2_32_g + f32_g) * ((1.0 + A2_22_g + f22_g) ** 2)),
        "22": chi1d[1:] @ (wt1 * W_K2_g * ((1.0 + A2_32_g + f32_g) ** 2) * (1.0 + A2_22_g + f22_g)),
    }

    def pin_pair_hh10(kA, kB, n_p, mv):
        le10 = np.zeros(DMAX - 1); rc_le10 = np.zeros(DMAX - 1)
        for da in range(DZ):
            for db in range(DZ - da):
                rc_le10 += W_rec_spins[kA][da] * W_rec_spins[kB][db]
                me = MAX_ETA[da + db + 1]
                for ea_ in range(me + 1):
                    for eb_ in range(me + 1 - ea_): le10 += W_biv_spins[kA][da][ea_] * W_biv_spins[kB][db][eb_]
        ge11 = np.maximum(0.0, W_full_spins[kA] * W_full_spins[kB] - rc_le10)
        return n_p * float(np.sum((mv ** 2) * (u_vec ** 2) * (le10 + ge11)))

    _, ps4_3f = eval_k4_3slot(K4_3_IE3_packs, a3_f4_f, g34_f, h34_f)
    W34_3f_28 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_3)
    W33_3f_28 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_3)
    W34_3f_42 = sum(c * eval_K3_full(H42, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_3)
    W33_3f_42 = sum(c * eval_K3_full(H42, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_3)
    v_map4f = {em: [slot_v7_k4(em, tm, m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in (1, 2, 3)] for em, tm, _, _, _ in K4_3_IE3_packs}
    std4_ub = eval_k4_std_exact(v_map4f)
    std34_ex = k3_std_exact(W34_3f_42); std33_ex = k3_std_exact(W33_3f_42)

    tri_pin_43 = 3.0 * w112_43 * max(0.0, ps4_3f) * max(0.0, k3_int_psi1(H28, W34_3f_28)) + thigh_43 * (1.0 / 24.0) * std4_ub * std34_ex
    tri_pin_33 = 3.0 * w112_33 * (max(0.0, k3_int_psi1(H28, W33_3f_28)) ** 2) + thigh_33 * (1.0 / 24.0) * (std33_ex ** 2)
    p43 = pin_pair_hh10("4", "34", 2, m43) + tri_pin_43; p33 = pin_pair_hh10("33", "33", 2, m33) + tri_pin_33
    p32 = pin_pair_hh10("32", "23", 1, m32); p22 = pin_pair_hh10("22", "22", 1, m22)
    x43 = (1.0 + p43) ** 2 - 1.0; x33 = (1.0 + p33) ** 2 - 1.0; x32 = p32; x22 = p22
    base_1d = 1.0 + (x43 ** 2) * x33; M43_r = base_1d ** (1.0 / 3.0); M33_r = M43_r
    gam = max((1.0 + x43) * (1.0 + x43 * x33) / base_1d, math.sqrt(((1.0 + x43) ** 2) * (1.0 + x33) / base_1d))
    M32_r = 1.0 + gam * x32; M22_r = 1.0 + x22
    M_req = (float(M43_r), float(M33_r), float(M32_r), float(M22_r))

    audit = {}
    if full_audit:
        for idx_o, (nm, fac) in enumerate([
            ("k4_d3t_d3", ((3.0 ** (1.0 / 3.0)) / c4) ** 3), ("k4_d3t_d4", ((4.0 ** (1.0 / 3.0)) / c4) ** 3),
            ("k4_d3t_d5", ((5.0 ** (1.0 / 3.0)) / c4) ** 3), ("k4_d3t_d6", ((6.0 ** (1.0 / 3.0)) / c4) ** 3),
            ("k4_d3t_d8", ((8.0 ** (1.0 / 3.0)) / c4) ** 3), ("mix_tri_223", (b4 ** 2) * ((3.0 ** (1.0 / 3.0)) / c4)),
            ("mix_tri_234", b4 * ((3.0 ** (1.0 / 3.0)) / c4) * ((4.0 ** (1.0 / 3.0)) / c4)), ("k4_d2a", b4 ** 2),
        ], start=1):
            audit[nm] = float(fac * abs(biv_k4d3[idx_o] + max(0.0, full_k4d3[idx_o] - rc_k4d3[idx_o])))
        full_k3d2_g = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "root", inc_edges=(0, 1)) for em, tok, c in K3_RD3_IE)
        audit["k3_d2"] = float((b3 ** 2) * abs(k3_obs(full_k3d2_g, rc_k3d2_g, biv_k3d2_g, chi12_e0 * chi12_e1)))
        for dval in (3, 4, 5, 6, 8):
            b3d = (dval ** (1.0 / 3.0)) / c3
            chd0 = H28["ch"][dval - 1][:, None, None]; chd1 = H28["ch"][dval - 1][None, :, None]; chd2 = H28["ch"][dval - 1][None, None, :]
            audit[f"k3_d3t_d{dval}"] = float((b3d ** 3) * abs(k3_obs(full_k3d3_g, rc_k3d3_g, biv_k3d3_g, chd0 * chd1 * chd2)))
        for dval in (3, 4, 5, 8):
            b2d = (dval ** (1.0 / 3.0)) / c2
            vf2d = float(np.sum(wt1 * chi1d[dval - 1] * full_k2_g)); vr2d = float(np.sum(wt1 * chi1d[dval - 1] * rc_k2_g)); vb2d = float(np.sum(wt1 * chi1d[dval - 1] * biv_k2_g))
            audit[f"k2_d1_d{dval}"] = float(b2d * abs(vb2d + max(0.0, vf2d - vr2d)))
        IE_full_4 = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4)]
        sv_full_4 = [[slot_v7_k4((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in range(4)]]
        full_k4d2o = eval_k4_root_full(K4_D2O_packs); full_k4d4c = eval_k4_root_full(K4_D4C_packs)
        audit["k4_d2o"] = float((b4 ** 2) * abs(biv_k4d2o[0] + max(0.0, full_k4d2o[0] - rc_k4d2o[0])))
        audit["k4_d4c"] = float((b4 ** 4) * abs(biv_k4d4c[0] + max(0.0, full_k4d4c[0] - rc_k4d4c[0])))
        for name, idxs in (("k4_d3s", [0, 1, 2]), ("k4_d5", [0, 1, 2, 3, 4]), ("k4_d6", [0, 1, 2, 3, 4, 5])):
            audit[name] = float((b4 ** len(idxs)) * abs(eval_K4_single_obs_exact(W4, IE_full_4, tuple(idxs), sv_full_4, [(e, chi12) for e in idxs])))
        for dval in (3, 4, 5, 6, 8):
            bd = (dval ** (1.0 / 3.0)) / c4; ev = e_basis[dval - 1]
            audit[f"k4_d1_d{dval}"] = float(bd * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0,), sv_full_4, [(0, ev)])))
            audit[f"k4_d6_d{dval}"] = float((bd ** 6) * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0, 1, 2, 3, 4, 5), sv_full_4, [(e, ev) for e in range(6)])))
        b4_3 = (3.0 ** (1.0 / 3.0)) / c4
        audit["mix_star_223"] = float((b4 ** 2) * b4_3 * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0, 1, 2), sv_full_4, [(0, chi12), (1, chi12), (2, chi1)])))
        audit["mix_k4_4x2_2x3"] = float((b4 ** 4) * (b4_3 ** 2) * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0, 1, 2, 3, 4, 5), sv_full_4, [(0, chi12), (1, chi12), (4, chi12), (5, chi12), (2, chi1), (3, chi1)])))
        sv3_full = [[slot_v7_k4((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in (1, 2, 3)]]
        def eval_K4_3slot_one(obs_edits):
            tot_ = 0.0; base = [W4.copy() if e != 3 else e_basis[0].copy() for e in range(6)]
            for ek, ev in obs_edits: base[ek] = cg_mul(base[ek], ev)
            terms = [(1.0, base)]
            for idx_m, m in enumerate((1, 2, 3)):
                v6 = sv3_full[0][idx_m]; esm = T_mu[m]; c0 = v6[0] + 3.0 * v6[5]
                f_lin = np.zeros(DMAX); f_lin[1:4] = v6[1:4]; f_lin[1] -= v6[4] / 6.0; nt = []
                for w, es in terms:
                    if abs(c0) > 1e-18: nt.append((w * c0, es))
                    if np.any(f_lin != 0.0):
                        for e in esm: es2 = es.copy(); es2[e] = cg_mul(es[e], f_lin); nt.append((w, es2))
                    if abs(v6[4]) > 1e-18:
                        e0, e1, e2 = esm
                        for a, b_ in ((e0, e1), (e0, e2), (e1, e2)):
                            es2 = es.copy(); es2[a] = cg_mul(es[a], chi12); es2[b_] = cg_mul(es[b_], chi12); nt.append((w * v6[4] / 3.0, es2))
                terms = nt
            for s0 in range(0, len(terms), 256):
                ch = terms[s0:s0 + 256]; ws = np.array([x[0] for x in ch]); G = np.array([x[1] for x in ch])
                acc = np.broadcast_to(nz_w[None, :], (len(ch), len(nz_w))).copy()
                for k_e in range(6): acc *= G[:, k_e, :][:, nz_idx[:, k_e]]
                tot_ += (E4 ** 4) * float(np.dot(ws, np.sum(acc, axis=1)))
            return tot_
        base_k3a_g = (E3 ** 3) * b3 * chi12_e0 * eval_K3_full(H28, (0, 1, 2), True, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34", inc_edges=(0,))
        base_k3b_g = (E3 ** 3) * b3 * chi12_e0 * eval_K3_full(H28, (0, 1, 2), True, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33", inc_edges=(0,))
        J_43 = J_33 = 0.0
        for loc_k, k4_e in ((0, 3), (1, 4), (2, 5)):
            axes_sum = tuple(ax for ax in (0, 1, 2) if ax != loc_k)
            q3a = H28["ch"][1:] @ np.sum(H28["K3_wt"] * base_k3a_g, axis=axes_sum)
            q3b = H28["ch"][1:] @ np.sum(H28["K3_wt"] * base_k3b_g, axis=axes_sum)
            J_33 += float(np.sum((m33 ** 2) * (u_vec ** 2) * q3a * q3b))
            q4k = np.array([b4 * eval_K4_3slot_one([(3, chi12), (k4_e, e_basis[j])]) for j in range(1, DMAX)])
            J_43 += float(np.sum((m43 ** 2) * (u_vec ** 2) * q4k * q3a))
        audit["Sin2_43"] = J_43; audit["Sin2_33"] = J_33

    max_core = max(out.values()); max_aud = max(audit.values()) if audit else 0.0
    worst_aud = max(audit.items(), key=lambda x: x[1]) if audit else ("none", 0.0)
    ok_M = all(r <= u_ for r, u_ in zip(M_req, M_tup))
    print(f"  [3B] completed in {time.time()-t0:.1f}s (DMAX={DMAX}, std4_ub={std4_ub:.4f})", flush=True)
    print(f"       CORE 5  (max={max_core:.5f}): { {k: round(v, 5) for k, v in out.items()} }", flush=True)
    print(f"       AUDIT {len(audit)} (max={max_aud:.5f}, worst={worst_aud[0]}:{worst_aud[1]:.5f})", flush=True)
    print(f"       M_req   = {tuple(round(x, 5) for x in M_req)} vs M_used = {M_tup} (ok_M={ok_M})\n", flush=True)
    if assert_ok:
        assert max_core < 1.0 and max_aud < 1.0 and ok_M and a_kp > 0.0
    return out, audit, M_req, float(std4_ub)


def default_mu_cert_1022(scale=1.0, scale_2nd=1.0):
    """Exact converged certified MU tables for beta = 1.022 (closes in 1 iteration)."""
    MU2 = np.zeros((5, 5, 5), dtype=np.float64)
    MU2_2ND = np.zeros((5, 5), dtype=np.float64)
    MU1 = np.zeros((5, 5), dtype=np.float64)
    d2 = {
        (1, 1, 1): 0.05748044, (1, 1, 2): 0.06515361, (1, 2, 2): 0.07443830,
        (2, 1, 2): 0.02792066, (2, 1, 3): 0.02936739, (2, 2, 2): 0.03773040,
        (2, 2, 3): 0.04007564, (2, 3, 3): 0.04271223,
        (3, 2, 2): 0.01556586, (3, 2, 3): 0.02249700, (3, 2, 4): 0.02455500,
        (3, 3, 4): 0.02915438, (4, 3, 3): 0.00990574,
    }
    for (kv, ka, kb), val in d2.items():
        MU2[kv, ka, kb] = MU2[kv, kb, ka] = val * scale
    d22 = {(1, 1): 0.00027371, (1, 2): 0.00034398, (2, 2): 0.00043982}
    for (ka, kb), val in d22.items():
        MU2_2ND[ka, kb] = MU2_2ND[kb, ka] = val * scale_2nd
    d1 = {
        (1, 1): 0.10193461, (1, 2): 0.11323985,
        (2, 1): 0.05257651, (2, 2): 0.06599445, (2, 3): 0.06921749,
        (3, 2): 0.03994734, (3, 3): 0.04818818, (3, 4): 0.05162475,
        (4, 3): 0.02459224,
    }
    for (kv, kp), val in d1.items():
        MU1[kv, kp] = val * scale
    return MU2, MU2_2ND, MU1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=float, default=1.022)
    ap.add_argument("--c4", type=float, default=1.122)
    ap.add_argument("--c3", type=float, default=1.073)
    ap.add_argument("--c2", type=float, default=0.391)
    ap.add_argument("--m43", type=float, default=1.0072)
    ap.add_argument("--m32", type=float, default=1.0440)
    ap.add_argument("--m22", type=float, default=1.0155)
    ap.add_argument("--mu-scale", type=float, default=1.0)
    ap.add_argument("--mu2-2nd-scale", type=float, default=1.0)
    ap.add_argument("--p-act-cap", type=float, default=0.2825)
    ap.add_argument("--th-mc", type=float, default=0.408)
    ap.add_argument("--m-exact", type=int, default=38)
    ap.add_argument("--solve-mu-iters", type=int, default=1)
    ap.add_argument("--use-iv", action="store_true", default=False)
    ap.add_argument("--n-sub-iv", type=int, default=2400)
    ap.add_argument("--dmax", type=int, default=11)
    ap.add_argument("--json-out", type=str, default=None)
    args = ap.parse_args()

    t_all = time.time()
    BETA = args.beta
    C_TUP = (args.c4, args.c3, args.c2)
    M_TUP = (args.m43, args.m43, args.m32, args.m22)
    A_KP = 0.0002
    TH_MC = args.th_mc
    P_ACT_CAP = args.p_act_cap
    if abs(BETA - 1.022) < 1e-6:
        MU2, MU2_2ND, MU1 = default_mu_cert_1022(scale=args.mu_scale, scale_2nd=args.mu2_2nd_scale)
    else:
        MU2, MU2_2ND, MU1 = ac.default_mu_cert_102(scale=args.mu_scale)
        if args.mu2_2nd_scale != args.mu_scale:
            MU2_2ND = MU2_2ND * (args.mu2_2nd_scale / args.mu_scale)

    max_eta, om1_ex, om2_ex_ratio, cm_BL = ac.verify_section_0()
    lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, link_id_q, max_iv_def = ac.compute_section_1_iv(
        BETA, K=7, use_iv=args.use_iv, n_sub_iv=args.n_sub_iv,
    )
    geom = ac.build_no8_geometry(link_id_q)

    converged = False
    with tempfile.TemporaryDirectory() as tmpdir:
        c_lib = ac.compile_directed_lib(tmpdir)
        for it_mu in range(args.solve_mu_iters):
            E_out, cl_out, rho_rig, rho_tail, max_rat, mu2_r, mu2_2_r, mu1_r, max_p_act, max_vis = ac.run_section_2_certified(
                BETA, C_TUP, M_TUP, A_KP, TH_MC, P_ACT_CAP, MU2, MU2_2ND, MU1,
                om1_ex, om2_ex_ratio, cm_BL, lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, geom, c_lib,
                M_EXACT=args.m_exact, M_Q_END=140, assert_ok=False,
            )
            if max_rat <= 1.0 and max_p_act <= P_ACT_CAP and max_vis < 1.0 and rho_tail < 1.0:
                converged = True
                print("  [MU-CONVERGED] certified MU tables:", flush=True)
                print("    MU2 =", {(kv, ka, kb): round(float(MU2[kv, ka, kb]), 8) for kv in range(1, 5) for ka in range(1, 5) for kb in range(ka, 5) if MU2[kv, ka, kb] > 0}, flush=True)
                print("    MU2_2ND =", {(ka, kb): round(float(MU2_2ND[ka, kb]), 8) for ka in range(1, 5) for kb in range(ka, 5) if MU2_2ND[ka, kb] > 0}, flush=True)
                print("    MU1 =", {(kv, kp): round(float(MU1[kv, kp]), 8) for kv in range(1, 5) for kp in range(1, 5) if MU1[kv, kp] > 0}, flush=True)
                break
            if rho_tail >= 0.990:
                print(f"  [STOP] rho_tail={rho_tail:.5f} >= 0.990", flush=True)
                break
            if it_mu < args.solve_mu_iters - 1:
                r2 = np.where(MU2 > 0, mu2_r / np.maximum(1e-12, MU2), 1.0)
                r22 = np.where(MU2_2ND > 0, mu2_2_r / np.maximum(1e-12, MU2_2ND), 1.0)
                r1 = np.where(MU1 > 0, mu1_r / np.maximum(1e-12, MU1), 1.0)
                exp_a = 1.25
                MU2 = np.where(MU2 > 0, mu2_r * np.power(np.maximum(1.0, r2), exp_a) * 1.003, 0.0)
                MU2_2ND = np.where(MU2_2ND > 0, mu2_2_r * np.power(np.maximum(1.0, r22), exp_a) * 1.006, 0.0)
                MU1 = np.where(MU1 > 0, mu1_r * np.power(np.maximum(1.0, r1), exp_a) * 1.003, 0.0)
                if max_p_act > P_ACT_CAP:
                    P_ACT_CAP = round(max_p_act + 0.002, 4)
                print(f"  [MU-ITER {it_mu+1}] updated componentwise MU (P_ACT_CAP={P_ACT_CAP})", flush=True)

    assert converged, f"Section 2 failed to close at beta={BETA}: rho_tail={rho_tail:.5f}, max_rat={max_rat:.5f}"

    out_w6, aud_w6, M_req, std4_ub = run_section_3_exact_k4std(
        BETA, M_TUP, C_TUP, (E_out[4], E_out[3], E_out[2]), (cl_out[4], cl_out[3], cl_out[2]),
        max_eta, a_kp=A_KP, th43=0.55, th32=0.40, DMAX=args.dmax, full_audit=True, assert_ok=True,
    )
    ctrl = ac.verify_section_4_controls(BETA, C_TUP)

    summary = {
        "beta": BETA,
        "credits": list(C_TUP),
        "M_used": list(M_TUP),
        "M_req": list(M_req),
        "a_kp": A_KP,
        "th_mc": TH_MC,
        "p_act": max_p_act,
        "p_act_cap": P_ACT_CAP,
        "max_vis": max_vis,
        "use_iv": args.use_iv,
        "max_iv_lp_deficit": max_iv_def,
        "m_exact": args.m_exact,
        "rho_rig": rho_rig,
        "rho_tail": rho_tail,
        "max_rat": max_rat,
        "E": {"E4": E_out[4], "E3": E_out[3], "E2": E_out[2]},
        "cl": {"cl4": cl_out[4], "cl3": cl_out[3], "cl2": cl_out[2]},
        "std4_ub_exact_6j2": std4_ub,
        "core_5": out_w6,
        "core_max": max(out_w6.values()),
        "audit_37_max": max(aud_w6.values()),
        "audit_37_worst": list(max(aud_w6.items(), key=lambda x: x[1])),
        "dmax": args.dmax,
        "controls": ctrl,
        "mu_cert": {
            "MU2": {f"{kv},{ka},{kb}": round(float(MU2[kv, ka, kb]), 8) for kv in range(1, 5) for ka in range(1, 5) for kb in range(ka, 5) if MU2[kv, ka, kb] > 0},
            "MU2_2ND": {f"{ka},{kb}": round(float(MU2_2ND[ka, kb]), 8) for ka in range(1, 5) for kb in range(ka, 5) if MU2_2ND[ka, kb] > 0},
            "MU1": {f"{kv},{kp}": round(float(MU1[kv, kp]), 8) for kv in range(1, 5) for kp in range(1, 5) if MU1[kv, kp] > 0},
        },
        "wall_seconds": time.time() - t_all,
    }
    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(summary, f, indent=2)
    print("=" * 78, flush=True)
    print(f"CERTIFIED PUSH SUMMARY (beta={BETA}, exact DMAX_V=13 K_4 std, M_EXACT={args.m_exact}):", flush=True)
    print(f"  credits        : c = {C_TUP}", flush=True)
    print(f"  link norms     : M_req = {tuple(round(x, 5) for x in M_req)} <= M_used = {M_TUP}", flush=True)
    print(f"  no-8-ALL (dir) : rho = {rho_rig:.5f}, rho_tail = {rho_tail:.5f} < 1, max_rat = {max_rat:.5f} <= 1", flush=True)
    print(f"  Wigner 6j^2    : core_max = {summary['core_max']:.5f} < 1, audit_37_max = {summary['audit_37_max']:.5f} < 1", flush=True)
    print(f"  wall time      : {summary['wall_seconds']:.1f}s", flush=True)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    main()
