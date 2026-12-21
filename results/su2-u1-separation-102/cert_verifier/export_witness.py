#!/usr/bin/env python3
"""
Discovery-Phase Witness Generator (Separate from Verification)
==============================================================
Following Flyspeck / Tucker / CAPD best practices, this script performs the
UNTRUSTED discovery step:
  1. Reads Section 2 certified upper bounds (E4, E3, E2, cl4, cl3, cl2) from
     `certificate_102.json`.
  2. Runs a fast double-precision fixed-point discovery iteration to locate the
     Section 3 Wigner 6j^2 contraction fixed point x* (12 components), including
     the exact rc-split triangle-inequality floor on (h4, h34, h33).
  3. Inflates x* slightly (+2e-6 relative, +1e-11 floor) to create a strict
     Knaster-Tarski post-fixed-point witness T_w6(x*)_hi < x*_lo.
  4. Computes the exact rational Wigner 6j^2 table SHA-256 and Section 1 exact
     1D Peter-Weyl u3_r caps, exports `witness_102.json`, and updates
     `SHA256SUMS`.

Verification is performed COMPLETELY INDEPENDENTLY by
`verify_certificate_rigorous.py` (which has zero solvers and zero iteration).
"""

import hashlib
import json
import math
import pathlib
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

_HERE = pathlib.Path(__file__).resolve().parent
_RES_DIR = _HERE.parent
sys.path.insert(0, str(_HERE))

import verify_certificate_rigorous as vcr

mp.mp.dps = 50
mp.iv.dps = 50


def discover_kt_witness(
    beta_exact: str,
    credits_exact: list[str],
    M_used_exact: list[str],
    a_kp_exact: str,
    th43_exact: str,
    th32_exact: str,
    sec2_inputs: dict[str, str],
) -> tuple[dict, str]:
    """Run fast float64 discovery for the 12-component Knaster-Tarski witness x*."""
    DMAX = 11
    D_OP, DZ = 6, 9
    T_mu = [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3)]

    beta = float(vcr.mpiv_scalar(beta_exact).mid)
    c4, c3, c2 = [float(vcr.mpiv_scalar(x).mid) for x in credits_exact]
    M43, M33, M32, M22 = [float(vcr.mpiv_scalar(x).mid) for x in M_used_exact]
    a_kp = float(vcr.mpiv_scalar(a_kp_exact).mid)
    th43 = float(vcr.mpiv_scalar(th43_exact).mid)
    th32 = float(vcr.mpiv_scalar(th32_exact).mid)
    E4 = float(vcr.mpiv_scalar(sec2_inputs["E4"]).mid)
    E3 = float(vcr.mpiv_scalar(sec2_inputs["E3"]).mid)
    E2 = float(vcr.mpiv_scalar(sec2_inputs["E2"]).mid)

    nz_idx, nz_w_iv, w6j_sha256 = vcr.build_exact_w6j2_table(DMAX)
    nz_w = 0.5 * (nz_w_iv.lo + nz_w_iv.hi)

    # CG tensor
    CG = np.zeros((DMAX, DMAX, DMAX), dtype=np.float64)
    for d1 in range(1, DMAX + 1):
        for d2 in range(1, DMAX + 1):
            for d3 in range(abs(d1 - d2) + 1, min(d1 + d2 - 1, DMAX) + 1, 2):
                CG[d1 - 1, d2 - 1, d3 - 1] = 1.0

    def cg_mul(a, b):
        return np.einsum("i,j,ijk->k", a, b, CG)

    e_basis = [np.eye(DMAX, dtype=np.float64)[k] for k in range(DMAX)]
    chi12 = e_basis[1]

    # High-precision Bessel ratios converted to float64 for discovery
    beta_iv = vcr.mpiv_scalar(beta_exact)
    I1_iv = vcr.mpiv_bessel_i(1, beta_iv)
    u = np.array([1.0] + [float((vcr.mpiv_bessel_i(d, beta_iv) / I1_iv).mid) for d in range(2, DMAX + 1)])
    d_arr = np.arange(1, DMAX + 1, dtype=np.float64)

    tail_cl2 = 0.0
    tail_q_hi = 0.0
    b_hi = mp.mpf(beta_iv.b)
    I1_lo = mp.mpf(I1_iv.a)
    for d in range(DMAX + 1, 55):
        u_ub = float(((b_hi / 2) ** d / (mp.mpf(math.factorial(d)) * I1_lo)) * mp.exp((b_hi ** 2) / (4 * (d + 1))))
        tail_cl2 += d * (d ** (2.0 / 3.0)) * u_ub
        tail_q_hi += (d * d) * (u_ub * u_ub)
    tail_cl2 += 1e-15
    tail_q_hi += 1e-15
    for d in range(6, DMAX + 1):
        tail_q_hi += (d * d) * (u[d - 1] ** 2)

    ea = math.exp(a_kp)
    m43, m33, m32, m22 = M43 * ea, M33 * ea, M32 * ea, M22 * ea
    u_vec = u[1:]
    W4 = np.zeros(DMAX); W4[0] = 1.0 + c4 * ea * tail_cl2; W4[1:] = c4 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    W3 = np.zeros(DMAX); W3[0] = 1.0 + c3 * ea * tail_cl2; W3[1:] = c3 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    W2 = np.zeros(DMAX); W2[0] = 1.0 + c2 * ea * tail_cl2; W2[1:] = c2 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    F2 = E2 * E2

    def make_q_vec(m_val):
        q = np.zeros(DMAX, dtype=np.float64)
        for idx in range(1, 5):
            q += (m_val * u[idx]) ** 2 * cg_mul(e_basis[idx], e_basis[idx])
        q[0] += (m_val ** 2) * tail_q_hi
        return q

    q43 = make_q_vec(m43); q33 = make_q_vec(m33); q32 = make_q_vec(m32); q22 = make_q_vec(m22)

    def triad_sums(m_val):
        ds_t = list(range(2, 24))
        w1_t = [m_val * d * float((vcr.mpiv_bessel_i(d, beta_iv) / I1_iv).mid) for d in ds_t]
        t112 = 0.0; thigh = 0.0
        for i1, d1 in enumerate(ds_t):
            for i2, d2 in enumerate(ds_t):
                for i3, d3 in enumerate(ds_t):
                    if (d1 + d2 + d3) % 2 == 0:
                        continue
                    if d1 + d2 - 1 < d3 or d1 + d3 - 1 < d2 or d2 + d3 - 1 < d1:
                        continue
                    val = w1_t[i1] * w1_t[i2] * w1_t[i3]
                    if sorted([d1, d2, d3]) == [2, 2, 3]:
                        t112 += val
                    else:
                        thigh += val
        return t112 / 3.0, thigh + 1e-12

    w112_43, thigh_43 = triad_sums(m43)
    w112_33, thigh_33 = triad_sums(m33)

    # Reuse exact Gauss-Chebyshev grids (midpoint float64)
    Q28_iv = vcr.build_k3_quad_iv(32, DMAX)
    Q42_iv = vcr.build_k3_quad_iv(48, DMAX)

    def mid_arr(iv):
        return 0.5 * (iv.lo + iv.hi)

    def mk_H(Q_iv):
        ch = mid_arr(Q_iv["ch"])
        w3_1d = W3 @ ch; q43_1d = q43 @ ch; q33_1d = q33 @ ch; q32_1d = q32 @ ch
        return {
            "ch": ch, "wt1": mid_arr(Q_iv["wt1"]), "K3_wt": mid_arr(Q_iv["K3_wt"]),
            "psi1": mid_arr(Q_iv["psi1"]), "psi_s": mid_arr(Q_iv["psi_s"]), "psi_sq": mid_arr(Q_iv["psi_sq"]),
            "W3_e": [w3_1d[:, None, None], w3_1d[None, :, None], w3_1d[None, None, :]],
            "q43_e": [q43_1d[:, None, None], q43_1d[None, :, None], q43_1d[None, None, :]],
            "q33_e": [q33_1d[:, None, None], q33_1d[None, :, None], q33_1d[None, None, :]],
            "q32_e": [q32_1d[:, None, None], q32_1d[None, :, None], q32_1d[None, None, :]],
        }

    H28 = mk_H(Q28_iv); H42 = mk_H(Q42_iv)
    wt1 = H28["wt1"]; chi1d = H28["ch"]
    W_K2_g = F2 * (W2 @ chi1d); A2_32_g = (0.5 / th32) * (q32 @ chi1d); A2_22_g = 0.5 * (q22 @ chi1d)

    def k3_int_spins(H, Wg): return H["ch"][1:] @ np.sum(H["K3_wt"] * Wg, axis=(0, 1))
    def k3_int_psi1(H, Wg): return float(np.sum(H["K3_wt"] * H["psi1"] * Wg))
    def k3_std(Wg):
        m1 = float(np.sum(H42["K3_wt"] * Wg)); m2 = float(np.sum(H42["K3_wt"] * Wg * Wg))
        return math.sqrt(max(0.0, m2 - m1 * m1))

    K3_IE_2 = [((0, 1, 2), True, E3 ** 3), ((2,), False, -(E3 ** 3 - E3 ** 2))]
    K3_IE_3 = [((0, 1, 2), True, E3 ** 3)]

    def eval_K3_full(H, em, tok, a4_v, a33_v, a23_v, g4, g33, h4, h33, mode):
        Wb = np.ones_like(H["psi1"])
        for e in em: Wb = Wb * H["W3_e"][e]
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

    # K4 3-slot tensors (matching exact psi_s / psi_sq operators in verify_certificate_rigorous.py)
    chi1 = e_basis[2]

    def apply_op(es, esm, tok, op):
        if op == 0: return [(1.0, es)]
        if op in (1, 2, 3):
            out = []
            for e in esm:
                es2 = es.copy(); es2[e] = cg_mul(es[e], e_basis[op]); out.append((1.0, es2))
            return out
        if not tok: return []
        e0, e1, e2 = esm; out = []
        if op == 4:
            for a, b in ((e0, e1), (e0, e2), (e1, e2)):
                es2 = es.copy(); es2[a] = cg_mul(es[a], chi12); es2[b] = cg_mul(es[b], chi12); out.append((1.0 / 3.0, es2))
            return out
        if op == 5:
            for a, b in ((e0, e1), (e0, e2), (e1, e2)):
                es2 = es.copy(); es2[a] = cg_mul(es[a], chi1); es2[b] = cg_mul(es[b], chi1); out.append((1.0 / 9.0, es2))
            es2 = es.copy()
            es2[e0] = cg_mul(es[e0], chi12); es2[e1] = cg_mul(es[e1], chi12); es2[e2] = cg_mul(es[e2], chi12)
            out.append((-1.0 / 3.0, es2))
            return out
        return []

    def build_K4_3slot(em, tm, sym12=False):
        T_sp = np.zeros((DMAX - 1, D_OP, D_OP, D_OP), dtype=np.float64)
        T_ps = np.zeros((D_OP, D_OP, D_OP), dtype=np.float64)
        base = [W4.copy() if e in em else e_basis[0].copy() for e in range(6)]
        esm1 = [e for e in T_mu[1] if e in em]; tok1 = 1 in tm
        esm2 = [e for e in T_mu[2] if e in em]; tok2 = 2 in tm
        esm3 = [e for e in T_mu[3] if e in em]; tok3 = 3 in tm
        for o1 in range(D_OP):
            t1 = apply_op(base, esm1, tok1, o1)
            if not t1: continue
            for o2 in range(o1 if sym12 else 0, D_OP):
                t2 = [(w1 * w2, e2) for w1, e1 in t1 for w2, e2 in apply_op(e1, esm2, tok2, o2)]
                if not t2: continue
                for o3 in range(D_OP):
                    terms = [(w2 * w3, e3) for w2, e2 in t2 for w3, e3 in apply_op(e2, esm3, tok3, o3)]
                    if not terms: continue
                    ws = np.array([w for w, _ in terms]); G = np.array([es for _, es in terms])
                    acc_base = np.broadcast_to(nz_w[None, :], (len(ws), len(nz_w))).copy()
                    for k in (0, 1, 2): acc_base *= G[:, k, :][:, nz_idx[:, k]]
                    acc45 = acc_base * G[:, 4, :][:, nz_idx[:, 4]] * G[:, 5, :][:, nz_idx[:, 5]]
                    G3 = G[:, 3, :]
                    for j_obs in range(1, DMAX):
                        G3m = np.einsum("bi,j,ijk->bk", G3, e_basis[j_obs], CG)
                        T_sp[j_obs - 1, o1, o2, o3] = float(np.dot(ws, np.sum(acc45 * G3m[:, nz_idx[:, 3]], axis=1)))
                    G4m = np.einsum("bi,j,ijk->bk", G[:, 4, :], chi12, CG)
                    G5m = np.einsum("bi,j,ijk->bk", G[:, 5, :], chi12, CG)
                    va = float(np.dot(ws, np.sum(acc_base * G3[:, nz_idx[:, 3]] * G4m[:, nz_idx[:, 4]] * G5m[:, nz_idx[:, 5]], axis=1)))
                    G3m = np.einsum("bi,j,ijk->bk", G3, chi12, CG)
                    vb = float(np.dot(ws, np.sum(acc45 * G3m[:, nz_idx[:, 3]], axis=1)))
                    T_ps[o1, o2, o3] = va / 3.0 - vb / 6.0
        if sym12:
            for o1 in range(D_OP):
                for o2 in range(o1 + 1, D_OP):
                    T_sp[:, o2, o1, :] = T_sp[:, o1, o2, :]
                    T_ps[o2, o1, :] = T_ps[o1, o2, :]
        for arr, axes in ((T_sp, [(1, 1), (2, 2), (3, 3)]), (T_ps, [(0, 1), (1, 2), (2, 3)])):
            for ax, m in axes:
                if m in tm:
                    s4 = [slice(None)] * arr.ndim; s4[ax] = 4
                    s1 = [slice(None)] * arr.ndim; s1[ax] = 1
                    arr[tuple(s4)] -= (1.0 / 6.0) * arr[tuple(s1)]
                    s5 = [slice(None)] * arr.ndim; s5[ax] = 5
                    s0 = [slice(None)] * arr.ndim; s0[ax] = 0
                    s2 = [slice(None)] * arr.ndim; s2[ax] = 2
                    arr[tuple(s5)] += (5.0 / 12.0) * arr[tuple(s0)] + (1.0 / 4.0) * arr[tuple(s2)]
        return T_sp, T_ps

    T3_m11_sp, T3_m11_ps = build_K4_3slot((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), sym12=True)
    T3_m10_sp, T3_m10_ps = build_K4_3slot((0, 1, 3), (3,), sym12=False)
    T3_m01_sp, T3_m01_ps = build_K4_3slot((3, 4, 5), (0,), sym12=False)
    T3_m00_sp, T3_m00_ps = build_K4_3slot((3,), (), sym12=False)
    K4_3_IE2 = [
        ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, T3_m11_sp, T3_m11_ps),
        ((0, 1, 3), (3,), -(E4 ** 3) * (E4 - 1.0), T3_m10_sp, T3_m10_ps),
        ((3, 4, 5), (0,), -(E4 ** 3) * (E4 - 1.0), T3_m01_sp, T3_m01_ps),
        ((3,), (), (E4 ** 2) * ((E4 - 1.0) ** 2), T3_m00_sp, T3_m00_ps),
    ]
    K4_3_IE3 = [
        ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, T3_m11_sp, T3_m11_ps),
        ((3, 4, 5), (0,), -(E4 ** 3) * (E4 - 1.0), T3_m01_sp, T3_m01_ps),
    ]

    def K4_W_L2(em):
        b_sq = [cg_mul(W4, W4) if e in em else e_basis[0] for e in range(6)]
        acc = nz_w.copy()
        for k in range(6): acc *= b_sq[k][nz_idx[:, k]]
        return math.sqrt(max(0.0, float(np.sum(acc))))

    W4_L2 = {em: K4_W_L2(em) for em in ((0, 1, 2, 3, 4, 5), (3, 4, 5))}

    def slot_v7(em, tm, m, c_always, a_vec, g_val, h_val, add_A=True):
        esm_n = sum(1 for e in T_mu[m] if e in em); tok = m in tm
        v = np.zeros(D_OP, dtype=np.float64); v[0] = c_always
        if add_A:
            cA = 0.5 * th43
            v[0] += cA * esm_n * q43[0]; v[1:4] += cA * q43[1:4]
            v[0] += cA * esm_n * float(np.sum(d_arr[4:] * np.abs(q43[4:])))
            if tok: v[0] += cA * thigh_43; v[5] += cA * w112_43
        if a_vec is not None:
            v[1:4] += a_vec[:3]; v[0] += esm_n * float(np.sum(d_arr[4:] * np.abs(a_vec[3:])))
        if tok: v[0] += h_val; v[4] += g_val
        return v

    def slot_linf(v6, esm_n, tok):
        val = abs(v6[0]) + esm_n * (2.0 * abs(v6[1]) + 3.0 * abs(v6[2]) + 4.0 * abs(v6[3]))
        if tok: val += 3.0 * abs(v6[4]) + 3.0 * abs(v6[5])
        return val

    # First run the exact univariate rc recursion (DZ=9) to obtain the rc-split floor on h34, h33, h4
    def poly1_mul(P, Q, dz):
        out = [None] * (dz + 1)
        for i in range(dz + 1):
            if P[i] is None: continue
            for j in range(dz + 1 - i):
                if Q[j] is None: continue
                out[i + j] = P[i] * Q[j] if out[i + j] is None else (out[i + j] + P[i] * Q[j])
        return out

    def poly1_prod(pl, dz):
        cur = pl[0]
        for p in pl[1:]: cur = poly1_mul(cur, p, dz)
        return cur

    a2_3 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a2_2 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_4 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_3 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_2 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a4_p = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    g4_p = [0.0] * (DZ + 1); g34_p = [0.0] * (DZ + 1); g33_p = [0.0] * (DZ + 1)
    h4_p = [0.0] * (DZ + 1); h34_p = [0.0] * (DZ + 1); h33_p = [0.0] * (DZ + 1)
    W34_rc_42 = np.zeros((48, 48, 48)); W33_rc_42 = np.zeros((48, 48, 48))

    for k in range(DZ + 1):
        def s1(A, av): return [1.0 + A if i == 0 else (av[i] @ chi1d[1:]) for i in range(k + 1)]
        W23_k = W_K2_g * poly1_prod([s1(A2_32_g, a3_2), s1(A2_22_g, a2_2), s1(A2_22_g, a2_2)], k)[k]
        W22_k = W_K2_g * poly1_prod([s1(A2_32_g, a3_2), s1(A2_32_g, a3_2), s1(A2_22_g, a2_2)], k)[k]

        def k3_rc(H, em, tok, mode):
            Wb = np.ones_like(H["psi1"])
            for e in em: Wb = Wb * H["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H["q43_e"][e] for e in em) + (w112_43 * H["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H["q33_e"][e] for e in em) + (w112_33 * H["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, av, gv, hv):
                out = [1.0 + A]
                for i in range(1, k + 1):
                    f1d = av[i] @ H["ch"][1:]
                    fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                    out.append(sum(fe[e] for e in em) + (gv[i] * H["psi_s"] + hv[i] if tok else 0.0))
                return out
            p4 = mk_p(A4, a4_p, g4_p, h4_p); p3 = mk_p(A3, a3_3, g33_p, h33_p)
            p2 = []
            for e in em:
                if mode == "32" and e == 2: continue
                pe = [1.0 + (0.5 * th32) * H["q32_e"][e]]
                for i in range(1, k + 1):
                    f1d = a2_3[i] @ H["ch"][1:]
                    pe.append([f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]][e])
                p2.append(pe)
            return Wb * poly1_prod(([p3] if mode == "34" else ([p4] if mode == "33" else [p4, p3])) + p2, k)[k]

        W34_2k = sum(c * k3_rc(H28, em, tok, "34") for em, tok, c in K3_IE_2)
        W33_2k = sum(c * k3_rc(H28, em, tok, "33") for em, tok, c in K3_IE_2)
        W32_2k = sum(c * k3_rc(H28, em, tok, "32") for em, tok, c in K3_IE_2)
        W34_3k = sum(c * k3_rc(H28, em, tok, "34") for em, tok, c in K3_IE_3)
        W33_3k = sum(c * k3_rc(H28, em, tok, "33") for em, tok, c in K3_IE_3)

        def k4_rc(packs):
            sp = np.zeros(DMAX - 1); ps = 0.0
            for em, tm, coeff, T_sp, T_ps in packs:
                vs = {m: [slot_v7(em, tm, m, 1.0 if i == 0 else 0.0,
                                  None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i],
                                  0.0 if i == 0 else h34_p[i], add_A=(i == 0))
                          for i in range(k + 1)] for m in (1, 2, 3)}
                for i1 in range(k + 1):
                    for i2 in range(k + 1 - i1):
                        i3 = k - i1 - i2
                        sp += coeff * np.einsum("sijk,i,j,k->s", T_sp, vs[1][i1], vs[2][i2], vs[3][i3])
                        ps += coeff * float(np.einsum("ijk,i,j,k->", T_ps, vs[1][i1], vs[2][i2], vs[3][i3]))
            return sp, ps

        sp4_2k, _ = k4_rc(K4_3_IE2)
        _, ps4_3k = k4_rc(K4_3_IE3)

        if k < DZ:
            a2_3[k + 1] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W23_k))
            a2_2[k + 1] = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W22_k))
            a3_4[k + 1] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins(H28, W34_2k))
            a3_3[k + 1] = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins(H28, W33_2k))
            a3_2[k + 1] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins(H28, W32_2k))
            g34_p[k + 1] = w112_43 * max(0.0, k3_int_psi1(H28, W34_3k))
            g33_p[k + 1] = w112_33 * max(0.0, k3_int_psi1(H28, W33_3k))
            W34_3k_42 = sum(c * k3_rc(H42, em, tok, "34") for em, tok, c in K3_IE_3)
            W33_3k_42 = sum(c * k3_rc(H42, em, tok, "33") for em, tok, c in K3_IE_3)
            W34_rc_42 += W34_3k_42; W33_rc_42 += W33_3k_42
            h34_p[k + 1] = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std(W34_3k_42)
            h33_p[k + 1] = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std(W33_3k_42)
            a4_p[k + 1] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2k)
            g4_p[k + 1] = w112_43 * max(0.0, ps4_3k)
            l2_4k = 0.0
            for em, tm, coeff, _, _ in K4_3_IE3:
                vs = {m: [slot_v7(em, tm, m, 1.0 if i == 0 else 0.0,
                                  None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i],
                                  0.0 if i == 0 else h34_p[i], add_A=(i == 0))
                          for i in range(k + 1)] for m in (1, 2, 3)}
                lm = {m: [slot_linf(vs[m][i], sum(1 for e in T_mu[m] if e in em), m in tm) for i in range(k + 1)] for m in (1, 2, 3)}
                s_k = sum(lm[1][i1] * lm[2][i2] * lm[3][k - i1 - i2] for i1 in range(k + 1) for i2 in range(k + 1 - i1))
                l2_4k += abs(coeff) * W4_L2[em] * s_k
            h4_p[k + 1] = thigh_43 * (1.0 / math.sqrt(24.0)) * l2_4k

    sum_h34_p = sum(h34_p); sum_h33_p = sum(h33_p); sum_h4_p = sum(h4_p)

    # Now iterate the full monotone operator T_w6 (including rc-split floor on h34/h33/h4)
    a4 = (m43 ** 2) * (u_vec ** 2) * 0.4; a3_f4 = (m43 ** 2) * (u_vec ** 2) * 0.3
    a3_f3 = (m33 ** 2) * (u_vec ** 2) * 0.3; a3_f2 = (m32 ** 2) * (u_vec ** 2) * 0.3
    a2_f3 = (m32 ** 2) * (u_vec ** 2) * 0.2; a2_f2 = (m22 ** 2) * (u_vec ** 2) * 0.2
    g4 = w112_43 * 0.1; g34 = w112_43 * 0.1; g33 = w112_33 * 0.1
    h4 = max(sum_h4_p, thigh_43 * 0.2)
    h34 = max(sum_h34_p, thigh_43 * 0.2)
    h33 = max(sum_h33_p, thigh_33 * 0.2)

    for it in range(120):
        f32_g = a3_f2 @ chi1d[1:]; f22_g = a2_f2 @ chi1d[1:]
        W23_g = W_K2_g * (1.0 + A2_32_g + f32_g) * ((1.0 + A2_22_g + f22_g) ** 2)
        W22_g = W_K2_g * ((1.0 + A2_32_g + f32_g) ** 2) * (1.0 + A2_22_g + f22_g)
        a23_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W23_g))
        a22_n = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W22_g))

        W34_2 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_2)
        W33_2 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_2)
        W32_2 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "32") for em, tok, c in K3_IE_2)
        W34_3 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_3)
        W33_3 = sum(c * eval_K3_full(H28, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_3)
        a34_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins(H28, W34_2))
        a33_n = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins(H28, W33_2))
        a32_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins(H28, W32_2))
        g34_n = w112_43 * max(0.0, k3_int_psi1(H28, W34_3))
        g33_n = w112_33 * max(0.0, k3_int_psi1(H28, W33_3))

        W34_3_42 = sum(c * eval_K3_full(H42, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_3)
        W33_3_42 = sum(c * eval_K3_full(H42, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_3)
        h34_n = max(
            sum_h34_p + thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std(W34_3_42 - W34_rc_42),
            thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std(W34_3_42),
        )
        h33_n = max(
            sum_h33_p + thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std(W33_3_42 - W33_rc_42),
            thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std(W33_3_42),
        )

        sp4 = np.zeros(DMAX - 1); ps4 = 0.0
        for em, tm, coeff, T_sp, T_ps in K4_3_IE2:
            v1 = slot_v7(em, tm, 1, 1.0, a3_f4, g34, h34, add_A=True)
            v2 = slot_v7(em, tm, 2, 1.0, a3_f4, g34, h34, add_A=True)
            v3 = slot_v7(em, tm, 3, 1.0, a3_f4, g34, h34, add_A=True)
            sp4 += coeff * np.einsum("sijk,i,j,k->s", T_sp, v1, v2, v3)
        for em, tm, coeff, T_sp, T_ps in K4_3_IE3:
            v1 = slot_v7(em, tm, 1, 1.0, a3_f4, g34, h34, add_A=True)
            v2 = slot_v7(em, tm, 2, 1.0, a3_f4, g34, h34, add_A=True)
            v3 = slot_v7(em, tm, 3, 1.0, a3_f4, g34, h34, add_A=True)
            ps4 += coeff * float(np.einsum("ijk,i,j,k->", T_ps, v1, v2, v3))
        a4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4)
        g4_n = w112_43 * max(0.0, ps4)
        std4_ub = 0.0
        for em, tm, coeff, _, _ in K4_3_IE3:
            p = abs(coeff) * W4_L2[em]
            for m in (1, 2, 3):
                vm = slot_v7(em, tm, m, 1.0, a3_f4, g34, h34, add_A=True)
                p *= slot_linf(vm, sum(1 for e in T_mu[m] if e in em), m in tm)
            std4_ub += p
        h4_n = max(sum_h4_p, thigh_43 * (1.0 / math.sqrt(24.0)) * std4_ub)

        diff = max(
            float(np.max(np.abs(a4_n - a4))), float(np.max(np.abs(a34_n - a3_f4))),
            float(np.max(np.abs(a33_n - a3_f3))), float(np.max(np.abs(a32_n - a3_f2))),
            float(np.max(np.abs(a23_n - a2_f3))), float(np.max(np.abs(a22_n - a2_f2))),
            abs(g4_n - g4), abs(g34_n - g34), abs(g33_n - g33),
            abs(h4_n - h4), abs(h34_n - h34), abs(h33_n - h33),
        )
        a4, a3_f4, a3_f3, a3_f2, a2_f3, a2_f2 = a4_n, a34_n, a33_n, a32_n, a23_n, a22_n
        g4, g34, g33, h4, h34, h33 = g4_n, g34_n, g33_n, h4_n, h34_n, h33_n
        if diff < 1e-14:
            print(f"  Discovery converged in {it + 1} iterations (diff={diff:.3e})", flush=True)
            break

    # Inflate slightly to guarantee strict Knaster-Tarski post-fixed point T_w6(x*)_hi < x*_lo
    def fmt_arr(arr):
        return [f"{float(v) * (1.0 + 2e-6) + 1e-11:.17g}" for v in arr]

    def fmt_sc(val):
        return f"{float(val) * (1.0 + 2e-6) + 1e-11:.17g}"

    witness_kt = {
        "a4": fmt_arr(a4),
        "a3_f4": fmt_arr(a3_f4),
        "a3_f3": fmt_arr(a3_f3),
        "a3_f2": fmt_arr(a3_f2),
        "a2_f3": fmt_arr(a2_f3),
        "a2_f2": fmt_arr(a2_f2),
        "g4": fmt_sc(g4),
        "g34": fmt_sc(g34),
        "g33": fmt_sc(g33),
        "h4": fmt_sc(h4),
        "h34": fmt_sc(h34),
        "h33": fmt_sc(h33),
    }
    return witness_kt, w6j_sha256


def main():
    t0 = time.time()
    cert102 = json.loads((_RES_DIR / "certificate_102.json").read_text())
    sec2 = {
        "E4": f"{cert102['E']['E4']:.17g}",
        "E3": f"{cert102['E']['E3']:.17g}",
        "E2": f"{cert102['E']['E2']:.17g}",
        "cl4": f"{cert102['cl']['cl4']:.17g}",
        "cl3": f"{cert102['cl']['cl3']:.17g}",
        "cl2": f"{cert102['cl']['cl2']:.17g}",
    }
    beta_exact = "51/50"
    credits_exact = ["1128/1000", "1075/1000", "395/1000"]
    M_used_exact = ["10095/10000", "10095/10000", "10460/10000", "10155/10000"]
    a_kp_exact = "2/10000"
    th43_exact = "55/100"
    th32_exact = "40/100"

    print("Exporting immutable witness archive for beta = 51/50 (1.020)...", flush=True)
    u3_res = vcr.certify_section1_u3_exact_iv(vcr.mpiv_scalar(beta_exact), n_sub=64)
    u3_caps = {f"{k[0]},{k[1]},{k[2]}": f"{hi + 1e-12:.17g}" for k, (lo, hi) in sorted(u3_res.items())}

    kt_witness, w6j_sha256 = discover_kt_witness(
        beta_exact, credits_exact, M_used_exact, a_kp_exact, th43_exact, th32_exact, sec2
    )

    witness = {
        "schema_version": 1,
        "description": "Immutable Section 1 u3_r + Section 3 DMAX=11 Wigner 6j^2 Knaster-Tarski witness for 4D SU(2) at beta = 51/50 = 1.020",
        "beta_exact": beta_exact,
        "dmax": 11,
        "max_eta": [0, 0, 0, 1, 1, 2, 3, 3, 4, 5],
        "credits_exact": credits_exact,
        "M_used_exact": M_used_exact,
        "a_kp_exact": a_kp_exact,
        "th43_exact": th43_exact,
        "th32_exact": th32_exact,
        "section2_inputs": sec2,
        "w6j2_exact_sha256": w6j_sha256,
        "section1_u3_caps": u3_caps,
        "section3_kt_witness": kt_witness,
    }

    wpath = _HERE / "witness_102.json"
    wpath.write_text(json.dumps(witness, indent=2) + "\n")
    digest = hashlib.sha256(wpath.read_bytes()).hexdigest()
    (_HERE / "SHA256SUMS").write_text(f"{digest}  {wpath.name}\n")
    print(f"Wrote {wpath.name} (sha256={digest}) in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
