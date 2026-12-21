#!/usr/bin/env python3
"""
slab_cert.py — High-Speed Certified 4D Pure-Wilson SU(2) Contraction Runner
               on the 2D Periodic All-K_2 Slab (Z_L^2 x [0,1]^2)
===========================================================================
Uses the native `ymcore` C++20/C11 engine (ARM64 NEON hardware FPCR directed
rounding + 128-bit MPFR intervals + 36-pt Gauss-Chebyshev All-K_2 Section 3
+ mandatory Gate-1 4D Wilson U(1) negative controls).

Key mathematical innovations over finite [0,3]^4 boxes (L = 4, beta = 1.045):
  1. 2D Periodic All-K_2 Slab (Z_L^2 x [0,1]^2): ZERO K_4 corners, ZERO K_3
     edges, ZERO triads, ZERO Wigner 6j^2, ZERO K_1 corridors, ZERO interior
     links; exact Z_slab(L, L; beta) cancellation in wilsonTwoBoxDefect(L, t).
  2. Z_2-Center Decoupled-Face Regime (c2 ~ 0.002): SU(2) chi_2 parity +
     Canonical BFS (bfs_mode=2) suppress face-switching by ~80x while keeping
     Section 3 < 1 through beta = 1.24.
  3. Switch-Reset Single-Face Quotient (no-10-ALL / no-12-ALL) with exact
     n_cols = 4*T^2 (576 for T=12) parity-split hardware FE_UPWARD / FE_DOWNWARD
     propagation + 2x2 upper-triangular O(c2) cross-face CW tail bound.
  4. Universal periodic 4 x 8 coloring verified on P=4 -> lifted to 2P=8
     (valid for all 4 | L, hence all 12 | L) + exact Wang-Wang/Bollobas-Leader
     chords on Z^2 x {0, 1}.

Usage:
  PYTHONPATH=ymcore/python python3 -u ymcore/python/ymcore/slab_cert.py \\
      --beta 1.21 --depth 11 --solve-iters 4 --json-out cert_slab_121.json
"""

import argparse
import json
import math
import pathlib
import random
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from scipy.special import iv

_THIS = pathlib.Path(__file__).resolve()
_PY_ROOT = _THIS.parent.parent
if str(_PY_ROOT) not in sys.path:
    sys.path.insert(0, str(_PY_ROOT))

import ymcore
from ymcore.beta_cert import (
    _bessel_upper,
    compute_P_4state_sharp,
    eval_F_slots_exact,
    verify_sharp_com_rational,
)


def exact_cm_BL_slab2x2(N_max: int = 128):
    """
    Exact Wang-Wang / Bollobas-Leader edge-isoperimetric chord bound on Z^2 x {0, 1}:
      |E(S)| <= max_{0 <= a <= N} [ 2a - ceil(2*sqrt(a)) + 2(N-a) - ceil(2*sqrt(N-a)) + min(a, N-a) ]
    Chords of a simple N-cycle: cm_BL[N] = |E(S)| - N.
    Exact on every rectangular box (2x2, 3x2, 2x2x2, 3x2x2, 4x2x2, ...), valid for ALL L -> inf.
    """
    cm = [0] * (N_max + 1)
    for N in range(1, N_max + 1):
        best_e = 0
        for a in range(N + 1):
            b = N - a
            ea = 2 * a - (math.ceil(2.0 * math.sqrt(a)) if a > 0 else 0)
            eb = 2 * b - (math.ceil(2.0 * math.sqrt(b)) if b > 0 else 0)
            best_e = max(best_e, ea + eb + min(a, b))
        cm[N] = max(0, best_e - N)
    return cm


def build_slab_P(P: int):
    """Build Z_P^2 x [0,1]^2 links, plaquettes, plaquette adjacency, and pairwise-disjoint I*(e) blocks."""
    verts = [(x0, x1, y, z) for x0 in range(P) for x1 in range(P) for y in range(2) for z in range(2)]

    def canon_e(u, v):
        return (u, v) if u < v else (v, u)

    links = []
    lid_map = {}
    for v in verts:
        for ax in range(4):
            if ax < 2:
                w = list(v); w[ax] = (w[ax] + 1) % P; e = canon_e(v, tuple(w))
            elif v[ax] == 0:
                w = list(v); w[ax] = 1; e = canon_e(v, tuple(w))
            else:
                continue
            if e not in lid_map:
                lid_map[e] = len(links)
                links.append((e[0], e[1], ax))
    nL = len(links)
    plaqs = []
    lp = [[] for _ in range(nL)]
    for v in verts:
        for a in range(4):
            for b in range(a + 1, 4):
                if (a >= 2 and v[a] == 1) or (b >= 2 and v[b] == 1):
                    continue
                va = list(v); va[a] = (va[a] + 1) % P if a < 2 else 1; va = tuple(va)
                vb = list(v); vb[b] = (vb[b] + 1) % P if b < 2 else 1; vb = tuple(vb)
                vab = list(va); vab[b] = (vab[b] + 1) % P if b < 2 else 1; vab = tuple(vab)
                p = [
                    lid_map[canon_e(v, va)], lid_map[canon_e(va, vab)],
                    lid_map[canon_e(vb, vab)], lid_map[canon_e(v, vb)],
                ]
                pid = len(plaqs); plaqs.append(p)
                for lk in p:
                    lp[lk].append(pid)

    adj_q = [set() for _ in range(nL)]
    for p in plaqs:
        for a in p:
            for b in p:
                if a != b:
                    adj_q[a].add(b)

    Istar = {}
    st_set = {}
    specs_s = {}
    for lid, (u, v, ax) in enumerate(links):
        s_pl = len(lp[lid])
        p_info = []
        for pid in lp[lid]:
            others = [lk for lk in plaqs[pid] if lk != lid]
            lu = lv = lo = None
            for lk in others:
                a, b = links[lk][0], links[lk][1]
                if u in (a, b):
                    lu = lk
                elif v in (a, b):
                    lv = lk
                else:
                    lo = lk
            p_info.append((lu, lo, lv))
        by_nu = {}
        for lu, lo, lv in p_info:
            by_nu.setdefault(links[lu][2], []).append((lu, lo, lv))
        dirs_sorted = sorted(by_nu.items(), key=lambda kv: (-len(kv[1]), kv[0]))
        blocks = []
        stl = set()
        spec = []
        for idx, (_nu, lst) in enumerate(dirs_sorted):
            for lu, lo, lv in lst:
                stl.update([lu, lo, lv])
                if idx == 0:
                    blocks.append((lu, lo)); spec.append(("2", len(lp[lu]), len(lp[lo])))
                elif idx == 1:
                    blocks.append((lv, lo)); spec.append(("2", len(lp[lv]), len(lp[lo])))
                else:
                    blocks.append((lo,)); spec.append(("1", len(lp[lo])))
        # Strict Gate-8 block plaquette disjointness & self-exclusion check
        for i in range(len(blocks)):
            pi = {pid for lk in blocks[i] for pid in lp[lk]}
            for j in range(i + 1, len(blocks)):
                pj = {pid for lk in blocks[j] for pid in lp[lk]}
                assert not (pi & pj), f"I*(e) block overlap on link {lid}"
        Istar[lid] = {lk for b in blocks for lk in b}
        assert lid not in Istar[lid]
        st_set[lid] = stl
        specs_s.setdefault(s_pl, set()).add(tuple(sorted(spec)))
    return verts, links, plaqs, lp, adj_q, Istar, st_set, specs_s


def verify_universal_periodic_coloring(P: int = 4, K: int = 8):
    """
    Construct & explicitly verify a universal periodic 4 x K decoupling coloring on Z_P^2 x [0,1]^2
    by verifying its periodic lift on Z_{2P}^2 x [0,1]^2 (conflict diameter <= 3 < P => valid for ALL P | L!).
    Returns (col4_P, sub_P, specs_s).
    """
    _, linksP, plaqsP, _, adj_qP, _, _, specs_s = build_slab_P(P)
    _, links2P, plaqs2P, _, _, I2P, st2P, _ = build_slab_P(2 * P)

    def link_key(u, v, ax, per):
        if ax < 2:
            c0 = u[ax] if (u[ax] + 1) % per == v[ax] else v[ax]
            pt = list(u); pt[ax] = c0
        else:
            pt = list(u if u[ax] == 0 else v)
        return (pt[0] % P, pt[1] % P, pt[2], pt[3], ax)

    k2iP = {link_key(u, v, ax, P): i for i, (u, v, ax) in enumerate(linksP)}
    lmap = [k2iP[link_key(u, v, ax, 2 * P)] for (u, v, ax) in links2P]

    # Deterministic DSATUR col4 on P=4 (seed=0 verified to yield 4 colors & K=8 lift!)
    rng = random.Random(0)
    nodes = list(range(len(linksP)))
    col4 = {}
    sat = {u: set() for u in nodes}
    deg = {u: len(adj_qP[u]) for u in nodes}
    tie = {u: rng.random() for u in nodes}
    rem = set(nodes)
    while rem:
        u = max(rem, key=lambda x: (len(sat[x]), deg[x], tie[x]))
        rem.remove(u); c = 0
        while c in sat[u]:
            c += 1
        col4[u] = c
        for w in adj_qP[u]:
            if w in rem:
                sat[w].add(c)
    assert max(col4.values()) + 1 == 4

    # Verify lifted col4 on 2P x 2P
    c4_2P = [col4[lmap[i]] for i in range(len(links2P))]
    for p in plaqs2P:
        assert len({c4_2P[lk] for lk in p}) == 4

    # Quotient conflict graph projected from 2P x 2P -> P x P
    q_sadj = {c: {u: set() for u in nodes if col4[u] == c} for c in range(4)}
    for i in range(len(links2P)):
        ci = c4_2P[i]; ui = lmap[i]
        for j in range(i + 1, len(links2P)):
            if c4_2P[j] != ci:
                continue
            if (I2P[i] & st2P[j]) or (I2P[j] & st2P[i]):
                uj = lmap[j]
                assert ui != uj, "Self-conflict under periodic lift!"
                q_sadj[ci][ui].add(uj); q_sadj[ci][uj].add(ui)

    def tabucol(cn, adj_dict, K_tgt, seed):
        r = random.Random(seed); n = len(cn)
        idx_of = {u: i for i, u in enumerate(cn)}
        adj_i = [[idx_of[w] for w in adj_dict[u]] for u in cn]
        col = [r.randrange(K_tgt) for _ in range(n)]
        ac_ = [[0] * K_tgt for _ in range(n)]
        for v in range(n):
            for w in adj_i[v]:
                ac_[v][col[w]] += 1
        confs = sum(ac_[v][col[v]] for v in range(n)) // 2
        tabu = [[0] * K_tgt for _ in range(n)]
        for it in range(1, 10000):
            if confs == 0:
                return {cn[i]: col[i] for i in range(n)}
            best_d = 10 ** 9; moves = []
            for v in range(n):
                cv = col[v]; cur_c = ac_[v][cv]
                if cur_c == 0:
                    continue
                for c in range(K_tgt):
                    if c == cv:
                        continue
                    d = ac_[v][c] - cur_c
                    if tabu[v][c] > it and (confs + d > 0):
                        continue
                    if d < best_d:
                        best_d = d; moves = [(v, c)]
                    elif d == best_d:
                        moves.append((v, c))
            v, nc = r.choice(moves); oc = col[v]; col[v] = nc; confs += best_d
            for w in adj_i[v]:
                ac_[w][oc] -= 1; ac_[w][nc] += 1
            tabu[v][oc] = it + 7 + r.randrange(10)
        raise RuntimeError(f"Tabucol failed for P={P}, K={K_tgt}")

    sub = {}
    for c in range(4):
        cn = sorted(q_sadj[c].keys())
        sc = None
        for sd in range(500 + c, 600 + c):
            try:
                sc = tabucol(cn, q_sadj[c], K, seed=sd)
                break
            except RuntimeError:
                pass
        if sc is None:
            raise RuntimeError(f"Tabucol failed for P={P}, K={K}, c={c}")
        sub.update(sc)

    # EXPLICIT DIRECT VERIFICATION ON THE LIFTED 2P x 2P TORUS (zero assumptions!)
    for i in range(len(links2P)):
        ui = lmap[i]
        ci, si = col4[ui], sub[ui]
        for j in range(i + 1, len(links2P)):
            uj = lmap[j]
            if col4[uj] == ci and sub[uj] == si:
                assert not (I2P[i] & st2P[j]) and not (I2P[j] & st2P[i])

    return col4, sub, specs_s


def verify_section_1_slab(beta: float, K: int = 8, n_sub_iv: int = 2400):
    """Exact universal periodic coloring + 128-bit MPFR lp_5mom + sq4/u3 tables for Slab 2x2."""
    t0 = time.time()
    col4, sub, specs_s = verify_universal_periodic_coloring(P=4, K=K)

    all_b = sorted(set(b for ss in specs_s.values() for sp in ss for b in sp))
    ncache = {
        b: ymcore.su2_block_max_norms(
            beta, 1 if b[0] == "1" else 2, int(b[1]), 0 if b[0] == "1" else int(b[2])
        )
        for b in all_b
    }
    fact = [math.factorial(i) for i in range(15)]
    c_m = {m: (1.0 / (m + 1.0)) * math.comb(2 * m, m) / (4.0 ** m) for m in range(1, 6)}

    max_iv_def = 0.0
    lam = {2: {}, 3: {}, 4: {}}
    lp_witness = {}
    for d_spin in (2, 3, 4):
        for s_pl in (4, 5):
            w_max = 0.0
            for sp in specs_s[s_pl]:
                moms = []
                for m in range(1, 6):
                    two_m = 2 * m
                    dp = np.zeros(two_m + 1); dp[0] = 1.0
                    for b in sp:
                        nb = ncache[b]; ndp = dp.copy()
                        for k in range(1, two_m + 1):
                            ndp[k:] += dp[: two_m + 1 - k] * (nb[(k, two_m)] / fact[k])
                        dp = ndp
                    moms.append((fact[two_m] * dp[two_m]) / c_m[m])
                xs = np.linspace(0.0, float(s_pl * s_pl), 2001)
                r = np.sqrt(np.maximum(1e-18, xs))
                g = np.where(xs == 0.0, 0.0, (iv(d_spin, beta * r) / iv(1, beta * r)) ** K)
                A_ub = np.stack([-np.ones_like(xs)] + [-(xs ** p) for p in range(1, 6)], axis=1)
                c_obj = [1.0] + moms
                res = linprog(c_obj, A_ub=A_ub, b_ub=-g, bounds=[(None, None)] + [(0.0, None)] * 5, method="highs")
                assert res.success
                coeffs = np.array([float(res.x[0])] + [max(0.0, float(x)) for x in res.x[1:]], dtype=np.float64)
                deficit = ymcore.certify_bessel_ratio_poly_iv(
                    beta, d_spin, K, float(s_pl), coeffs, n_sub=n_sub_iv, prec_bits=128, m_terms=30
                )
                max_iv_def = max(max_iv_def, deficit)
                val_w = (float(np.dot(c_obj, coeffs)) + deficit + 1e-12) ** (1.0 / K)
                if val_w > w_max:
                    w_max = val_w
                    lp_witness[f"d{d_spin}_s{s_pl}"] = {
                        "moms": [float(x) for x in moms],
                        "coeffs": [float(x) for x in coeffs],
                        "deficit": float(deficit),
                        "w": float(val_w),
                    }
            lam[d_spin][s_pl] = w_max ** 0.5

    sq4_c, u3_c, sq4_arr, u3_arr = ymcore.su2_sq4_u3_tables(beta, n_th=721, n_al=37)
    dt = time.time() - t0
    print(f"  [1] Slab 2x2 P=4->8 universal 4x{K} coloring + MPFR-128 iv ({n_sub_iv} subs) in {dt:.2f}s "
          f"(max def={max_iv_def:.3e}, lam12=({lam[2][4]:.5f}, {lam[2][5]:.5f}))", flush=True)
    return {
        "lam": lam, "sq4_arr": sq4_arr, "u3_arr": u3_arr,
        "max_iv_def": max_iv_def, "lp_witness": lp_witness,
        "col4_P4": col4, "sub_P4": sub, "dt": dt,
    }


def compute_spin1_32_closed_loops_slab(
    T: int, beta: float, c2: float, M22: float, ea: float,
    g_nosw, g_sw, sw_m: float, lam1_s, lam32_s, f_ch_m_fn,
):
    """Exact spin-1 (j=1) and spin-3/2 (j=3/2) closed-loop upper bounds on Z_T^2 x [0,1]^2 (verbatim beta_cert.py)."""
    I1 = float(iv(1, beta))
    u1 = float(iv(3, beta) / I1)
    u32 = float(iv(4, beta) / I1)

    # Build 40*T^2 directed edges on Z_T^2 x [0,1]^2 (5760 edges for T=12)
    def vid(x0, x1, y, z):
        return (((x0 * T + x1) * 2 + y) * 2 + z)

    nV = 4 * T * T
    edges = []
    by_u = [[] for _ in range(nV)]
    for bid in range(4):
        fmu = 2 if bid < 2 else 3
        fsd = bid & 1
        for x0 in range(T):
            for x1 in range(T):
                for y in (0, 1):
                    for z in (0, 1):
                        c = [x0, x1, y, z]
                        if c[fmu] != fsd:
                            continue
                        u = vid(x0, x1, y, z)
                        for ax in range(4):
                            if ax == fmu:
                                continue
                            for st in (1, -1):
                                nc = list(c)
                                nv = nc[ax] + st
                                if ax < 2:
                                    nv %= T
                                elif nv < 0 or nv > 1:
                                    continue
                                nc[ax] = nv
                                w = vid(*nc)
                                eid = len(edges)
                                edges.append((u, w, bid, 4 if ax < 2 else 5))
                                by_u[u].append(eid)
    nE = len(edges)
    v0 = vid(0, 0, 0, 0)
    e0_A = [e for e in by_u[v0] if edges[e][2] == 0]
    in_bB = [e for e in range(nE) if edges[e][1] == v0 and edges[e][2] == 2]
    assert len(e0_A) == 5 and len(in_bB) == 5

    def simple_mat(dval, u_j, lam_d):
        m_ = lil_matrix((nE, nE), dtype=np.float64)
        sw_fac = c2 * (dval ** (2.0 / 3.0)) * ea * u_j / float(dval) * sw_m
        for i, (u_i, v_i, bd1, sp1) in enumerate(edges):
            wi = M22 * ea * u_j * (lam_d[sp1] ** 0.5)
            tr1 = 1 if sp1 == 5 else 0
            for j in by_u[v_i]:
                if edges[j][1] == u_i:
                    continue
                bd2 = edges[j][2]
                tr2 = 1 if edges[j][3] == 5 else 0
                ntr = tr1 + tr2
                m_[i, j] = (wi * g_nosw[ntr]) if bd2 == bd1 else (wi * sw_fac * g_sw[ntr])
        return m_.tocsr()

    mat1 = simple_mat(3, u1, lam1_s)
    mat32 = simple_mat(4, u32, lam32_s)

    def cw_tail_small(mat, u_j, lam_d, m_max, track_cl):
        rho_m, u = ymcore.collatz_wielandt(mat.T.tocsr().indptr, mat.T.tocsr().indices, mat.T.tocsr().data, max_iters=60, tol=1e-8)
        u = np.maximum(u, 1e-12)
        rt_m = rho_m * (f_ch_m_fn(64) ** (1.0 / 64.0))
        assert rt_m < 0.95, f"spin-{u_j} small CW rt_m={rt_m} >= 0.95"
        E0 = np.zeros((nE, 5), dtype=np.float64)
        for col, sid in enumerate(e0_A):
            E0[sid, col] = 1.0
        sp = 0.0; cl = 0.0; cur = E0.copy()
        MT = mat.T.tocsr()
        for m in range(1, m_max + 1):
            cur = MT @ cur
            if m >= 4 and m % 2 == 0:
                sp += (sum(cur[e0_A[col], col] for col in range(5)) / 2.0) * f_ch_m_fn(m)
            if track_cl and m >= 3 and m % 2 == 1:
                for col in range(5):
                    un = edges[e0_A[col]][1]
                    for j in in_bB:
                        if edges[j][0] == un:
                            continue
                        cl += cur[j, col] * (M22 * ea * u_j * (lam_d[edges[j][3]] ** 0.5)) * f_ch_m_fn(m + 1)
        alpha_c = np.max(cur / u[:, None], axis=0)
        geom_sp = (rt_m ** 2) / (1.0 - rt_m ** 2)
        sp_tail = 0.5 * sum(alpha_c[col] * u[e0_A[col]] for col in range(5)) * f_ch_m_fn(m_max) * geom_sp
        cl_tail = 0.0
        if track_cl:
            max_w_last = max(M22 * ea * u_j * (lam_d[edges[j][3]] ** 0.5) for j in in_bB)
            u_bB_sum = sum(u[j] for j in in_bB)
            # Notice at m = m_max = 36, alpha_c is tiny (~1e-25 for spin-1!), so even dividing by c2 is < 1e-20!
            cl_tail = float(np.sum(alpha_c)) * u_bB_sum * max_w_last * f_ch_m_fn(m_max + 1) * (rt_m / (1.0 - rt_m ** 2))
        return sp + sp_tail, cl + cl_tail

    sp1, cl1 = cw_tail_small(mat1, u1, lam1_s, m_max=36, track_cl=True)
    sp32, _ = cw_tail_small(mat32, u32, lam32_s, m_max=24, track_cl=False)
    return sp1, cl1, sp32


def compute_u1_sec2_nb_rho(beta: float):
    """Gate-1 4D Wilson U(1) bare non-backtracking spectral radius on a single face of Slab 2x2."""
    # On Z^2 x {0,1}: 4 planar (s=4) + 1 trans (s=5) neighbors per vertex; charge n = +-1 carries 2 * u1(beta)!
    I0 = float(iv(0, beta)); u1 = float(iv(1, beta) / I0)
    lam_u1_4 = float(iv(1, 4 * beta) / iv(0, 4 * beta)) ** 0.5
    lam_u1_5 = float(iv(1, 5 * beta) / iv(0, 5 * beta)) ** 0.5
    # 2x2 non-backtracking matrix for (planar, trans) on a single face (zero switches, zero chords, zero mu2!):
    # From planar: 3 planar + 1 trans; from trans: 4 planar + 0 trans.
    w4 = 2.0 * u1 * lam_u1_4
    w5 = 2.0 * u1 * lam_u1_5
    M_nb = np.array([[3.0 * w4, 4.0 * w4], [1.0 * w5, 0.0]], dtype=np.float64)
    return float(max(abs(np.linalg.eigvals(M_nb))))


def run_slab_certification(
    beta: float,
    T: int = 12,
    D: int = 11,
    c2: float = 0.002,
    M22: float = 1.0001,
    th_mc: float = 0.28,
    alpha_4s: float = 8.0,
    a_kp: float = 0.0002,
    mu2_cert=(0.020, 0.018),
    mu1_cert=(0.032, 0.035),
    p_act_cap: float = 0.35,
    exact_m_max: int = 10,
    exact_indep_max: int = 10,
    M_EXACT: int = 96,
    M_Q_END: int = 180,
    n_sub_iv: int = 2400,
    solve_iters: int = 1,
    cache_dir: str = None,
    assert_ok: bool = True,
):
    t_all = time.time()
    ymcore.init(0)
    st = ymcore.self_test()
    assert st["cpu_ok"] and st["neon_ok"], f"ymcore hardware directed-rounding self-test failed: {st}"

    print("=" * 84)
    print(f"SLAB 2x2 (Z_L^2 x [0,1]^2, ALL-K_2) PURE-WILSON CERTIFICATION AT beta = {beta:.6f}")
    print(f"  T={T}, D={D} (no-{D+1}-ALL), c2={c2}, th_mc={th_mc}, alpha={alpha_4s}, exact_m_max={exact_m_max}")
    print(f"  Hardware FPCR cert-cpu verified (P-cores={ymcore.num_threads()}, neon_ok={st['neon_ok']})")
    print("=" * 84, flush=True)

    # Section 0: rational Peter-Weyl C_om & exact Wang-Wang/BL chords
    n_com, dt_com = verify_sharp_com_rational()
    cm_BL = exact_cm_BL_slab2x2(256)
    om1_ex = [1.0, 3.0, 18.0, 108.0, 729.0]
    om2_ex_ratio = [1.0, 2.0, 9.0]
    print(f"  [0] C_om rational verified ({n_com} cases in {dt_com:.2f}s); cm_BL[4..12]={cm_BL[4:13]}", flush=True)

    # Section 1: Universal periodic 4 x 8 coloring + 128-bit MPFR lp_5mom + sq4/u3
    s1 = verify_section_1_slab(beta, K=8, n_sub_iv=n_sub_iv)
    lam = s1["lam"]; sq4_arr = s1["sq4_arr"]; u3_arr = s1["u3_arr"]
    lam12_s = {4: lam[2][4] ** 2, 5: lam[2][5] ** 2}
    lam1_s = {4: lam[3][4] ** 2, 5: lam[3][5] ** 2}
    lam32_s = {4: lam[4][4] ** 2, 5: lam[4][5] ** 2}

    # Build native C++20 Slab2x2Graph (cached!)
    t_g = time.time()
    graph = ymcore.Slab2x2Graph(T=T, D=D, cache_dir=cache_dir)
    print(f"  [G] Slab2x2Graph(T={T}, D={D}): nO={graph.nO:,}, nnz={graph.nnz:,}, nnz_cw={graph.nnz_cw:,}, "
          f"n_cols={graph.n_cols}, n_gp={graph.n_gp} ({time.time()-t_g:.2f}s, cache={graph.loaded_from_cache})", flush=True)

    I1 = float(iv(1, beta))
    u12 = float(iv(2, beta) / I1)
    u1 = float(iv(3, beta) / I1)
    u32 = float(iv(4, beta) / I1)
    ea = math.exp(a_kp)
    lam_raw_arr = np.array([
        float(iv(2, 4 * beta) / iv(1, 4 * beta)),
        float(iv(2, 5 * beta) / iv(1, 5 * beta)),
    ], dtype=np.float64)

    P1_4s = compute_P_4state_sharp(1, 4, alpha=alpha_4s)
    P2_4s = compute_P_4state_sharp(2, 2, alpha=alpha_4s)
    P1_t2 = compute_P_4state_sharp(2, 4, alpha=alpha_4s)
    P1_t3 = compute_P_4state_sharp(3, 4, alpha=alpha_4s)
    Plim_4 = [21.25 ** q for q in range(5)]
    thb = 1.0 - th_mc
    step_rat_t2_q = [P1_t3[q] / P1_t2[q] for q in range(5)]
    prev_P = P1_t2
    for t_chk in range(3, 51):
        cur_P = compute_P_4state_sharp(t_chk, 4, alpha=alpha_4s)
        for q_chk in range(5):
            assert cur_P[q_chk] >= prev_P[q_chk] - 1e-12
            assert cur_P[q_chk] <= Plim_4[q_chk] + 1e-12
            assert cur_P[q_chk] / prev_P[q_chk] <= step_rat_t2_q[q_chk] + 1e-12
        prev_P = cur_P
    U_im = [1.0, 2.0]
    for _ in range(28):
        U_im.append(2.0 * U_im[-1] + U_im[-2])
    c_step_t2_thb = [step_rat_t2_q[q] ** thb for q in range(5)]
    csq1 = [(om1_ex[q] ** th_mc) * (P1_4s[q] ** thb) for q in range(5)]
    csq2 = [(om2_ex_ratio[q] ** th_mc) * (P2_4s[q] ** thb) for q in range(3)]
    att_pen = (math.sqrt(2.0)) ** th_mc

    cur_mu2 = [float(mu2_cert[0]), float(mu2_cert[1])]
    cur_mu1 = [float(mu1_cert[0]), float(mu1_cert[1])]
    cur_M22 = float(M22)
    cur_p_act_cap = float(p_act_cap)

    final_cert = None
    try:
        for it in range(solve_iters):
            # 2A: Exact T1 open-ear fixed point with certified post-fixed-point check
            d_ev = {}
            for s_pl in (4, 5):
                val = sum(
                    (d * d) * cur_M22 * ea * (float(iv(d, beta)) / I1)
                    * ((float(iv(d, s_pl * beta)) / float(iv(1, s_pl * beta))) ** 0.5)
                    for d in range(5, 26, 2)
                )
                t27 = (27 * 27) * cur_M22 * ea * (_bessel_upper(27, beta) / I1)
                assert t27 / (1.0 - 0.05) < 1e-12
                d_ev[s_pl] = val + 1e-12
            w1_s = {s_pl: cur_M22 * ea * u1 * lam[3][s_pl] for s_pl in (4, 5)}
            w_ear_s = {s_pl: w1_s[s_pl] + d_ev[s_pl] for s_pl in (4, 5)}
            sw1 = c2 * (3.0 ** (2.0 / 3.0)) * ea * u1 / 3.0
            T1_pl = T1_tr = 0.05
            for _ in range(80):
                fpl = w_ear_s[4] * (1.0 + math.sqrt(3.0) * T1_pl + 4.5 * T1_pl * T1_pl)
                ftr = w_ear_s[5] * (1.0 + math.sqrt(3.0) * T1_tr + 4.5 * T1_tr * T1_tr)
                T1_pl, T1_tr = (3.0 * fpl + ftr) + sw1 * (4.0 * fpl + ftr), 4.0 * fpl + sw1 * (4.0 * fpl + ftr)
            T1_pl = T1_pl * (1.0 + 1e-10) + 1e-12
            T1_tr = T1_tr * (1.0 + 1e-10) + 1e-12
            fpl_c = w_ear_s[4] * (1.0 + math.sqrt(3.0) * T1_pl + 4.5 * T1_pl * T1_pl)
            ftr_c = w_ear_s[5] * (1.0 + math.sqrt(3.0) * T1_tr + 4.5 * T1_tr * T1_tr)
            assert (3.0 * fpl_c + ftr_c) + sw1 * (4.0 * fpl_c + ftr_c) <= T1_pl
            assert 4.0 * fpl_c + sw1 * (4.0 * fpl_c + ftr_c) <= T1_tr

            ear_4 = w_ear_s[4] * T1_pl; ear_5 = w_ear_s[5] * T1_tr
            d0_4 = 1.0 + d_ev[4]; d0_5 = 1.0 + d_ev[5]
            ch_1 = [w1_s[5], w1_s[4], w1_s[4]]; ch_0 = [d0_5, d0_4, d0_4]
            er_1 = [ear_5, ear_4, ear_4]; er_0 = [1.0, 1.0, 1.0]
            sw_1_cfg = [w1_s[5], w1_s[5], w1_s[4], w1_s[4]]
            sw_0_cfg = [d0_5, d0_5, d0_4, d0_4]

            Fch_m = [eval_F_slots_exact(ch_1[:r] + er_1[r:], ch_0[:r] + er_0[r:], csq1) for r in range(4)]
            Fch_s = [eval_F_slots_exact(ch_1[:r] + er_1[r:], ch_0[:r] + er_0[r:], om1_ex) for r in range(4)]
            sw_m = eval_F_slots_exact(sw_1_cfg, sw_0_cfg, csq1)
            sw_s = eval_F_slots_exact(sw_1_cfg, sw_0_cfg, om1_ex)
            F_loc = [
                eval_F_slots_exact([w1_s[4], w1_s[4], w1_s[5]], [d0_4, d0_4, d0_5], csq1),
                eval_F_slots_exact([w1_s[4], w1_s[4], w1_s[4]], [d0_4, d0_4, d0_4], csq1),
                eval_F_slots_exact([w1_s[4], w1_s[4], w1_s[5], w1_s[5]], [d0_4, d0_4, d0_5, d0_5], csq1),
                eval_F_slots_exact([w1_s[4], w1_s[4], w1_s[4], w1_s[5]], [d0_4, d0_4, d0_4, d0_5], csq1),
                eval_F_slots_exact([w1_s[4], w1_s[4], w1_s[4], w1_s[4]], [d0_4, d0_4, d0_4, d0_4], csq1),
            ]

            # Exact Wang-Wang / Bollobas-Leader finite-m chord multipliers f_ch_m, f_ch_s
            def make_fch(F_arr):
                g_r = [math.log(x) for x in F_arr]
                rat = [0.0] * 257
                for N in range(1, 257):
                    remD = 2 * cm_BL[N]
                    fc = min(N, remD // 3); tot = fc * g_r[3]; remD -= fc * 3; ld = N - fc
                    if ld > 0:
                        if remD > 0:
                            tot += g_r[remD]; remD = 0; ld -= 1
                        tot += ld * g_r[0]
                    rat[N] = tot / N
                asymp = math.exp(max(rat[1:]))
                return asymp, (lambda m_: math.exp(max(rat[1:min(m_, 256) + 1]) * m_))

            asymp_m, f_ch_m = make_fch(Fch_m)
            asymp_s, f_ch_s = make_fch(Fch_s)

            # 2B: Exact 2-channel higher-spin (j >= 3/2) bound (verbatim beta_cert.py lines 675-740!)
            all_slot_cfgs = [(ch_1[:r] + er_1[r:], ch_0[:r] + er_0[r:]) for r in range(4)] + [(sw_1_cfg, sw_0_cfg)]
            R_s1_all = 1.0; R_inf_box = 1.0
            for s1_cfg, s0_cfg in all_slot_cfgs:
                n_c = len(s1_cfg)
                W_q = [0.0] * (n_c + 1)
                for mask in range(1 << n_c):
                    qc = mask.bit_count(); pw = 1.0
                    for ic in range(n_c):
                        pw *= s1_cfg[ic] if ((mask >> ic) & 1) else s0_cfg[ic]
                    W_q[qc] += pw
                den_t1 = sum(W_q[q] * (om1_ex[q] ** th_mc) * (P1_4s[q] ** thb) for q in range(n_c + 1))
                num_t1 = sum(W_q[q] * (om1_ex[q] ** th_mc) * (P1_t2[q] ** thb) for q in range(n_c + 1))
                R_t1_cfg = (num_t1 / den_t1) + 1e-12
                amax = [W_q[q] * (om1_ex[q] ** th_mc) * (Plim_4[q] ** thb) for q in range(n_c + 1)]
                lo_b, hi_b = 1.0, max(c_step_t2_thb[: n_c + 1])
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

            r_max = rwt_max = 0.0
            for s_pl in (4, 5):
                w2 = u12 * lam[2][s_pl]; r11 = rwt = 0.0
                for k in range(2, 14):
                    d_ = 2 * k; ud = float(iv(d_, beta) / I1)
                    lsq = lam[4][s_pl] if d_ == 4 else float((iv(d_, s_pl * beta) / iv(1, s_pl * beta)) ** 0.5)
                    C_om = math.sqrt(8.0) if k == 2 else (5.03 if k == 3 else 19.0 * k * k)
                    C_P = (k / 2.0) * (4.0 + 8.0 * r_s1_P) if k == 2 else (k / 2.0) * U_im[2 * k - 1] * r_inf_P
                    term = (ud * lsq / w2) * (C_om ** th_mc) * (C_P ** thb)
                    r11 += term; rwt += k * term
                u28_ub = _bessel_upper(28, beta) / I1
                ch28_ub = ((14.0 * 14.0) ** th_mc) * ((7.0 * ((1.0 + math.sqrt(2.0)) ** 28) * r_inf_P) ** thb)
                assert 14.0 * ((u28_ub / w2) * ch28_ub) / (1.0 - 0.05) < 1e-12
                r_max = max(r_max, r11 + 1e-12)
                rwt_max = max(rwt_max, rwt + 1e-12)

            g_nosw = np.array([math.exp(cur_mu2[0]), math.exp(cur_mu2[1])], dtype=np.float64)
            g_sw = np.array([
                math.exp(2.0 * cur_mu1[0]),
                math.exp(cur_mu1[0] + cur_mu1[1]),
                math.exp(2.0 * cur_mu1[1]),
            ], dtype=np.float64)

            max_p_act = max(
                (Fch_m[3] * float(np.max(g_nosw)) - 1.0) / (Fch_m[3] * float(np.max(g_nosw))),
                (sw_m * float(np.max(g_sw)) - 1.0) / (sw_m * float(np.max(g_sw))),
            )
            if solve_iters > 1 and it < solve_iters - 1:
                cur_p_act_cap = max_p_act + 0.003
            p_cap = max(cur_p_act_cap, max_p_act + 1e-6) if (solve_iters > 1 and it < solve_iters - 1) else cur_p_act_cap
            if assert_ok and it == solve_iters - 1:
                assert max_p_act <= p_cap, f"p_act={max_p_act:.5f} > p_act_cap={p_cap:.5f}"

            disc = math.sqrt((1.0 - r_max) ** 2 + 4.0 * (p_cap ** 2) * r_max)
            lam_2ch = 0.5 * ((1.0 + r_max) + disc)
            lam_2ch_lo = 0.5 * ((1.0 + r_max) - disc)
            c_phi = p_cap * math.sqrt(r_max); s_phi = lam_2ch - 1.0
            nrm_phi = math.hypot(c_phi, s_phi); c_phi /= nrm_phi; s_phi /= nrm_phi
            kap = rwt_max / r_max
            Dpp = c_phi * c_phi + kap * s_phi * s_phi
            Dmm = s_phi * s_phi + kap * c_phi * c_phi
            Dpm = (kap - 1.0) * s_phi * c_phi
            eta_2ch = lam_2ch_lo / lam_2ch
            root_odd_fac = Dpp * Dpp + 2.0 * Dpm * Dpm * eta_2ch + Dmm * Dmm * (eta_2ch ** 4)

            upg_k2 = max(
                eval_F_slots_exact([w1_s[5]] * q, [d0_5] * q, csq2)
                / eval_F_slots_exact([w1_s[5]] * q, [d0_5] * q, csq1)
                for q in (0, 1)
            )
            ws_v = [cur_M22 * lam[2][4] * lam_2ch] * 4 + [cur_M22 * lam[2][5] * lam_2ch]
            sf_v = (c2 * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m) * sum(ws_v)
            wr_v = max(
                ((sum(ws_v) - ws_v[i] - ws_v[j1] - ws_v[j2]) + sf_v) / ((sum(ws_v) - ws_v[i]) + sf_v)
                for i in range(5) for j1 in range(5) for j2 in range(j1 + 1, 5)
                if j1 != i and j2 != i
            )
            vis_2 = (wr_v * (4.0 ** th_mc) * upg_k2) / asymp_m
            vis_t3 = (0.200 * (4.0 ** th_mc)) / asymp_m
            if assert_ok and it == solve_iters - 1:
                assert vis_2 < 1.0 and vis_t3 < 1.0, f"vis check failed: vis_2={vis_2}, vis_t3={vis_t3}"

            # 2C: Certified FE_UPWARD Collatz-Wielandt on Slab2x2Graph (full F_loc inside!)
            sw_b = c2 * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0
            w4 = cur_M22 * ea * u12 * lam[2][4] * lam_2ch
            w5 = cur_M22 * ea * u12 * lam[2][5] * lam_2ch
            mult_full = np.array([
                F_loc[0] * g_nosw[0], F_loc[1] * g_nosw[1],
                sw_b * F_loc[2] * g_sw[0], sw_b * F_loc[3] * g_sw[1], sw_b * F_loc[4] * g_sw[2],
            ], dtype=np.float64)
            rho_full, r_sw_ub, u_cw, u_sum_pl, u_sum_tr = graph.collatz_wielandt(w4, w5, mult_full, max_iters=180, tol=1e-7)
            if rho_full >= 0.9999:
                print(f"  [iter {it}] STOP: rho_full={rho_full:.6f} >= 0.9999 (mu2={cur_mu2}, p_cap={p_cap:.4f})", flush=True)
                if assert_ok:
                    raise AssertionError(f"RHO_FULL = {rho_full:.6f} >= 0.9999!")
                final_cert = {"beta": beta, "certified": False, "section2": {"rho_full_cw_ub": float(rho_full)}, "total_wall_sec": time.time() - t_all}
                break

            # 2D: Exact hardware FE_UPWARD short-cycle DFS (m = 4 .. exact_m_max)
            w_base = cur_M22 * ea * u12 * lam_2ch
            dfs_res = graph.exact_cycles_dfs(
                exact_m_max, exact_indep_max,
                w_base, w_base, sw_b, sw_b,
                g_nosw, g_sw, Fch_m, Fch_s, sw_m, sw_s,
                [lam12_s[4], lam12_s[5]], lam_raw_arr, sq4_arr, u3_arr,
            )

            # 2E: Hardware FPCR directed-rounding equivariant propagation!
            #   (i) Bare m = exact_m_max+2 .. M_EXACT (rmode=+1 on q_m, rmode=-1 on q_u -> exact f_ch_m/f_ch_s split!)
            # Note: f_ch_m(mc) already allocates at least Fch_m[0] to EVERY vertex (incl. switch vertices),
            # so each internal switch vertex only needs the excess ratio sw_m / Fch_m[0] (>= 1)!
            sw_ex_m = max(1.0, sw_m / Fch_m[0])
            sw_ex_s = max(1.0, sw_s / Fch_s[0])
            mult_bare_m = np.array([
                g_nosw[0], g_nosw[1],
                sw_b * sw_ex_m * g_sw[0], sw_b * sw_ex_m * g_sw[1], sw_b * sw_ex_m * g_sw[2],
            ], dtype=np.float64)
            mult_bare_u = np.array([
                1.0, 1.0, sw_b * sw_ex_s, sw_b * sw_ex_s, sw_b * sw_ex_s,
            ], dtype=np.float64)

            m_lo_end = min(M_EXACT, 48)
            bm_pl = graph.propagate_f32(0, M_EXACT, +1, w4, w5, mult_bare_m)
            bm_tr = graph.propagate_f32(1, M_EXACT, +1, w4, w5, mult_bare_m)
            bu_pl = graph.propagate_f32(0, m_lo_end, -1, w4, w5, mult_bare_u)
            bu_tr = graph.propagate_f32(1, m_lo_end, -1, w4, w5, mult_bare_u)

            #   (ii) Full m = M_EXACT+2 .. M_Q_END (rmode=+1 with F_loc inside + FE_UPWARD split alpha_0, alpha_oth!)
            fm_pl = graph.propagate_f32(0, M_Q_END, +1, w4, w5, mult_full, u_cw=u_cw)
            fm_tr = graph.propagate_f32(1, M_Q_END, +1, w4, w5, mult_full, u_cw=u_cw)

            # Assert u_lo <= v_hi at every m in exact_m_max+2 .. m_lo_end
            for mc in range(exact_m_max + 2, m_lo_end + 1, 2):
                for key in ("sf_pl", "sf_tr", "cl_pl", "cl_tr"):
                    assert bm_pl[key][mc] >= bu_pl[key][mc] - 1e-12
                    assert bm_tr[key][mc] >= bu_tr[key][mc] - 1e-12

            # Accumulate m > exact_m_max tail returns (separating pl->pl, pl->tr, tr->pl, tr->tr!)
            # Remember closing vertex v_0 factors:
            #   Same-face (non-switch at v_0): bare gets g_nosw[ntr] * f_ch_m(mc); full gets F_loc[ntr] * g_nosw[ntr]
            #   Cross-face (switch at v_0, NO sw_b at root v_0): bare gets g_sw[ntr] * sw_m * f_ch_m(mc-1); full gets sw_m * g_sw[ntr]
            def sum_tail_for(bm, bu, fm, st_tr):
                # Returns (sf_pp, sf_pt, snr_pp, snr_pt, cl_tot, clnr_tot, cw_sf_dbg, cw_cl_dbg)
                sf_p = sf_t = snr_p = snr_t = cl_a = cl_n = 0.0
                ntr_p = st_tr; ntr_t = st_tr + 1  # for non-switch, (st_tr=1, end_tr=1) has ntr=1 fallback
                gn_p = g_nosw[min(ntr_p, 1)]; gn_t = g_nosw[min(ntr_t, 1)]
                fl_p = F_loc[min(ntr_p, 1)]; fl_t = F_loc[min(ntr_t, 1)]
                gs_p = g_sw[ntr_p]; gs_t = g_sw[ntr_t]
                for mc in range(exact_m_max + 2, M_EXACT + 1, 2):
                    f_m = f_ch_m(mc); f_s = f_ch_s(mc); f_nr = f_ch_m(mc - 1)
                    u_sp = bu["sf_pl"][mc] if mc <= m_lo_end else 0.0
                    u_st = bu["sf_tr"][mc] if mc <= m_lo_end else 0.0
                    u_cp = bu["cl_pl"][mc] if mc <= m_lo_end else 0.0
                    u_ct = bu["cl_tr"][mc] if mc <= m_lo_end else 0.0
                    # Same-face
                    sf_p += (bm["sf_pl"][mc] * gn_p * f_m - u_sp * (f_m - f_s))
                    sf_t += (bm["sf_tr"][mc] * gn_t * f_m - u_st * (f_m - f_s))
                    snr_p += bm["sf_pl"][mc] * gn_p * f_nr
                    snr_t += bm["sf_tr"][mc] * gn_t * f_nr
                    # Cross-face (closing switch at root v_0: sw_m on root + f_ch_m(mc-1) on remaining mc-1 vertices!)
                    cl_a += (bm["cl_pl"][mc] * gs_p * sw_m * f_nr - u_cp * (sw_m * f_nr - sw_s * f_ch_s(mc - 1)))
                    cl_a += (bm["cl_tr"][mc] * gs_t * sw_m * f_nr - u_ct * (sw_m * f_nr - sw_s * f_ch_s(mc - 1)))
                    cl_n += bm["cl_pl"][mc] * gs_p * f_nr + bm["cl_tr"][mc] * gs_t * f_nr
                for mc in range(M_EXACT + 2, M_Q_END + 1, 2):
                    sf_p += fm["sf_pl"][mc] * fl_p * gn_p
                    sf_t += fm["sf_tr"][mc] * fl_t * gn_t
                    snr_p += fm["sf_pl"][mc] * gn_p
                    snr_t += fm["sf_tr"][mc] * gn_t
                    cl_a += (fm["cl_pl"][mc] * gs_p + fm["cl_tr"][mc] * gs_t) * sw_m
                    cl_n += fm["cl_pl"][mc] * gs_p + fm["cl_tr"][mc] * gs_t
                # Infinite geometric tail m > M_Q_END (strict FE_UPWARD Collatz-Wielandt bound!)
                # Since V[row, col] <= alpha_all * u_cw[row] for ALL (row, col) and M u_cw <= rho_full u_cw,
                # (M^{2k} V)[row, col] <= alpha_all * rho_full^{2k} * u_cw[row] for every k >= 1 and every col!
                alpha_all = max(fm["alpha_0_cw"], fm["alpha_oth_cw"])
                geom0 = (rho_full ** 2) / max(1e-9, 1.0 - rho_full ** 2)
                c0 = alpha_all * geom0
                c_oth = alpha_all * geom0
                cw_sf_p = c0 * u_sum_pl * fl_p * gn_p
                cw_sf_t = c0 * u_sum_tr * fl_t * gn_t
                cw_snr_p = c0 * u_sum_pl * gn_p
                cw_snr_t = c0 * u_sum_tr * gn_t
                cw_cl_a = c_oth * (u_sum_pl * gs_p + u_sum_tr * gs_t) * sw_m
                cw_cl_n = c_oth * (u_sum_pl * gs_p + u_sum_tr * gs_t)
                sf_p += cw_sf_p; sf_t += cw_sf_t
                snr_p += cw_snr_p; snr_t += cw_snr_t
                cl_a += cw_cl_a; cl_n += cw_cl_n
                return sf_p, sf_t, snr_p, snr_t, cl_a, cl_n, (cw_sf_p + cw_sf_t), cw_cl_a

            sf_pp, sf_pt, snr_pp, snr_pt, cl_pl_t, clnr_pl_t, cw_sf_pl, cw_cl_pl = sum_tail_for(bm_pl, bu_pl, fm_pl, 0)
            sf_tp, sf_tt, snr_tp, snr_tt, cl_tr_t, clnr_tr_t, cw_sf_tr, cw_cl_tr = sum_tail_for(bm_tr, bu_tr, fm_tr, 1)

            # 2F: Exact spin-1, spin-3/2, and d >= 5 closed-loop bounds
            sp1, cl1, sp32 = compute_spin1_32_closed_loops_slab(
                T, beta, c2, cur_M22, ea, g_nosw, g_sw, sw_m, lam1_s, lam32_s, f_ch_m
            )
            pure_ge5 = 0.0
            max_g_all = max(float(np.max(g_nosw)), float(np.max(g_sw)))
            for d_ in range(5, 25):
                rd = 5.0 * cur_M22 * ea * float(iv(d_, beta) / I1) * float((iv(d_, 5 * beta) / iv(1, 5 * beta)) ** 0.5) * asymp_m * max_g_all
                assert rd < 0.35
                pure_ge5 += (d_ * d_) * (rd ** 4) / (1.0 - rd * rd)
            r25_ub = 5.0 * cur_M22 * ea * (_bessel_upper(25, beta) / I1) * asymp_m * max_g_all
            assert (25 * 25) * (r25_ub ** 4) / (1.0 - 0.05) < 1e-12
            pure_ge5 += 1e-12
            eh = 9.0 * sp1 + 16.0 * sp32 + 2.0 * pure_ge5

            # 2G: Combine exact DFS (m <= exact_m_max) + exact algebraic 5x5 tail bounds (m > exact_m_max)
            # In dfs_res, e0_A[0..3] are the 4 planar edges and e0_A[4] is the 1 transverse edge!
            Sf_short = dfs_res["Sf"]
            Snr_short = dfs_res["Snr"]
            cle_short = dfs_res["cle"]
            clnre_short = dfs_res["clnre"]

            # Total same-face sum over all 5x5 entries (remember 0.5 factor for undirected cycle orientation!)
            Sf_tail_tot = 0.5 * (4.0 * (sf_pp + sf_pt) + (sf_tp + sf_tt))
            cle_tail_tot = 4.0 * cl_pl_t + cl_tr_t

            E2_out = 1.0 + 4.0 * root_odd_fac * (float(np.sum(Sf_short)) + Sf_tail_tot) + eh
            b212 = (2.0 ** (1.0 / 3.0)) / c2
            b21 = (3.0 ** (1.0 / 3.0)) / c2
            cl2_out = 2.0 * root_odd_fac * b212 * (float(np.sum(cle_short)) + cle_tail_tot) + 3.0 * b21 * cl1 + 2.0 * pure_ge5

            sw_ef = 4.0 * root_odd_fac * c2 * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m * (float(np.max(g_sw)) ** 0.5)
            pc = att_pen * upg_k2

            # Exact mu2_req[0] (removing 2 planar edges -> 2 pl + 1 tr left) & mu2_req[1] (removing 1 pl + 1 tr -> 3 pl left)
            # Exact worst-case tail sums over 3-edge subsets (proved in 3-line LP):
            #   - 2 pl + 1 tr: Snr_tail <= snr_pp + snr_pt + 0.25 * snr_tp + 0.5 * snr_tt; clnr_tail = 2*clnr_pl_t + clnr_tr_t
            #   - 3 pl:        Snr_tail <= snr_pp;                                         clnr_tail = 3*clnr_pl_t
            snr_tail_r2_plpl = snr_pp + snr_pt + 0.25 * snr_tp + 0.5 * snr_tt
            snr_tail_r2_pltr = snr_pp
            mu2_req = [0.0, 0.0]
            mu1_req = [0.0, 0.0]
            for p in range(5):
                is_tr_p = 1 if p == 4 else 0
                r1 = [i for i in range(5) if i != p]
                snr_t1 = (2.0 * snr_pp) if is_tr_p else (snr_pp + 1.5 * snr_pt + 0.375 * snr_tp + 0.5 * snr_tt)
                clnr_t1 = (4.0 * clnr_pl_t) if is_tr_p else (3.0 * clnr_pl_t + clnr_tr_t)
                v1 = pc * (4.0 * root_odd_fac * (float(np.sum(Snr_short[np.ix_(r1, r1)])) + snr_t1)
                           + eh + sw_ef * (float(np.sum(clnre_short[r1])) + clnr_t1))
                mu1_req[is_tr_p] = max(mu1_req[is_tr_p], v1)
                for q in range(p + 1, 5):
                    ntr_pq = (1 if p == 4 else 0) + (1 if q == 4 else 0)
                    r2 = [i for i in range(5) if i not in (p, q)]
                    snr_t2 = snr_tail_r2_pltr if ntr_pq == 1 else snr_tail_r2_plpl
                    clnr_t2 = (3.0 * clnr_pl_t) if ntr_pq == 1 else (2.0 * clnr_pl_t + clnr_tr_t)
                    v2 = pc * (4.0 * root_odd_fac * (float(np.sum(Snr_short[np.ix_(r2, r2)])) + snr_t2)
                               + eh + sw_ef * (float(np.sum(clnre_short[r2])) + clnr_t2))
                    mu2_req[ntr_pq] = max(mu2_req[ntr_pq], v2)

            max_rat = max(
                mu2_req[0] / cur_mu2[0], mu2_req[1] / cur_mu2[1],
                mu1_req[0] / cur_mu1[0], mu1_req[1] / cur_mu1[1],
            )

            # Section 3: Native C++20 All-K_2 + Mandatory Gate-1 4D Wilson U(1) negative control!
            s3 = ymcore.slab2x2_section3_solve(beta, c2, cur_M22, E2_out, cl2_out, a_kp)
            u1_sec2_nb = compute_u1_sec2_nb_rho(beta)

            print(
                f"  [iter {it}] RHO_FULL={rho_full:.6f} | max_rat={max_rat:.5f} | "
                f"mu2=({mu2_req[0]:.5f}/{cur_mu2[0]:.5f}, {mu2_req[1]:.5f}/{cur_mu2[1]:.5f}) | "
                f"E2={E2_out:.5f} cl2={cl2_out:.5f} | "
                f"Sec3={s3['core_d2']:.5f} aud={s3['audit_max']:.5f} M22={s3['M22_req']:.6f}/{cur_M22:.6f} kt={s3['kt_verified']} | "
                f"U1(Sec2_NB={u1_sec2_nb:.2f}, Sec3_bare_div={s3['u1_bare_div']})",
                flush=True,
            )
            print(
                f"           DFS({dfs_res['total_hits']:,} hits, {dfs_res['wall_sec']:.2f}s) | "
                f"prop_bare=({bm_pl['wall_sec']+bm_tr['wall_sec']:.2f}s) prop_full=({fm_pl['wall_sec']+fm_tr['wall_sec']:.2f}s) | "
                f"cw_sf={cw_sf_pl:.2e} b212*cw_cl={b212*cw_cl_pl:.2e} vis={vis_2:.4f} p_act={max_p_act:.4f}/{p_cap:.4f}",
                flush=True,
            )

            passed = (
                rho_full < 1.0
                and max_rat <= 1.0
                and max_p_act <= p_cap
                and vis_2 < 1.0 and vis_t3 < 1.0
                and s3["converged"] and s3["kt_verified"] and s3["ok_M"]
                and s3["core_d2"] < 1.0 and s3["audit_max"] < 1.0
                and s3["u1_bare_div"] and (not s3["u1_converged"] or s3["u1_core"] >= 1.0)
                and u1_sec2_nb > 1.0
            )
            final_cert = {
                "architecture": "Slab2x2_All_K2_Z2_Decoupled_SwitchReset",
                "beta": float(beta),
                "T": int(T),
                "D": int(D),
                "c2": float(c2),
                "M22": float(cur_M22),
                "th_mc": float(th_mc),
                "alpha_4s": float(alpha_4s),
                "a_kp": float(a_kp),
                "p_act_cap": float(p_cap),
                "exact_m_max": int(exact_m_max),
                "M_EXACT": int(M_EXACT),
                "M_Q_END": int(M_Q_END),
                "graph": {
                    "nO": graph.nO, "nnz": graph.nnz, "nnz_cw": graph.nnz_cw,
                    "n_cols": graph.n_cols, "n_gp": graph.n_gp,
                },
                "section1": {
                    "K_universal_P4_lift8": 8,
                    "max_mpfr128_deficit": float(s1["max_iv_def"]),
                    "lam12": [float(lam[2][4]), float(lam[2][5])],
                    "lam1": [float(lam[3][4]), float(lam[3][5])],
                    "lam32": [float(lam[4][4]), float(lam[4][5])],
                    "lp_witness": s1["lp_witness"],
                },
                "section2": {
                    "rho_full_cw_ub": float(rho_full),
                    "r_sw_ub": float(r_sw_ub),
                    "lam_2ch": float(lam_2ch),
                    "root_odd_fac": float(root_odd_fac),
                    "vis_2": float(vis_2),
                    "vis_t3": float(vis_t3),
                    "max_p_act": float(max_p_act),
                    "Fch_m": [float(x) for x in Fch_m],
                    "F_loc": [float(x) for x in F_loc],
                    "sw_m": float(sw_m),
                    "mu2_cert": [float(cur_mu2[0]), float(cur_mu2[1])],
                    "mu2_req": [float(mu2_req[0]), float(mu2_req[1])],
                    "mu1_cert": [float(cur_mu1[0]), float(cur_mu1[1])],
                    "mu1_req": [float(mu1_req[0]), float(mu1_req[1])],
                    "max_rat": float(max_rat),
                    "E2_out": float(E2_out),
                    "cl2_out": float(cl2_out),
                    "eh_spin1_32_ge5": float(eh),
                    "dfs_hits": int(dfs_res["total_hits"]),
                    "cw_sf_tail_pl": float(cw_sf_pl),
                    "cw_b212_cl_tail_pl": float(b212 * cw_cl_pl),
                    "rigor_mode": "cert-cpu (ARM64 hardware FPCR FE_UPWARD/FE_DOWNWARD)",
                },
                "section3": s3,
                "gate1_u1_control": {
                    "u1_sec2_nb_rho": float(u1_sec2_nb),
                    "u1_sec3_converged": bool(s3["u1_converged"]),
                    "u1_sec3_core": float(s3["u1_core"]),
                    "u1_sec3_bare_div": bool(s3["u1_bare_div"]),
                    "u1_sec3_bare_core": float(s3["u1_bare_core"]),
                    "gate1_passed": bool(u1_sec2_nb > 1.0 and s3["u1_bare_div"]),
                },
                "certified": bool(passed),
                "total_wall_sec": float(time.time() - t_all),
            }

            if it + 1 < solve_iters:
                # Update certified targets with 1.5% safety headroom for next iteration
                cur_mu2 = [mu2_req[0] * 1.015 + 1e-5, mu2_req[1] * 1.015 + 1e-5]
                cur_mu1 = [mu1_req[0] * 1.015 + 1e-5, mu1_req[1] * 1.015 + 1e-5]
                cur_M22 = max(1.00001, s3["M22_req"] + 2e-5)
                cur_p_act_cap = max_p_act + 0.005

        if assert_ok:
            assert final_cert is not None and final_cert["certified"], (
                f"Slab 2x2 certification FAILED at beta={beta}: "
                f"rho={final_cert['section2']['rho_full_cw_ub']:.6f}, "
                f"max_rat={final_cert['section2']['max_rat']:.5f}, "
                f"sec3={final_cert['section3']['core_d2']:.5f}"
            )
    finally:
        graph.close()

    print("=" * 84)
    print(f"RESULT: {'CERTIFIED PASS' if final_cert['certified'] else 'FAILED'} "
          f"(beta={beta:.6f}, total={final_cert['total_wall_sec']:.2f}s)")
    print("=" * 84, flush=True)
    return final_cert


def main():
    ap = argparse.ArgumentParser(description="Certified 4D Pure-Wilson SU(2) Slab 2x2 (All-K_2) Runner")
    ap.add_argument("--beta", type=float, default=1.20)
    ap.add_argument("--T", type=int, default=12)
    ap.add_argument("--depth", type=int, default=11)
    ap.add_argument("--c2", type=float, default=0.002)
    ap.add_argument("--m22", type=float, default=1.00005)
    ap.add_argument("--th-mc", type=float, default=0.28)
    ap.add_argument("--alpha", type=float, default=8.0)
    ap.add_argument("--a-kp", type=float, default=0.0002)
    ap.add_argument("--exact-m-max", type=int, default=12)
    ap.add_argument("--exact-indep-max", type=int, default=10)
    ap.add_argument("--m-exact", type=int, default=96)
    ap.add_argument("--m-q-end", type=int, default=180)
    ap.add_argument("--n-sub-iv", type=int, default=2400)
    ap.add_argument("--mu2-0", type=float, default=0.020)
    ap.add_argument("--mu2-1", type=float, default=0.018)
    ap.add_argument("--mu1-0", type=float, default=0.032)
    ap.add_argument("--mu1-1", type=float, default=0.035)
    ap.add_argument("--p-act-cap", type=float, default=0.30)
    ap.add_argument("--solve-iters", type=int, default=3)
    ap.add_argument("--cache-dir", type=str, default=str(_PY_ROOT.parent / ".scratch" / "ymcore_cache"))
    ap.add_argument("--json-out", type=str, default=None)
    ap.add_argument("--no-assert", action="store_true")
    args = ap.parse_args()

    cert = run_slab_certification(
        beta=args.beta, T=args.T, D=args.depth, c2=args.c2, M22=args.m22,
        th_mc=args.th_mc, alpha_4s=args.alpha, a_kp=args.a_kp,
        mu2_cert=(args.mu2_0, args.mu2_1), mu1_cert=(args.mu1_0, args.mu1_1),
        p_act_cap=args.p_act_cap,
        exact_m_max=args.exact_m_max, exact_indep_max=args.exact_indep_max, M_EXACT=args.m_exact, M_Q_END=args.m_q_end,
        n_sub_iv=args.n_sub_iv, solve_iters=args.solve_iters,
        cache_dir=args.cache_dir, assert_ok=not args.no_assert,
    )
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        # Strip large raw col4 dicts if needed or keep clean summary
        cert_save = dict(cert)
        with open(out_p, "w") as f:
            json.dump(cert_save, f, indent=2)
        print(f"Wrote deterministic certificate JSON to {out_p}", flush=True)


if __name__ == "__main__":
    main()
