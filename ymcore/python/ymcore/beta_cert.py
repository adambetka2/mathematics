#!/usr/bin/env python3
"""
High-speed certified 4D Wilson SU(2) vs U(1) contraction certifier powered by ymcore.

Generalizes results/su2-u1-separation-102/{audit_certificate.py, push_l4.py} onto
the reusable ymcore C++20/NEON/Metal/MPFR/GMP foundation:
  - Section 0: Q_3-free boundary geometry, exact Peter-Weyl norms, peeling, BL DP
  - Section 1: K=7 Holder decoupling with multithreaded 128-bit MPFR interval LP
               certification & native C++20 SU(2) quadrature
  - Section 2: B_4 no-8-ALL orbit graph (cached + BFS-reordered + N_0-coset blocked),
               parallel hardware FE_UPWARD Collatz-Wielandt, Metal GPU / CPU NEON
               directed-rounding 192-col propagation, NEON f64 tail, native bitmask DFS
  - Section 3: Native C++20 exact GMP rational Wigner 6j^2, DMAX_V=13 exact K_4 std,
               Knaster-Tarski 12-component verification, CORE 5 & AUDIT 37
  - Section 4: Native C++20 Gate-1 4D U(1) DFT & Haar-matched Abelianized SU(2) controls
"""

import argparse
import json
import math
import os
import pathlib
import random
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, lil_matrix
from scipy.special import iv

_ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_ROOT / "python"))
import ymcore
from ymcore.lean_cert import enforce_gate1_controls, export_lean_certificate


def compute_P_4state_sharp(t, qmax, alpha=8.0):
    """Sharp Cauchy-Schwarz S^3 peeling factorization (universal over all s_u, s_v >= 0).
    Replaces loose R_full, R_1ns, R_2ns with exact CS factors:
      R_full^CS(s) = 12 * (mu(s)^2 + (1/3)*(1 - mu(s))^2), mu(s) = (2s+1)/(2(s+2))
      R_1ns^*(s) = R_2ns^*(s) = 12 * (s / (s+2))^2.
    Cuts P_4state(t=1) by 46%..66% and asymp_m from 1.12073 -> 1.08469.
    """
    def cS3(s): return 1.0 / ((2.0 ** s) * math.factorial(s + 1))
    def C_exact(t_, q_, k_): return sum(math.comb(k_, j) * ((-0.25) ** j) * cS3(t_ + q_ - j) for j in range(k_ + 1))
    def R_full(s):
        mu = (2.0 * s + 1.0) / (2.0 * (s + 2.0))
        return 12.0 * (mu * mu + (1.0 / 3.0) * (1.0 - mu) * (1.0 - mu))
    def R_ns(s):
        x = float(s) / (s + 2.0)
        return 12.0 * x * x
    def F_ns(t_, r_, k3_):
        if r_ == 0: return 1.0
        if k3_ == 0:
            if r_ == 1: return R_ns(t_)
            return math.prod(R_full(t_ + j) for j in range(r_ - 1)) * R_ns(t_ + r_ - 1)
        return math.prod(R_full(t_ + j) for j in range(r_))
    a2 = alpha * alpha; b2 = (12.0 / alpha) ** 2
    P = []
    for q in range(qmax + 1):
        tot = 0.0
        for k1 in range(q + 1):
            for k2 in range(q - k1 + 1):
                for k3 in range(q - k1 - k2 + 1):
                    r = q - k1 - k2 - k3
                    mult = math.factorial(q) // (math.factorial(k1) * math.factorial(k2) * math.factorial(k3) * math.factorial(r))
                    c_rat = (abs(C_exact(t, q, k1 + k2)) / cS3(t + r + k3)) ** 2
                    hnf = ((float(t + r + k3 - 1) / (t + r + k3 + 1)) ** 2) if k3 >= 1 else 1.0
                    tot += mult * c_rat * (48.0 ** k1) * (a2 ** k2) * (b2 ** k3) * hnf * F_ns(t, r, k3)
        P.append(tot)
    return P


def verify_sharp_com_rational():
    """Exact rational verification of C_om(2)=1, C_om(4)=2*sqrt(2), C_om(6)=503/100, C_om(2k)=19*k^2."""
    from fractions import Fraction
    import itertools
    t0 = time.time()

    def cg_mul(a, b):
        out = {}
        for di, ai in a.items():
            for dj, bj in b.items():
                for dk in range(abs(di - dj) + 1, di + dj, 2):
                    out[dk] = out.get(dk, 0) + ai * bj
        return {k: v for k, v in out.items() if v != 0}

    def pw_sq(L_ds, R_ds, q):
        kL = {1: 1}
        for d in L_ds:
            kL = cg_mul(kL, {d: d})
        kR = {1: 1}
        for d in R_ds:
            kR = cg_mul(kR, {d: d})
        for _ in range(q):
            kR = cg_mul(kR, {3: 3})
        return max((Fraction(kL[D] * kR[D], D * D) for D in set(kL) & set(kR)), default=Fraction(0))

    c6_sq = Fraction(503, 100) ** 2
    n_checked = 0
    for t in (1, 2, 3):
        for q in range(7 - 2 * t):
            for nL in range(2 * t + 1):
                nR = 2 * t - nL
                base = pw_sq([2] * nL, [2] * nR, q)
                if base == 0:
                    continue
                for Lks in itertools.combinations_with_replacement((1, 2, 3), nL):
                    for Rks in itertools.combinations_with_replacement((1, 2, 3), nR):
                        v = pw_sq([2 * k for k in Lks], [2 * k for k in Rks], q)
                        n2 = sum(1 for k in Lks + Rks if k == 2)
                        n3 = sum(1 for k in Lks + Rks if k == 3)
                        rat = v / base
                        assert rat * rat <= (Fraction(8) ** n2) * (c6_sq ** n3)
                        n_checked += 1

    r_max = Fraction(900, 503)
    assert Fraction(1) <= r_max
    assert Fraction(16) <= (r_max * r_max) * Fraction(8)
    assert Fraction(9) <= r_max * Fraction(503, 100)
    assert (r_max ** 5) < Fraction(19)
    return n_checked, time.time() - t0


def compute_P_4state(t, qmax, alpha=8.0):
    def cS3(s): return 1.0 / ((2.0 ** s) * math.factorial(s + 1))
    def C_exact(t_, q_, k_): return sum(math.comb(k_, j) * ((-0.25) ** j) * cS3(t_ + q_ - j) for j in range(k_ + 1))
    def R_full(s): return 6.0 * (2.0 * s + 1.0) / (s + 2.0)
    def R_1ns(s): return 6.0 * (2.0 * s) / (s + 2.0)
    def R_2ns(s): return 12.0 * ((2.0 * s + 1.0) / (2.0 * (s + 2.0)) - 1.0 / (s + 2.0) + 1.0 / ((s + 2.0) ** 2))
    def F_ns(t_, r_, k3_):
        if r_ == 0: return 1.0
        if k3_ == 0:
            if r_ == 1: return R_2ns(t_)
            return math.prod(R_full(t_ + j) for j in range(r_ - 1)) * R_1ns(t_ + r_ - 1)
        return math.prod(R_full(t_ + j) for j in range(r_))
    a2 = alpha * alpha; b2 = (12.0 / alpha) ** 2
    P = []
    for q in range(qmax + 1):
        tot = 0.0
        for k1 in range(q + 1):
            for k2 in range(q - k1 + 1):
                for k3 in range(q - k1 - k2 + 1):
                    r = q - k1 - k2 - k3
                    mult = math.factorial(q) // (math.factorial(k1) * math.factorial(k2) * math.factorial(k3) * math.factorial(r))
                    c_rat = (abs(C_exact(t, q, k1 + k2)) / cS3(t + r + k3)) ** 2
                    hnf = ((float(t + r + k3 - 1) / (t + r + k3 + 1)) ** 2) if k3 >= 1 else 1.0
                    tot += mult * c_rat * (48.0 ** k1) * (a2 ** k2) * (b2 ** k3) * hnf * F_ns(t, r, k3)
        P.append(tot)
    return P


def eval_F_slots_exact(slots_1, slots_0, csq):
    n = len(slots_1); tot = 0.0
    for mask in range(1 << n):
        q = mask.bit_count(); p = csq[q]
        for i in range(n): p *= slots_1[i] if ((mask >> i) & 1) else slots_0[i]
        tot += p
    return math.sqrt(tot)


def _bessel_upper(d, x):
    return ((x / 2.0) ** d / math.factorial(d)) * math.exp((x * x) / (4.0 * (d + 1.0)))


def default_mu_cert_102(scale=1.00):
    MU2 = np.zeros((5, 5, 5), dtype=np.float64)
    for (kv, ka, kb), val in {
        (1, 1, 1): 0.05374299, (1, 1, 2): 0.06113450, (1, 2, 2): 0.07011338,
        (2, 1, 2): 0.02548000, (2, 1, 3): 0.02669122, (2, 2, 2): 0.03490563,
        (2, 2, 3): 0.03708328, (2, 3, 3): 0.03948865, (3, 2, 2): 0.01393452,
        (3, 2, 3): 0.02040652, (3, 2, 4): 0.02223725, (3, 3, 4): 0.02659780, (4, 3, 3): 0.00884824,
    }.items():
        MU2[kv, ka, kb] = MU2[kv, kb, ka] = val * scale
    MU2_2ND = np.zeros((5, 5), dtype=np.float64)
    for (ka, kb), val in {(1, 1): 0.00025128, (1, 2): 0.00031752, (2, 2): 0.00040820}.items():
        MU2_2ND[ka, kb] = MU2_2ND[kb, ka] = val * (scale * scale)
    MU1 = np.zeros((5, 5), dtype=np.float64)
    for (kv, kp), val in {
        (1, 1): 0.09540699, (1, 2): 0.10632059, (2, 1): 0.04801062, (2, 2): 0.06102479,
        (2, 3): 0.06401342, (3, 2): 0.03636678, (3, 3): 0.04431739, (3, 4): 0.04743174, (4, 3): 0.02237801,
    }.items():
        MU1[kv, kp] = val * scale
    return MU2, MU2_2ND, MU1


def default_mu_cert_1022(scale=1.0, scale_2nd=1.0):
    MU2 = np.zeros((5, 5, 5), dtype=np.float64)
    MU2_2ND = np.zeros((5, 5), dtype=np.float64)
    MU1 = np.zeros((5, 5), dtype=np.float64)
    for (kv, ka, kb), val in {
        (1, 1, 1): 0.05748044, (1, 1, 2): 0.06515361, (1, 2, 2): 0.07443830,
        (2, 1, 2): 0.02792066, (2, 1, 3): 0.02936739, (2, 2, 2): 0.03773040,
        (2, 2, 3): 0.04007564, (2, 3, 3): 0.04271223,
        (3, 2, 2): 0.01556586, (3, 2, 3): 0.02249700, (3, 2, 4): 0.02455500,
        (3, 3, 4): 0.02915438, (4, 3, 3): 0.00990574,
    }.items():
        MU2[kv, ka, kb] = MU2[kv, kb, ka] = val * scale
    for (ka, kb), val in {(1, 1): 0.00027371, (1, 2): 0.00034398, (2, 2): 0.00043982}.items():
        MU2_2ND[ka, kb] = MU2_2ND[kb, ka] = val * scale_2nd
    for (kv, kp), val in {
        (1, 1): 0.10193461, (1, 2): 0.11323985,
        (2, 1): 0.05257651, (2, 2): 0.06599445, (2, 3): 0.06921749,
        (3, 2): 0.03994734, (3, 3): 0.04818818, (3, 4): 0.05162475,
        (4, 3): 0.02459224,
    }.items():
        MU1[kv, kp] = val * scale
    return MU2, MU2_2ND, MU1


def verify_section_0():
    """Self-contained exact Q_3-free MAX_ETA, rational Peter-Weyl norms, C_om(2k)=k^2, BL DP."""
    from fractions import Fraction
    t0 = time.time()
    L = 4
    V_jump = []
    V_jump_id = {}
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    v = (x0, x1, x2, x3)
                    if sum(1 for c in v if c in (0, L - 1)) >= 2:
                        V_jump_id[v] = len(V_jump)
                        V_jump.append(v)
    nJ = len(V_jump)
    adjJ = [[] for _ in range(nJ)]
    for i, v in enumerate(V_jump):
        for ax in range(4):
            for st in (-1, 1):
                nv = v[ax] + st
                if 0 <= nv < L:
                    w = list(v); w[ax] = nv; w = tuple(w)
                    if w in V_jump_id:
                        adjJ[i].append(V_jump_id[w])
    adjJ_mask = [sum(1 << w for w in nb) for nb in adjJ]
    assert nJ == 176 and max(len(nb) for nb in adjJ) == 5

    q3_cnt = 0
    for cf in range(4):
        axes = [a for a in range(4) if a != cf]
        for vf in range(L):
            for a0 in range(L - 1):
                for a1 in range(L - 1):
                    for a2 in range(L - 1):
                        ok = True
                        for d0 in (0, 1):
                            for d1 in (0, 1):
                                for d2 in (0, 1):
                                    pt = [0, 0, 0, 0]
                                    pt[cf] = vf; pt[axes[0]] = a0 + d0; pt[axes[1]] = a1 + d1; pt[axes[2]] = a2 + d2
                                    if tuple(pt) not in V_jump_id:
                                        ok = False
                        if ok:
                            q3_cnt += 1
    assert q3_cnt == 0

    E_max_conn = [0, 0]
    E_max_any = [0, 0]
    reps = [V_jump_id[(0, 0, 0, 0)], V_jump_id[(1, 0, 0, 0)], V_jump_id[(1, 1, 0, 0)]]
    for nt in range(2, 11):
        best = E_max_conn[-1] + 1
        for rep in reps:
            seen = set()
            def dfs(S_mask, sz, ed, cand_list):
                nonlocal best
                if sz == nt:
                    if ed > best: best = ed
                    return
                rem = nt - sz
                degs = sorted([(S_mask & adjJ_mask[v]).bit_count() for v in cand_list], reverse=True)
                if ed + sum(degs[:rem]) + E_max_any[rem] <= best:
                    return
                cset = set(cand_list)
                for idx, v in enumerate(cand_list):
                    nm = S_mask | (1 << v)
                    if nm in seen: continue
                    seen.add(nm)
                    add_e = (S_mask & adjJ_mask[v]).bit_count()
                    new_c = cand_list[idx + 1:] + [w for w in adjJ[v] if not (nm & (1 << w)) and w not in cset]
                    dfs(nm, sz + 1, ed + add_e, new_c)
            dfs(1 << rep, 1, 0, list(adjJ[rep]))
        E_max_conn.append(best)
        E_max_any.append(max([best] + [E_max_any[k] + E_max_any[nt - k] for k in range(1, nt // 2 + 1)]))
    max_eta = [E_max_conn[n] - (n - 1) for n in range(1, 11)]
    assert max_eta == [0, 0, 0, 1, 1, 2, 3, 3, 4, 5]

    def cg_mul_q(a, b):
        out = {}
        for di, ai in a.items():
            for dj, bj in b.items():
                for dk in range(abs(di - dj) + 1, di + dj, 2):
                    out[dk] = out.get(dk, Fraction(0)) + ai * bj
        return {k: v for k, v in out.items() if v != 0}

    def pw_op_norm_sq(L_ds, R_ds, q):
        kL = {1: Fraction(1)}
        for d in L_ds: kL = cg_mul_q(kL, {d: Fraction(d)})
        kR = {1: Fraction(1)}
        for d in R_ds: kR = cg_mul_q(kR, {d: Fraction(d)})
        for _ in range(q): kR = cg_mul_q(kR, {3: Fraction(3)})
        return max((kL[D] * kR[D] / Fraction(D * D) for D in set(kL) & set(kR)), default=Fraction(0))

    om1_q = [pw_op_norm_sq([2], [2], q) for q in range(5)]
    assert om1_q == [Fraction(1), Fraction(3), Fraction(18), Fraction(108), Fraction(729)]
    for k1 in range(1, 5):
        for k2 in range(1, 5):
            for q in range(5):
                assert pw_op_norm_sq([2 * k1], [2 * k2], q) <= Fraction(k1 * k1 * k2 * k2) * om1_q[q]
    om1_ex = [float(x) for x in om1_q]
    om2_ex_ratio = [1.0, 4.5, 27.0]

    shapes = [(r0, r1, r2, r3) for r0 in range(5) for r1 in range(r0 + 1) for r2 in range(r1 + 1) for r3 in range(r2 + 1)]
    assert len(shapes) == 70
    sh_sz = [sum(s) for s in shapes]
    sh_ed = [sum(max(0, r - 1) for r in s) + s[1] + s[2] + s[3] for s in shapes]
    compat = [[j for j, sa in enumerate(shapes) if all(sa[r] <= sb[r] for r in range(4))] for sb in shapes]
    dp = [[-1] * 65 for _ in range(70)]
    for i in range(70): dp[i][sh_sz[i]] = sh_ed[i]
    for _ in range(1, 4):
        ndp = [[-1] * 65 for _ in range(70)]
        for sb in range(70):
            for np_ in range(65):
                val = dp[sb][np_]
                if val < 0: continue
                for sa in compat[sb]:
                    nn = np_ + sh_sz[sa]
                    if nn <= 64:
                        ev = val + sh_ed[sa] + sh_sz[sa]
                        if ev > ndp[sa][nn]: ndp[sa][nn] = ev
        dp = ndp
    cm_BL = [max(0, max(dp[i][N] for i in range(70)) - N) for N in range(65)]
    assert cm_BL[4] == 0 and cm_BL[6] == 1 and cm_BL[8] == 4 and cm_BL[27] == 27 and cm_BL[64] == 80
    dt = time.time() - t0
    print(f"  [0] Q_3-free MAX_ETA, exact rational Peter-Weyl norms, C_om=k^2 check, BL DP verified ({dt:.2f}s)", flush=True)
    return (max_eta, om1_ex, om2_ex_ratio, cm_BL), dt


def compute_section_1_fast(beta: float, K: int = 7, use_iv: bool = True, n_sub_iv: int = 2400):
    """K=7 Holder decoupling using ymcore C++20 quadrature + 128-bit MPFR intervals."""
    t0 = time.time()
    L = 4
    def canon_e(u, v): return (u, v) if u < v else (v, u)

    all_links = []
    link_id = {}
    lt_list = [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4)]
    lt_to_idx = {lt: idx for idx, lt in enumerate(lt_list)}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for w in range(L):
                    u = (x, y, z, w)
                    for ax in range(4):
                        if u[ax] + 1 < L:
                            v = list(u); v[ax] += 1; v = tuple(v)
                            is_b = any(u[r] in (0, L - 1) for r in range(4) if r != ax)
                            s_pl = sum(1 if u[r] in (0, L - 1) else 2 for r in range(4) if r != ax)
                            ku = sum(1 for r in u if r in (0, L - 1))
                            kv = sum(1 for r in v if r in (0, L - 1))
                            lt_i = lt_to_idx[tuple(sorted((ku, kv)))] if is_b else -1
                            lid = len(all_links)
                            link_id[(u, v)] = lid
                            all_links.append((u, v, ax, is_b, s_pl, lt_i))
    nL = len(all_links)
    bdry = [i for i, x in enumerate(all_links) if x[3]]
    assert len(bdry) == 672

    plaqs = []
    link_plaqs = [[] for _ in range(nL)]
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for w in range(L):
                    u = (x, y, z, w)
                    for a in range(4):
                        if u[a] + 1 >= L: continue
                        for b in range(a + 1, 4):
                            if u[b] + 1 >= L: continue
                            va = list(u); va[a] += 1; va = tuple(va)
                            vb = list(u); vb[b] += 1; vb = tuple(vb)
                            vab = list(va); vab[b] += 1; vab = tuple(vab)
                            p = [link_id[canon_e(u, va)], link_id[canon_e(va, vab)],
                                 link_id[canon_e(vb, vab)], link_id[canon_e(u, vb)]]
                            pid = len(plaqs); plaqs.append(p)
                            for lk in p: link_plaqs[lk].append(pid)

    adj_q = [set() for _ in range(nL)]
    for p in plaqs:
        for a in p:
            for b in p:
                if a != b: adj_q[a].add(b)

    def dsatur(nodes, adj_fn):
        ns = set(nodes); col = {}; sat = {u: set() for u in nodes}
        deg = {u: len(adj_fn(u) & ns) for u in nodes}; rem = set(nodes)
        while rem:
            u = max(rem, key=lambda x: (len(sat[x]), deg[x]))
            rem.remove(u); c = 0
            while c in sat[u]: c += 1
            col[u] = c
            for w in adj_fn(u):
                if w in rem: sat[w].add(c)
        return col

    col4 = dsatur(bdry, lambda u: adj_q[u])
    assert max(col4.values()) + 1 == 4

    Istar = {}; st_set = {}; specs_lt = {lt: set() for lt in range(6)}; specs_s = {3: set(), 4: set(), 5: set()}
    for lid in bdry:
        u, v, ax, _, s_pl, lt_i = all_links[lid]
        trans = [nu for nu in range(4) if nu != ax]
        dirs_by_nu = sorted(
            [(len([s for s in (-1, 1) if 0 <= u[nu] + s < L]), nu, [s for s in (-1, 1) if 0 <= u[nu] + s < L]) for nu in trans],
            reverse=True,
        )
        blocks = []; stl = set(); spec = []
        for idx, (cnt, nu, ds) in enumerate(dirs_by_nu):
            for sgn in ds:
                u2 = list(u); u2[nu] += sgn; u2 = tuple(u2)
                v2 = list(v); v2[nu] += sgn; v2 = tuple(v2)
                lu = link_id[canon_e(u, u2)]; lo = link_id[canon_e(u2, v2)]; lv = link_id[canon_e(v, v2)]
                stl.update([lu, lo, lv])
                if idx == 0:
                    blocks.append((lu, lo)); spec.append(("2", len(link_plaqs[lu]), len(link_plaqs[lo])))
                elif idx == 1:
                    blocks.append((lv, lo)); spec.append(("2", len(link_plaqs[lv]), len(link_plaqs[lo])))
                else:
                    blocks.append((lo,)); spec.append(("1", len(link_plaqs[lo])))
        for i in range(len(blocks)):
            pi = {pid for lk in blocks[i] for pid in link_plaqs[lk]}
            for j in range(i + 1, len(blocks)):
                pj = {pid for lk in blocks[j] for pid in link_plaqs[lk]}
                assert not (pi & pj)
        Istar[lid] = {lk for b in blocks for lk in b}
        assert lid not in Istar[lid]
        st_set[lid] = stl
        sp_t = tuple(sorted(spec))
        specs_lt[lt_i].add(sp_t); specs_s[s_pl].add(sp_t)

    def tabucol(nodes, adj_dict, K_tgt, seed):
        rng = random.Random(seed); n = len(nodes)
        idx_of = {u: i for i, u in enumerate(nodes)}
        adj_i = [[idx_of[w] for w in adj_dict[u]] for u in nodes]
        col = [rng.randrange(K_tgt) for _ in range(n)]
        ac_ = [[0] * K_tgt for _ in range(n)]
        for v in range(n):
            for w in adj_i[v]: ac_[v][col[w]] += 1
        confs = sum(ac_[v][col[v]] for v in range(n)) // 2
        tabu = [[0] * K_tgt for _ in range(n)]
        for it in range(1, 5000):
            if confs == 0:
                return {nodes[i]: col[i] for i in range(n)}, it
            best_delta = 10 ** 9; best_moves = []
            for v in range(n):
                cv = col[v]; cur_c = ac_[v][cv]
                if cur_c == 0: continue
                for c in range(K_tgt):
                    if c == cv: continue
                    delta = ac_[v][c] - cur_c
                    if tabu[v][c] > it and (confs + delta > 0): continue
                    if delta < best_delta: best_delta = delta; best_moves = [(v, c)]
                    elif delta == best_delta: best_moves.append((v, c))
            v, nc = rng.choice(best_moves); oc = col[v]; col[v] = nc; confs += best_delta
            for w in adj_i[v]: ac_[w][oc] -= 1; ac_[w][nc] += 1
            tabu[v][oc] = it + 7 + rng.randrange(10)
        raise RuntimeError(f"Tabucol failed for K={K_tgt}")

    for c in range(4):
        cn = sorted([lid for lid in bdry if col4[lid] == c])
        sadj = {u: set() for u in cn}
        for i in range(len(cn)):
            u = cn[i]; Iu = Istar[u]
            for j in range(i + 1, len(cn)):
                w = cn[j]
                if (Iu & st_set[w]) or (Istar[w] & st_set[u]):
                    sadj[u].add(w); sadj[w].add(u)
        sub, _ = tabucol(cn, sadj, K, seed=2026 + c)
        for sc in range(K):
            scn = [u for u in cn if sub[u] == sc]
            for i in range(len(scn)):
                for j in range(i + 1, len(scn)):
                    assert not (Istar[scn[i]] & st_set[scn[j]]) and not (Istar[scn[j]] & st_set[scn[i]])

    # Native C++20 multithreaded block_max_norms!
    all_b = sorted(set(b for ss in specs_s.values() for sp in ss for b in sp))
    ncache = {}
    for b in all_b:
        if b[0] == "1":
            ncache[b] = ymcore.su2_block_max_norms(beta, 1, int(b[1]), 0)
        else:
            ncache[b] = ymcore.su2_block_max_norms(beta, 2, int(b[1]), int(b[2]))

    fact = [math.factorial(i) for i in range(15)]
    c_m = {m: (1.0 / (m + 1.0)) * math.comb(2 * m, m) / (4.0 ** m) for m in range(1, 6)}

    max_iv_def = 0.0
    def lp_5mom(s, moms, d_spin):
        nonlocal max_iv_def
        xs = np.linspace(0.0, float(s * s), 2001)
        r = np.sqrt(np.maximum(1e-18, xs))
        g = np.where(xs == 0.0, 0.0, (iv(d_spin, beta * r) / iv(1, beta * r)) ** K)
        A_ub = np.stack([-np.ones_like(xs)] + [-(xs ** p) for p in range(1, 6)], axis=1)
        c_obj = [1.0] + moms
        res = linprog(c_obj, A_ub=A_ub, b_ub=-g, bounds=[(None, None)] + [(0.0, None)] * 5, method="highs")
        assert res.success
        coeffs = res.x
        if use_iv:
            # 128-bit MPFR multithreaded interval certification (~3 ms vs ~82s in mpmath.iv!)
            deficit = ymcore.certify_bessel_ratio_poly_iv(
                beta, d_spin, K, float(s), coeffs, n_sub=n_sub_iv, prec_bits=128, m_terms=30,
            )
            max_iv_def = max(max_iv_def, deficit)
        else:
            xs_f = np.linspace(0.0, float(s * s), 100001)
            r_f = np.sqrt(np.maximum(1e-18, xs_f))
            g_f = np.where(xs_f == 0.0, 0.0, (iv(d_spin, beta * r_f) / iv(1, beta * r_f)) ** K)
            poly_f = np.full_like(xs_f, coeffs[0])
            for p in range(1, 6): poly_f += coeffs[p] * (xs_f ** p)
            deficit = max(0.0, float(np.max(g_f - poly_f)))
        return (float(np.dot(c_obj, coeffs)) + deficit + 1e-12) ** (1.0 / K)

    lt_to_s = [5, 5, 4, 4, 3, 3]
    lam12_lt = np.zeros(6, dtype=np.float64)
    lam1_lt = np.zeros(6, dtype=np.float64)
    lam32_lt = np.zeros(6, dtype=np.float64)
    for lt in range(6):
        s = lt_to_s[lt]
        w12 = w1 = w32 = 0.0
        for sp in specs_lt[lt]:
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
            w12 = max(w12, lp_5mom(s, moms, 2))
            w1 = max(w1, lp_5mom(s, moms, 3))
            w32 = max(w32, lp_5mom(s, moms, 4))
        lam12_lt[lt] = w12 ** 0.5
        lam1_lt[lt] = w1 ** 0.5
        lam32_lt[lt] = w32 ** 0.5

    # Native C++20 multithreaded sq4_c & u3_c tables!
    sq4_c, u3_c, sq4_arr, u3_arr = ymcore.su2_sq4_u3_tables(beta, n_th=721, n_al=37)
    dt = time.time() - t0
    print(f"  [1] ymcore MPFR-128 iv verified in {dt:.2f}s (max MPFR LP deficit = {max_iv_def:.3e})", flush=True)
    return lam12_lt, lam1_lt, lam32_lt, sq4_arr, u3_arr, max_iv_def, dt


def run_section_2_fast(
    beta, c_tup, M_tup, a_kp, th_mc, p_act_cap,
    mu2_cert, mu2_2nd_cert, mu1_cert,
    om1_ex, om2_ex_ratio, cm_BL,
    lam12_lt, lam1_lt, lam32_lt, sq4_arr, u3_arr,
    graph: ymcore.SymGraph, tx: ymcore.TransferEngine,
    M_EXACT: int = 38, M_Q_END: int = 140,
    rigor_mode: str = "cert-gpu", assert_ok: bool = True,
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
    lam_raw_arr = np.array([0.0, 0.0, 0.0,
                            float(iv(2, 3 * beta) / iv(1, 3 * beta)),
                            float(iv(2, 4 * beta) / iv(1, 4 * beta)),
                            float(iv(2, 5 * beta) / iv(1, 5 * beta))], dtype=np.float64)

    # Note: lam12_lt, lam1_lt, lam32_lt are ALREADY the sqrt block norms (lam*_lt_k7 in audit_certificate.py)
    lam12_lt_k7 = np.asarray(lam12_lt, dtype=np.float64)
    lam1_lt_k7 = np.asarray(lam1_lt, dtype=np.float64)
    lam32_lt_k7 = np.asarray(lam32_lt, dtype=np.float64)
    lam12_s_k7 = np.array([0.0, 0.0, 0.0,
                           float(max(lam12_lt_k7[4], lam12_lt_k7[5]) ** 2),
                           float(max(lam12_lt_k7[2], lam12_lt_k7[3]) ** 2),
                           float(max(lam12_lt_k7[0], lam12_lt_k7[1]) ** 2)], dtype=np.float64)
    lam1_s_k7 = {3: float(max(lam1_lt_k7[4], lam1_lt_k7[5]) ** 2),
                 4: float(max(lam1_lt_k7[2], lam1_lt_k7[3]) ** 2),
                 5: float(max(lam1_lt_k7[0], lam1_lt_k7[1]) ** 2)}
    lam32_s_k7 = {3: float(max(lam32_lt_k7[4], lam32_lt_k7[5]) ** 2),
                  4: float(max(lam32_lt_k7[2], lam32_lt_k7[3]) ** 2),
                  5: float(max(lam32_lt_k7[0], lam32_lt_k7[1]) ** 2)}

    M_by_lt = np.array([1.00, 1.00, M22, M32, M33, M43], dtype=np.float64)
    lt_to_s = [5, 5, 4, 4, 3, 3]
    c_arr = np.array([0.0, 0.0, c2, c3, c4], dtype=np.float64)
    c_by_k = {4: c4, 3: c3, 2: c2, 1: 0.0}

    # Reconstruct local adj_top[ei] from graph.e_u, graph.e_v, graph.e_bd (<1 ms for nE=2304)
    e_u = graph.e_u; e_v = graph.e_v; e_bd = graph.e_bd
    e_lt = graph.e_lt; e_kv = graph.e_kv
    by_u = [[] for _ in range(256)]
    for ei in range(nE):
        by_u[int(e_u[ei])].append(ei)
    adj_top = [[] for _ in range(nE)]
    for ei in range(nE):
        u_i = int(e_u[ei]); v_i = int(e_v[ei]); bd1 = int(e_bd[ei])
        for ej in by_u[v_i]:
            if int(e_v[ej]) == u_i:
                continue
            adj_top[ei].append((ej, int(e_bd[ej]) != bd1))

    P1_4s = compute_P_4state(1, 4, alpha=8.0)
    P2_4s = compute_P_4state(2, 2, alpha=8.0)
    P1_t2 = compute_P_4state(2, 4, alpha=8.0)
    P1_t3 = compute_P_4state(3, 4, alpha=8.0)
    Plim_4 = [21.25 ** q for q in range(5)]

    # Exact 2-case Minkowski-in-l^{2(1-theta)} inside-Holder shift ratios (verbatim audit_certificate.py)
    assert 0.0 < th_mc <= 0.5
    thb = 1.0 - th_mc
    step_rat_t2_q = [P1_t3[q] / P1_t2[q] for q in range(5)]
    prev_P = P1_t2
    for t_chk in range(3, 51):
        cur_P = compute_P_4state(t_chk, 4, alpha=8.0)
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
        val = sum((d * d) * M_by_lt[lt] * ea * (float(iv(d, beta)) / I1_b) * ((float(iv(d, s * beta)) / float(iv(1, s * beta))) ** 0.5)
                  for d in range(5, 26, 2))
        t27 = (27 * 27) * M_by_lt[lt] * ea * (_bessel_upper(27, beta) / I1_b)
        assert t27 / (1.0 - 0.05) < 1e-12
        delta_even_lt[lt] = val + 1e-12

    # Open-ear fixed point T1 with CERTIFIED post-fixed-point inequality T1_chk <= T1
    w1_edge = M_by_lt[e_lt] * ea * u1 * lam1_lt_k7[e_lt]
    w_ear_step = w1_edge + delta_even_lt[e_lt]
    T1 = np.full(nE, 0.14, dtype=np.float64)
    sw1_by_e = c_arr[e_kv] * (3.0 ** (2.0 / 3.0)) * ea * u1 / 3.0
    for _ in range(60):
        T1_n = np.zeros_like(T1)
        fac = w_ear_step * (1.0 + math.sqrt(3.0) * T1 + 4.5 * T1 * T1)
        for ei in range(nE):
            sw1 = sw1_by_e[ei]
            T1_n[ei] = sum((fac[ej] * sw1) if is_sw else fac[ej] for ej, is_sw in adj_top[ei])
        T1 = T1_n
    T1 = T1 * (1.0 + 1e-10) + 1e-12
    T1_chk = np.zeros_like(T1)
    fac_chk = w_ear_step * (1.0 + math.sqrt(3.0) * T1 + 4.5 * T1 * T1)
    for ei in range(nE):
        sw1 = sw1_by_e[ei]
        T1_chk[ei] = sum((fac_chk[ej] * sw1) if is_sw else fac_chk[ej] for ej, is_sw in adj_top[ei])
    assert np.all(T1_chk <= T1), f"T1 post-fixed-point check failed: max={float(np.max(T1_chk - T1))}"

    w1_by_lt = {lt: float(np.max(w1_edge[e_lt == lt])) for lt in range(6)}
    ear_by_lt = {lt: float(np.max((w_ear_step * T1)[e_lt == lt])) for lt in range(6)}
    d0_by_lt = {lt: 1.0 + float(delta_even_lt[lt]) for lt in range(6)}

    ch_1 = {0: [], 1: [w1_by_lt[5]], 2: [w1_by_lt[3]] * 2, 3: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3]], 4: [w1_by_lt[0]] * 3 + [w1_by_lt[1]]}
    ch_0 = {0: [], 1: [d0_by_lt[5]], 2: [d0_by_lt[3]] * 2, 3: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3]], 4: [d0_by_lt[0]] * 3 + [d0_by_lt[1]]}
    er_1 = {0: [], 1: [ear_by_lt[5]], 2: [ear_by_lt[3]] * 2, 3: [ear_by_lt[1], ear_by_lt[3], ear_by_lt[3]], 4: [ear_by_lt[0]] * 3 + [ear_by_lt[1]]}
    er_0 = {0: [], 1: [1.0], 2: [1.0] * 2, 3: [1.0] * 3, 4: [1.0] * 4}
    sw_1 = {4: [w1_by_lt[5]] * 2, 3: [w1_by_lt[3], w1_by_lt[3], w1_by_lt[4]], 2: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3], w1_by_lt[2]]}
    sw_0 = {4: [d0_by_lt[5]] * 2, 3: [d0_by_lt[3], d0_by_lt[3], d0_by_lt[4]], 2: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3], d0_by_lt[2]]}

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
        s = lt_to_s[lt]; w2 = u12 * lam12_lt_k7[lt]
        r11 = rwt = 0.0
        for k in range(2, 14):
            d_ = 2 * k
            u_d = float(iv(d_, beta) / I1_b)
            lsq = float(lam32_lt_k7[lt]) if d_ == 4 else float((iv(d_, s * beta) / iv(1, s * beta)) ** 0.5)
            C_om = float(k * k)
            C_P = (k / 2.0) * (4.0 + 8.0 * r_s1_P) if k == 2 else (k / 2.0) * U_im[2 * k - 1] * r_inf_P
            term = (u_d * lsq / w2) * (C_om ** th_mc) * (C_P ** thb)
            r11 += term; rwt += k * term
        u28_ub = _bessel_upper(28, beta) / I1_b
        ch28_ub = ((14.0 * 14.0) ** th_mc) * ((7.0 * ((1.0 + math.sqrt(2.0)) ** 28) * r_inf_P) ** thb)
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
            kv: [eval_F_slots_exact(ch_1[5 - kv][:min(r, 5 - kv)] + er_1[5 - kv][min(r, 5 - kv):],
                                    ch_0[5 - kv][:min(r, 5 - kv)] + er_0[5 - kv][min(r, 5 - kv):], csq) for r in range(5)]
            for kv in (1, 2, 3, 4)
        }
        g_t = {d: [math.log(eval_F_slots_exact(ch_1[d][:r] + er_1[d][r:], ch_0[d][:r] + er_0[d][r:], csq)) for r in range(d + 1)]
               for d in (1, 2, 3, 4)}
        rat = [0.0] * 65
        for N in range(1, 65):
            remD = 2 * cm_BL[N]; remV = N; tot = 0.0
            for d, cap in ((4, 8), (3, 24), (2, 24), (1, 8)):
                cnt = min(cap, remV)
                if cnt == 0:
                    continue
                remV -= cnt
                fc = min(cnt, remD // d); tot += fc * g_t[d][d]; remD -= fc * d; ld = cnt - fc
                if ld > 0:
                    if remD > 0:
                        tot += g_t[d][remD]; remD = 0; ld -= 1
                    tot += ld * g_t[d][0]
            rat[N] = tot / N
        asymp = math.exp(max(rat[1:]))
        def fm(m): return math.exp(max(rat[1:min(m, 64) + 1]) * m)
        swm = {k: eval_F_slots_exact(sw_1[k], sw_0[k], csq) for k in (2, 3, 4)}
        return Fch_by_k, asymp, fm, swm

    csq1_mc = [(om1_ex[q] ** th_mc) * (P1_4s[q] ** (1.0 - th_mc)) for q in range(5)]
    csq2_mc = [(om2_ex_ratio[q] ** th_mc) * (P2_4s[q] ** (1.0 - th_mc)) for q in range(3)]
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
        1: [1.00 * lam12_lt_k7[0] * lam_2ch] * 3 + [1.00 * lam12_lt_k7[1] * lam_2ch] * 3,
        2: [1.00 * lam12_lt_k7[1] * lam_2ch, M22 * lam12_lt_k7[2] * lam_2ch, M22 * lam12_lt_k7[2] * lam_2ch,
            M32 * lam12_lt_k7[3] * lam_2ch, M32 * lam12_lt_k7[3] * lam_2ch],
        3: [M32 * lam12_lt_k7[3] * lam_2ch, M32 * lam12_lt_k7[3] * lam_2ch, M33 * lam12_lt_k7[4] * lam_2ch, M43 * lam12_lt_k7[5] * lam_2ch],
        4: [M43 * lam12_lt_k7[5] * lam_2ch] * 3,
    }
    vis = {}
    for k_v in (1, 2, 3, 4):
        ws = w_f_chk[k_v]
        sf = (c_by_k[k_v] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_m.get(k_v, 1.0)) * (k_v - 1) * sum(ws)
        wr = max(((sum(ws) - ws[i] - ws[j1] - ws[j2]) + sf) / ((sum(ws) - ws[i]) + sf)
                 for i in range(len(ws)) for j1 in range(len(ws)) for j2 in range(j1 + 1, len(ws)) if j1 != i and j2 != i)
        vis[k_v] = (wr * (4.0 ** th_mc) * upg_map[k_v]) / asymp_m
    vis_t3 = (0.200 * (4.0 ** th_mc)) / asymp_m
    max_vis = max(vis.values())
    if assert_ok:
        assert max_vis < 1.0 and vis_t3 < 1.0
    print(f"  [2C] bug-fixed all-spin (th={th_mc:.3f}): r_s1_P={r_s1_P:.4f}, r_inf_P={r_inf_P:.3f}, "
          f"lam_2ch={lam_2ch:.5f}, root_odd={root_odd_fac:.5f}, asymp_m={asymp_m:.5f}, max_vis={max_vis:.4f}", flush=True)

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
    if assert_ok:
        assert max_p_act <= p_act_cap

    # Build edge weights q_dat_m & q_dat_u
    ec_kv = graph.e_kv[graph.uniq_last_e]
    q7_ku = graph.e_ku[graph.q_se7]; q7_kv = graph.e_kv[graph.q_se7]
    q7_kw = ec_kv[graph.last_e_orb7_ecidx[graph.q_cols7]]
    q7_ka = np.minimum(q7_ku, q7_kw); q7_kb = np.maximum(q7_ku, q7_kw)

    l1_ku = graph.e_ku[graph.lift_e4]; l1_kv = graph.e_kv[graph.lift_e4]; l1_kw = graph.e_kv[graph.lift_e5]
    l1_ka = np.minimum(l1_ku, l1_kw); l1_kb = np.maximum(l1_ku, l1_kw)
    l2_ku = graph.e_ku[graph.lift_e5]; l2_kv = graph.e_kv[graph.lift_e5]; l2_kw = ec_kv[graph.last_e_orb7_ecidx]
    l2_ka = np.minimum(l2_ku, l2_kw); l2_kb = np.maximum(l2_ku, l2_kw)

    sw_m_arr = np.array([1.0, 1.0, sw_m_m[2], sw_m_m[3], sw_m_m[4]], dtype=np.float64)
    sw_s_arr = np.array([1.0, 1.0, sw_m_s[2], sw_m_s[3], sw_m_s[4]], dtype=np.float64)
    sw_base = c_arr[graph.e_kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_arr[graph.e_kv]
    sw_base0 = c_arr[graph.e_kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_s_arr[graph.e_kv]
    q_dat_m = np.where(graph.q_sw7 != 0, w_e_base[graph.q_se7] * sw_base[graph.q_se7] * g_sw[q7_kv, q7_ku, q7_kw],
                       w_e_base[graph.q_se7] * g_nosw[q7_kv, q7_ka, q7_kb])
    q_dat_u = np.where(graph.q_sw7 != 0, w_e_base[graph.q_se7] * sw_base0[graph.q_se7], w_e_base[graph.q_se7])
    assert float(np.min(q_dat_m - q_dat_u)) >= -1e-14

    # 2E: Parallel Collatz-Wielandt with hardware FE_UPWARD certification!
    t_cw = time.time()
    M7_sccT = csr_matrix((q_dat_m[graph.edge_ok7 != 0], (graph.c_scc7, graph.r_scc7)),
                         shape=(graph.n_scc7, graph.n_scc7)).tocsr()
    rho_rig, u_cert7 = ymcore.collatz_wielandt(
        M7_sccT.indptr, M7_sccT.indices, M7_sccT.data,
        warmup_iters=45, max_iters=25, tol=1e-5, certified_upward=True,
    )
    rho_tail = rho_rig * asymp_m
    del M7_sccT
    print(f"  [2E] ymcore FE_UPWARD Collatz-Wielandt: rho={rho_rig:.5f}, rho_tail={rho_tail:.5f} ({time.time()-t_cw:.2f}s)", flush=True)
    if assert_ok:
        assert rho_tail < 0.995
    if rho_tail >= 0.999:
        return None, None, rho_rig, rho_tail, 999.0, None, None, None, max_p_act, max_vis, {}

    # Extend u_cert7 outside SCC (if any)
    u_full7 = np.zeros(graph.n_orb7, dtype=np.float64)
    u_full7[graph.scc_idx7] = u_cert7
    in_scc_mask = graph.in_scc7 != 0
    if np.any(~in_scc_mask):
        M7_allT = csr_matrix((q_dat_m, (graph.q_cols7, graph.q_rows7)), shape=(graph.n_orb7, graph.n_orb7)).tocsr()
        for _ in range(15):
            u_full7[~in_scc_mask] = (M7_allT @ u_full7)[~in_scc_mask] / rho_rig
        mu_chk = M7_allT @ u_full7
        nz_u = u_full7 > 0.0
        if np.any(~nz_u): assert float(np.max(mu_chk[~nz_u])) == 0.0
        assert float(np.max(mu_chk[nz_u] / u_full7[nz_u])) <= rho_rig + 1e-10
        del M7_allT
    u_orb_sums7 = graph.e_stab_sz * np.bincount(graph.last_e_orb7_ecidx, weights=u_full7, minlength=9)

    # 2F: Equivariant 192-col propagation (Metal GPU or CPU NEON) + NEON f64 tail!
    t_prop = time.time()
    wl1_u = np.where(graph.lift_sw1 != 0, w_e_base[graph.lift_e4] * sw_base0[graph.lift_e4], w_e_base[graph.lift_e4])
    wl2_u = np.where(graph.lift_sw2 != 0, w_e_base[graph.lift_e5] * sw_base0[graph.lift_e5], w_e_base[graph.lift_e5])
    lw_u = graph.lift_srat * wl1_u * wl2_u

    ex_u_lo, U0_lo, U1_lo, u_mix, w_lo = tx.propagate_192(
        M_EXACT, -1, rigor_mode, q_dat_u, lw_u, w_e_base, sw_base0, None, None,
    )
    u_tail_by_m, _, _ = tx.propagate_tail_f64(M_EXACT, M_Q_END, -1, q_dat_u, U0_lo, U1_lo)

    wl1_m = np.where(graph.lift_sw1 != 0,
                     w_e_base[graph.lift_e4] * sw_base[graph.lift_e4] * g_sw[l1_kv, l1_ku, l1_kw],
                     w_e_base[graph.lift_e4] * g_nosw[l1_kv, l1_ka, l1_kb])
    wl2_m = np.where(graph.lift_sw2 != 0,
                     w_e_base[graph.lift_e5] * sw_base[graph.lift_e5] * g_sw[l2_kv, l2_ku, l2_kw],
                     w_e_base[graph.lift_e5] * g_nosw[l2_kv, l2_ka, l2_kb])
    lw_m = graph.lift_srat * wl1_m * wl2_m

    ex_v_hi, V0_hi, V1_hi, v_mix, w_hi = tx.propagate_192(
        M_EXACT, +1, rigor_mode, q_dat_m, lw_m, w_e_base, sw_base, g_nosw, g_sw,
    )
    v_tail_by_m, V0_end, V1_end = tx.propagate_tail_f64(M_EXACT, M_Q_END, +1, q_dat_m, V0_hi, V1_hi)
    dt_prop = time.time() - t_prop

    for mc in range(10, M_EXACT + 1, 2):
        assert float(np.min(ex_v_hi[mc] - ex_u_lo[mc])) >= 0.0

    tail_split = np.zeros((9, 9, 2), dtype=np.float64)
    tail_nr = np.zeros((9, 9, 2), dtype=np.float64)
    for mc in range(M_EXACT + 2, M_Q_END + 1, 2):
        v0, v1 = v_tail_by_m[mc]; u0, u1_ = u_tail_by_m[mc]
        assert float(np.min(v0 - u0)) >= 0.0 and float(np.min(v1 - u1_)) >= 0.0
        fm = f_ch_m(mc); fms = f_ch_s(mc); fnr = f_ch_m(mc - 1)
        tail_split[:, :, 0] += v0 * fm - u0 * (fm - fms)
        tail_split[:, :, 1] += v1 * fm - u1_ * (fm - fms)
        tail_nr[:, :, 0] += v0 * fnr; tail_nr[:, :, 1] += v1 * fnr

    n_rem_even = max(0, (512 - M_Q_END) // 2)
    geom_fin = (rho_tail ** 2) * (1.0 - (rho_tail ** (2 * n_rem_even))) / (1.0 - rho_tail ** 2) if n_rem_even > 0 else 0.0
    nz_u = u_full7 > 0.0
    if np.any(~nz_u): assert float(np.max(V0_end[~nz_u])) == 0.0 and float(np.max(V1_end[~nz_u])) == 0.0
    alphas = np.maximum(np.max(V0_end[nz_u] / u_full7[nz_u, None], axis=0),
                        np.max(V1_end[nz_u] / u_full7[nz_u, None], axis=0))
    cw_full = alphas[:, None] * u_orb_sums7[None, :] * f_ch_m(M_Q_END) * geom_fin
    cw_nr = alphas[:, None] * u_orb_sums7[None, :] * f_ch_m(M_Q_END - 1) * geom_fin
    tail_split[:, :, 0] += cw_full; tail_split[:, :, 1] += cw_full
    tail_nr[:, :, 0] += cw_nr; tail_nr[:, :, 1] += cw_nr
    print(f"  [2F] ymcore ({tx.active_backend}/{rigor_mode}) 192-col+tail finished in {dt_prop:.2f}s "
          f"(lo={w_lo:.2f}s, hi={w_hi:.2f}s, v_mix=[{min(v_mix):.4f},{max(v_mix):.4f}], cw_max={float(np.max(cw_full)):.2e})",
          flush=True)

    # 2G: Native C++ bitmask short-loop DFS (m=4,6,8) + j=1,3/2 CW tails + fixed-point check!
    t_2g = time.time()
    w_edge50 = M_by_lt[graph.e_lt] * ea * u12 * lam_2ch
    sw_base_v = np.array([c_arr[kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 for kv in range(5)], dtype=np.float64)
    Fch_m_mat = np.zeros((5, 5), dtype=np.float64)
    Fch_s_mat = np.zeros((5, 5), dtype=np.float64)
    for kv in (1, 2, 3, 4):
        Fch_m_mat[kv, :] = Fch_m[kv]
        Fch_s_mat[kv, :] = Fch_s[kv]
    sw_m_m_arr = np.array([1.0, 1.0, sw_m_m[2], sw_m_m[3], sw_m_m[4]], dtype=np.float64)
    sw_m_s_arr = np.array([1.0, 1.0, sw_m_s[2], sw_m_s[3], sw_m_s[4]], dtype=np.float64)

    short_res = graph.short_loops_468(
        w_edge50, sw_base_v, g_nosw, g_sw, Fch_m_mat, Fch_s_mat,
        sw_m_m_arr, sw_m_s_arr, lam12_s_k7, lam_raw_arr, sq4_arr, u3_arr,
    )

    # Build small 2304x2304 matrices for j=1, 3/2 CW tails
    nE = graph.nE
    ns_50 = nE
    state_by_u = [[] for _ in range(256)]
    for i in range(nE): state_by_u[int(graph.e_u[i])].append(i)
    cl1_lookup = {(int(graph.e_bd[i]), int(graph.e_u[i]), int(graph.e_v[i])): i for i in range(nE)}
    e_canon_g0 = np.argmin(graph.G_e, axis=0)  # wait: find first g with G_e[g, e] == canon_rep
    # Match exact e_canon_gs[e][0]
    e_canon_rep_val = np.min(graph.G_e, axis=0)
    e_canon_g0 = np.array([int(np.flatnonzero(graph.G_e[:, e] == e_canon_rep_val[e])[0]) for e in range(nE)], dtype=np.int32)

    def simple_mat(dval, u_j, lam_d):
        m_ = lil_matrix((ns_50, ns_50), dtype=np.float64)
        for i in range(nE):
            ku = int(graph.e_ku[i]); kv = int(graph.e_kv[i]); bd1 = int(graph.e_bd[i])
            wi = M_by_lt[graph.e_lt[i]] * ea * u_j * (lam_d[int(graph.e_spl[i])] ** 0.5)
            sw = c_arr[kv] * (dval ** (2.0 / 3.0)) * ea * u_j / float(dval) * sw_m_arr[kv]
            u_i = int(graph.e_u[i]); v_i = int(graph.e_v[i])
            for j in state_by_u[v_i]:
                if int(graph.e_v[j]) == u_i: continue
                kw = int(graph.e_kv[j]); bd2 = int(graph.e_bd[j])
                m_[i, j] = (wi * g_nosw[kv, ku, kw]) if bd2 == bd1 else (wi * sw * g_sw[kv, ku, kw])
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
        degA = E0.shape[1]; sp = 0.0; cl = 0.0; cur = E0.copy()
        for m in range(1, m_max + 1):
            cur = mat.T @ cur
            if m >= 4 and m % 2 == 0:
                sp += (sum(cur[sids_A[col], col] for col in range(degA)) / 2.0) * f_ch_fn(m)
            if in_bB and m >= 3 and m % 2 == 1:
                for col in range(degA):
                    un = int(graph.e_v[sids_A[col]])
                    for j in in_bB:
                        if int(graph.e_u[j]) == un: continue
                        cl += cur[j, col] * (M_by_lt[graph.e_lt[j]] * ea * u_j * (lam_d[int(graph.e_spl[j])] ** 0.5)) * f_ch_fn(m + 1)
        alpha_c = np.max(cur / u[:, None], axis=0)
        geom_sp = (rt_m ** 2) / (1.0 - rt_m ** 2)
        sp_tail = 0.5 * sum(alpha_c[col] * u[sids_A[col]] for col in range(degA)) * f_ch_fn(m_max) * geom_sp
        cl_tail = 0.0
        if in_bB:
            max_w_last = max(M_by_lt[graph.e_lt[j]] * ea * u_j * (lam_d[int(graph.e_spl[j])] ** 0.5) for j in in_bB)
            u_bB_sum = sum(u[j] for j in in_bB)
            cl_tail = float(np.sum(alpha_c)) * u_bB_sum * max_w_last * f_ch_fn(m_max + 1) * (rt_m / (1.0 - rt_m ** 2))
        return sp + sp_tail, cl + cl_tail

    pure_ge5 = 0.0; max_g_all = max(float(np.max(g_nosw)), float(np.max(g_sw)))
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
        vi = v2i(vpt)
        sids = state_by_u[vi]
        bds_v = sorted(set(int(graph.e_bd[s]) for s in sids))
        bA_id = bds_v[0]; bB_id = bds_v[1] if kv0 >= 2 else -1
        e0_A = [s for s in sids if int(graph.e_bd[s]) == bA_id]
        degA = len(e0_A)
        nk = [int(graph.e_kv[s]) for s in e0_A]

        Sf = short_res[kv0]["Sf"].copy()
        Snr = short_res[kv0]["Snr"].copy()
        cle = short_res[kv0]["cle"].copy()
        clnre = short_res[kv0]["clnre"].copy()

        in_A_es = [cl1_lookup[(bA_id, int(graph.e_v[e0_A[j]]), vi)] for j in range(degA)]
        in_B_es = [(int(graph.e_u[ej]), ej) for ej in range(nE) if bB_id >= 0 and int(graph.e_v[ej]) == vi and int(graph.e_bd[ej]) == bB_id]

        for col in range(degA):
            e0 = e0_A[col]; ec_i = int(graph.e_orb_idx[e0]); gc_ = int(e_canon_g0[e0]); w1_ = int(graph.e_v[e0])
            for jc in range(degA):
                if jc == col: continue
                ej = in_A_es[jc]; ej_c = int(graph.G_e[gc_, ej]); wj = float(w_e_base[ej])
                af = sum((ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj
                         for mc in range(10, M_EXACT + 1, 2)) + tail_split[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                an = sum(ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj
                         for mc in range(10, M_EXACT + 1, 2)) + tail_nr[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                Sf[col, jc] += 0.5 * af; Snr[col, jc] += 0.5 * an
            if bB_id >= 0:
                for uj, ej in in_B_es:
                    if uj == w1_: continue
                    ej_c = int(graph.G_e[gc_, ej]); wj = float(w_e_base[ej])
                    af = sum((ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj
                             for mc in range(10, M_EXACT + 1, 2)) + tail_split[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                    an = sum(ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj
                             for mc in range(10, M_EXACT + 1, 2)) + tail_nr[ec_i, int(graph.e_orb_idx[ej_c]), int(graph.e_req_par[ej_c])] * wj
                    cle[col] += af; clnre[col] += an

        E0 = np.zeros((ns_50, degA), dtype=np.float64)
        for col, sid in enumerate(e0_A): E0[sid, col] = 1.0
        in_bB = [j for j in range(nE) if bB_id >= 0 and int(graph.e_v[j]) == vi and int(graph.e_bd[j]) == bB_id]
        sp1, cl1 = cw_tail_small(mat1, E0, e0_A, in_bB, u1, lam1_s_k7, f_ch_m, m_max=30)
        sp32, _ = cw_tail_small(mat32, E0, e0_A, [], u32, lam32_s_k7, f_ch_m, m_max=20)
        eh = 9.0 * sp1 + 16.0 * sp32 + 2.0 * pure_ge5
        sw_ef = (4.0 * root_odd_fac * (kv0 - 1) * c_by_k[kv0] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0
                 * sw_m_m[kv0] * (float(np.max(g_sw[kv0])) ** 0.5)) if kv0 >= 2 else 0.0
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
                    a, b, c_, d_ = r2
                    def pw(i, j): return 4.0 * root_odd_fac * (Snr[i, j] + Snr[j, i])
                    v2n = (att_pen * att_pen_23 * upg_map[1]) * (pw(a, b) * pw(c_, d_) + pw(a, c_) * pw(b, d_) + pw(a, d_) * pw(b, c_)) + 0.5 * (eh ** 2)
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
    print(f"  [2G] ymcore DFS+multi-cycle: max_rat={max_rat:.5f}, ok_mc={ok_mc} (2G={dt_2g:.2f}s, total S2={dt_s2:.2f}s)", flush=True)
    if assert_ok:
        assert ok_mc
    timings = {"cw": time.time() - t_cw - dt_prop - dt_2g, "prop": dt_prop, "prop_lo": w_lo, "prop_hi": w_hi, "dfs_2g": dt_2g, "s2_total": dt_s2}
    return E_out, cl_out, rho_rig, rho_tail, max_rat, mu2_req, mu2_2nd_req, mu1_req, max_p_act, max_vis, timings


def main():
    ap = argparse.ArgumentParser(description="High-speed certified 4D SU(2) beta contraction runner (ymcore)")
    ap.add_argument("--beta", type=float, default=1.022)
    ap.add_argument("--c4", type=float, default=None)
    ap.add_argument("--c3", type=float, default=None)
    ap.add_argument("--c2", type=float, default=None)
    ap.add_argument("--m43", type=float, default=None)
    ap.add_argument("--m32", type=float, default=None)
    ap.add_argument("--m22", type=float, default=None)
    ap.add_argument("--p-act-cap", type=float, default=None)
    ap.add_argument("--th-mc", type=float, default=0.408)
    ap.add_argument("--th43", type=float, default=0.55)
    ap.add_argument("--th32", type=float, default=0.40)
    ap.add_argument("--a-kp", type=float, default=0.0002)
    ap.add_argument("--m-exact", type=int, default=None)
    ap.add_argument("--m-q-end", type=int, default=140)
    ap.add_argument("--n-sub-iv", type=int, default=2400)
    ap.add_argument("--dmax", type=int, default=11)
    ap.add_argument("--dmax-v", type=int, default=13)
    ap.add_argument("--no-exact-k4-std", action="store_true")
    ap.add_argument("--exact-k4-std-mode", type=int, default=None)
    ap.add_argument("--solve-mu-iters", type=int, default=1)
    ap.add_argument("--backend", choices=["auto", "cpu", "metal"], default="auto")
    ap.add_argument("--mode", choices=["cert-gpu", "cert-cpu", "explore"], default="cert-gpu")
    ap.add_argument("--cache-dir", type=str, default=str(_ROOT.parent / ".scratch" / "ymcore_cache"))
    ap.add_argument("--no-bfs-reorder", action="store_true")
    ap.add_argument("--json-out", type=str, default=None)
    ap.add_argument("--lean-out", type=str, default=None)
    args = ap.parse_args()

    # Load preset parameters for beta=1.020 vs beta=1.022 unless overridden
    is_1020 = abs(args.beta - 1.020) < 1e-6
    c4 = args.c4 if args.c4 is not None else (1.128 if is_1020 else 1.122)
    c3 = args.c3 if args.c3 is not None else (1.075 if is_1020 else 1.073)
    c2 = args.c2 if args.c2 is not None else (0.395 if is_1020 else 0.391)
    m43 = args.m43 if args.m43 is not None else (1.0095 if is_1020 else 1.0072)
    m32 = args.m32 if args.m32 is not None else (1.0460 if is_1020 else 1.0440)
    m22 = args.m22 if args.m22 is not None else 1.0155
    p_act_cap = args.p_act_cap if args.p_act_cap is not None else (0.2750 if is_1020 else 0.2825)
    m_exact = args.m_exact if args.m_exact is not None else (34 if is_1020 else 38)
    if args.exact_k4_std_mode is not None:
        use_exact_k4_std = args.exact_k4_std_mode
    else:
        use_exact_k4_std = 0 if (args.no_exact_k4_std or is_1020) else 1

    t_all = time.time()
    ymcore.init(0)
    st = ymcore.self_test()
    print("=" * 78, flush=True)
    print(f"ymcore certified 4D SU(2) runner (beta={args.beta}, mode={args.mode}, "
          f"P-cores={st['pcore_threads']}, metal={st['metal_device']} ok={st['metal_ok']})", flush=True)
    print("=" * 78, flush=True)

    (max_eta, om1_ex, om2_ex_ratio, cm_BL), t_s0 = verify_section_0()
    lam12_lt, lam1_lt, lam32_lt, sq4_arr, u3_arr, max_iv_def, t_s1 = compute_section_1_fast(
        args.beta, K=7, use_iv=True, n_sub_iv=args.n_sub_iv,
    )

    t_g0 = time.time()
    graph = ymcore.SymGraph.hypercube_no8(
        L=4, mem_depth=7, cache_dir=args.cache_dir, reorder_bfs=(not args.no_bfs_reorder),
    )
    t_geom = time.time() - t_g0
    print(f"  [geom] ymcore B_4 no-8-ALL ({graph.n_orb7:,d} orbits, {graph.nnz7:,d} edges, "
          f"coset={graph.coset_block_size}, bfs={graph.reordered_bfs}, cached={graph.loaded_from_cache}) in {t_geom:.3f}s",
          flush=True)

    tx = ymcore.TransferEngine(graph, backend=args.backend)

    # Load initial MU tables (100% self-contained, zero dependency on archived scripts)
    if is_1020:
        MU2, MU2_2ND, MU1 = default_mu_cert_102(scale=1.00)
    else:
        MU2, MU2_2ND, MU1 = default_mu_cert_1022(scale=1.0, scale_2nd=1.0)

    C_TUP = (c4, c3, c2)
    M_TUP = (m43, m43, m32, m22)
    A_KP = args.a_kp

    converged = False
    for it_mu in range(args.solve_mu_iters):
        E_out, cl_out, rho_rig, rho_tail, max_rat, mu2_r, mu2_2_r, mu1_r, max_p_act, max_vis, t2 = run_section_2_fast(
            args.beta, C_TUP, M_TUP, A_KP, args.th_mc, p_act_cap, MU2, MU2_2ND, MU1,
            om1_ex, om2_ex_ratio, cm_BL, lam12_lt, lam1_lt, lam32_lt, sq4_arr, u3_arr,
            graph, tx, M_EXACT=m_exact, M_Q_END=args.m_q_end, rigor_mode=args.mode, assert_ok=False,
        )
        if max_rat <= 1.0 and max_p_act <= p_act_cap and max_vis < 1.0 and rho_tail < 1.0:
            converged = True
            break
        if rho_tail >= 0.990:
            break
        if it_mu < args.solve_mu_iters - 1:
            r2 = np.where(MU2 > 0, mu2_r / np.maximum(1e-12, MU2), 1.0)
            r22 = np.where(MU2_2ND > 0, mu2_2_r / np.maximum(1e-12, MU2_2ND), 1.0)
            r1 = np.where(MU1 > 0, mu1_r / np.maximum(1e-12, MU1), 1.0)
            MU2 = np.where(MU2 > 0, mu2_r * np.power(np.maximum(1.0, r2), 1.25) * 1.003, 0.0)
            MU2_2ND = np.where(MU2_2ND > 0, mu2_2_r * np.power(np.maximum(1.0, r22), 1.25) * 1.006, 0.0)
            MU1 = np.where(MU1 > 0, mu1_r * np.power(np.maximum(1.0, r1), 1.25) * 1.003, 0.0)
            if max_p_act > p_act_cap:
                p_act_cap = round(max_p_act + 0.002, 4)

    assert converged, f"Section 2 failed to close at beta={args.beta}: rho_tail={rho_tail:.5f}, max_rat={max_rat:.5f}"

    # Section 3: Native C++20 exact GMP 6j^2 solver
    s3 = ymcore.section3_solve(
        args.beta, M_TUP, C_TUP,
        (E_out[4], E_out[3], E_out[2]), (cl_out[4], cl_out[3], cl_out[2]),
        max_eta, a_kp=A_KP, th43=args.th43, th32=args.th32,
        dmax=args.dmax, dmax_v=args.dmax_v,
        use_exact_k4_std=use_exact_k4_std, full_audit=True, exact_gmp_6j=True,
    )
    print(f"  [3] ymcore exact GMP 6j^2 (DMAX={args.dmax}, exact_std={use_exact_k4_std}) in {s3['wall_sec']:.2f}s: "
          f"std4_ub={s3['std4_ub']:.4f}, core_max={s3['core_max']:.5f}, audit_37_max={s3['audit_37_max']:.5f} "
          f"({s3['audit_37_worst'][0]}), kt={s3['kt_verified']}, ok_M={s3['ok_M']}", flush=True)
    assert s3["converged"] and s3["kt_verified"] and s3["ok_M"] and s3["core_max"] < 1.0 and s3["audit_37_max"] < 1.0

    # Section 4: Native C++20 Gate-1 controls
    ctrl = ymcore.section4_controls(args.beta, C_TUP)
    print(f"  [4] ymcore Gate-1 controls in {ctrl['wall_sec']:.3f}s: exact_su2={tuple(round(x, 4) for x in ctrl['exact_su2_bare'])}, "
          f"ab43_inf={ctrl['global_inf_ab43']:.5f} > 1.0", flush=True)

    wall_total = time.time() - t_all
    summary = {
        "beta": args.beta,
        "backend": tx.active_backend,
        "rigor_mode": args.mode,
        "credits": list(C_TUP),
        "M_used": list(M_TUP),
        "M_req": list(s3["M_req"]),
        "a_kp": A_KP,
        "th_mc": args.th_mc,
        "p_act": max_p_act,
        "p_act_cap": p_act_cap,
        "max_vis": max_vis,
        "use_iv": True,
        "max_iv_lp_deficit": max_iv_def,
        "m_exact": m_exact,
        "rho_rig": rho_rig,
        "rho_tail": rho_tail,
        "max_rat": max_rat,
        "E": {"E4": E_out[4], "E3": E_out[3], "E2": E_out[2]},
        "cl": {"cl4": cl_out[4], "cl3": cl_out[3], "cl2": cl_out[2]},
        "std4_ub_exact_6j2": s3["std4_ub"],
        "core_5": s3["core_5"],
        "core_max": s3["core_max"],
        "audit_37_max": s3["audit_37_max"],
        "audit_37_worst": s3["audit_37_worst"],
        "dmax": args.dmax,
        "controls": {k: v for k, v in ctrl.items() if k != "wall_sec"},
        "timings_sec": {
            "section_0": round(t_s0, 3),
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
    if args.lean_out:
        export_lean_certificate(summary, args.lean_out)

    print("=" * 78, flush=True)
    print(f"YMCORE CERTIFIED SUMMARY (beta={args.beta}, backend={tx.active_backend}, mode={args.mode}):", flush=True)
    print(f"  credits        : c = {C_TUP}", flush=True)
    print(f"  link norms     : M_req = {tuple(round(x, 5) for x in s3['M_req'])} <= M_used = {M_TUP}", flush=True)
    print(f"  no-8-ALL (dir) : rho = {rho_rig:.5f}, rho_tail = {rho_tail:.5f} < 1, max_rat = {max_rat:.5f} <= 1", flush=True)
    print(f"  Wigner 6j^2    : core_max = {s3['core_max']:.5f} < 1, audit_37_max = {s3['audit_37_max']:.5f} < 1", flush=True)
    print(f"  Gate-1 control : U(1) diverges, Abelianized K4&K3 global inf >= {ctrl['global_inf_ab43']:.5f} > 1", flush=True)
    print(f"  TOTAL WALL TIME: {wall_total:.2f}s  (breakdown: {summary['timings_sec']})", flush=True)
    print("=" * 78, flush=True)

    tx.close()
    graph.close()


if __name__ == "__main__":
    main()
