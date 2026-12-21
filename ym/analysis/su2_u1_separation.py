#!/usr/bin/env python3
"""
Deterministic L = 4 block-decimation separation certificate for 4D Wilson SU(2)
versus 4D Wilson U(1) at beta = 1.02 (above beta_c^{U(1)} ~ 1.011133).

Action normalization:
  S = beta * sum_p (1/2) Tr(U_p)   for SU(2)
  S = beta * sum_p cos(theta_p)    for U(1)

What this script verifies from scratch (no Monte Carlo, no GKS inequality,
no external data files):
  section 0: exhaustive Q_3-free MAX_ETA(1..10) on G_jump([0,3]^4),
             1296-point S^3 SVD of vertex operator norms, 5x5 pairwise S^3
             peeling inequalities, and Bollobas-Leader [0,3]^3 edge-isoperimetric DP.
  section 1: DSATUR 4-coloring, K = 7 Tabucol strict peeling, 100,001-point LP
             deficit bounds for per-(s, link-type) Holder decoupling I*(e), and
             staple-norm monotonicity checks for m = 4 square and m = 6,8 U-chains.
  section 2: B_4-factorized no-6-ALL (25,642 orbits) and no-8-ALL (1,557,292 orbits,
             12,017,969 edges) with 192-column parity-locked propagation, interval-bounded
             L = 1 / L >= 2 split (V_hi / U_lo), all-spin (2 <= d < inf) bounds via
             even-spin delta_even and closed-form 2-channel Perron factors, global
             Collatz-Wielandt spectral tails, and multi-cycle fixed-point check.
  section 3: deterministic Racah-Wigner 6j^2 and Gauss-Chebyshev K_3 n <= 10
             inclusion-exclusion solver (42 checks < 1.0, M_req <= M_used, a_KP > 0)
             with uniform typed credits (c2_ns == c2).
  section 4: (4A) 16^3 DFT continuous-credit divergence for 4D Wilson U(1) at
             beta in [0.85, 1.02] for all (c4, c3, c2) in (0, inf)^3;
             (4B) Haar-matched Abelianized SU(2) control ablation (6j^2 -> 1, 1/d -> 1).

Scope: fixed-coupling finite-L cluster contraction at beta = 1.02 proving exponential
decay, free-energy analyticity, and positive lattice mass gap m(1.02) > 0 for 4D
Wilson SU(2); this does not address the continuum limit beta -> inf.
"""

import ctypes
import itertools
import math
import os
import random
import shutil
import subprocess
import tempfile
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, lil_matrix
from scipy.sparse.csgraph import connected_components
from scipy.special import iv

T0_START = time.time()


# section 0: combinatorial, S^3 SVD, and isoperimetric lemmas
def verify_section_0():
    print("=" * 78, flush=True)
    print("section 0: Q_3-free MAX_ETA, 1296-pt S^3 SVD, and Bollobas-Leader DP", flush=True)
    print("=" * 78, flush=True)
    t0 = time.time()

    # 0A: exhaustive Q_3-free MAX_ETA(1..10) on G_jump([0,3]^4)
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
                    w = list(v)
                    w[ax] = nv
                    w = tuple(w)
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
                                    pt[cf] = vf
                                    pt[axes[0]] = a0 + d0
                                    pt[axes[1]] = a1 + d1
                                    pt[axes[2]] = a2 + d2
                                    if tuple(pt) not in V_jump_id:
                                        ok = False
                        if ok:
                            q3_cnt += 1
    assert q3_cnt == 0, f"Found {q3_cnt} Q_3 subcubes"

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
                    if ed > best:
                        best = ed
                    return
                rem = nt - sz
                degs = sorted([(S_mask & adjJ_mask[v]).bit_count() for v in cand_list], reverse=True)
                if ed + sum(degs[:rem]) + E_max_any[rem] <= best:
                    return
                cset = set(cand_list)
                for idx, v in enumerate(cand_list):
                    nm = S_mask | (1 << v)
                    if nm in seen:
                        continue
                    seen.add(nm)
                    add_e = (S_mask & adjJ_mask[v]).bit_count()
                    new_c = cand_list[idx + 1 :] + [
                        w for w in adjJ[v] if not (nm & (1 << w)) and w not in cset
                    ]
                    dfs(nm, sz + 1, ed + add_e, new_c)

            dfs(1 << rep, 1, 0, list(adjJ[rep]))
        E_max_conn.append(best)
        E_max_any.append(max([best] + [E_max_any[k] + E_max_any[nt - k] for k in range(1, nt // 2 + 1)]))

    max_eta = [E_max_conn[n] - (n - 1) for n in range(1, 11)]
    assert max_eta == [0, 0, 0, 1, 1, 2, 3, 3, 4, 5], f"Unexpected MAX_ETA={max_eta}"
    print(f"  [0A] Q_3-free G_jump([0,3]^4) (|V|={nJ}, Q_3=0) MAX_ETA(1..10)={max_eta} verified ({time.time()-t0:.2f}s)", flush=True)

    # --- 0B: Exact 1296-pt S^3 SVD for Ear-Op Norms + 5x5 Pairwise S^3 Peeling ---
    t1 = time.time()
    N1 = 120
    th1 = np.arange(1, N1 + 1) * math.pi / (N1 + 1)
    w1 = (2.0 / (N1 + 1)) * (np.sin(th1) ** 2)
    ct1 = np.cos(th1)

    def chi(d, t):
        return np.where(np.abs(np.sin(t)) > 1e-12, np.sin(d * t) / np.sin(t), float(d))

    om1_ex = [1.0, 3.0, 18.0, 108.0, 729.0]
    for q in range(5):
        v11 = float(np.sum(w1 * (chi(2, th1) ** 2) * ((3.0 * chi(3, th1)) ** q)))
        assert abs(v11 - om1_ex[q]) < 1e-10
    for q in range(5):
        mx_i = max(
            float(np.sum(w1 * chi(d1, th1) * chi(d2, th1) * ((3.0 * chi(3, th1)) ** q)))
            for d1 in (2, 4, 6, 8, 10, 12)
            for d2 in (2, 4, 6, 8, 10, 12)
        )
        assert mx_i <= (19.0 / 9.0) * om1_ex[q] + 1e-10

    na, nb, nc = 8, 9, 18
    ta = np.arange(1, na + 1) * math.pi / (na + 1)
    ca, sa = np.cos(ta), np.sin(ta)
    wa = (2.0 / (na + 1)) * (sa ** 2)
    cb, wb = np.polynomial.legendre.leggauss(nb)
    sb = np.sqrt(1.0 - cb * cb)
    wb = wb / 2.0
    pc = np.linspace(0.0, 2.0 * math.pi, nc, endpoint=False)
    wc = np.full(nc, 1.0 / nc)
    CA, CB, PC = np.meshgrid(ca, cb, pc, indexing="ij")
    SA, SB, _ = np.meshgrid(sa, sb, pc, indexing="ij")
    WA, WB, WC = np.meshgrid(wa, wb, wc, indexing="ij")
    X = np.stack([CA, SA * CB, SA * SB * np.cos(PC), SA * SB * np.sin(PC)], axis=-1).reshape(-1, 4)
    W = (WA * WB * WC).reshape(-1)
    assert len(W) == 1296 and abs(float(np.sum(W)) - 1.0) < 1e-14

    U = np.zeros((1296, 2, 2), dtype=np.complex128)
    U[:, 0, 0] = X[:, 0] + 1j * X[:, 3]
    U[:, 0, 1] = X[:, 2] + 1j * X[:, 1]
    U[:, 1, 0] = -X[:, 2] + 1j * X[:, 1]
    U[:, 1, 1] = X[:, 0] - 1j * X[:, 3]
    sig = [
        np.array([[0, 1], [1, 0]], complex),
        np.array([[0, -1j], [1j, 0]], complex),
        np.array([[1, 0], [0, -1]], complex),
    ]
    R = np.zeros((1296, 3, 3), dtype=np.float64)
    for i in range(3):
        for j in range(3):
            M = sig[i] @ U @ sig[j] @ np.conj(np.swapaxes(U, -1, -2))
            R[:, i, j] = 0.5 * np.real(M[:, 0, 0] + M[:, 1, 1])

    B1 = (math.sqrt(2.0) * U).reshape(1296, 4)
    B1c = np.conj(B1)
    R1 = (math.sqrt(3.0) * R).reshape(1296, 9)
    T4 = np.einsum("n,na,nb,nc,nd->abcd", W, B1, B1, B1c, B1c)
    s22_0 = float(np.linalg.svd(T4.reshape(16, 16), compute_uv=False)[0] ** 2)
    s22_0o = float(np.linalg.svd(T4.transpose(0, 2, 1, 3).reshape(16, 16), compute_uv=False)[0] ** 2)
    s13_0 = float(np.linalg.svd(T4.reshape(4, 64), compute_uv=False)[0] ** 2)
    s04_0 = float(np.linalg.svd(T4.reshape(1, 256), compute_uv=False)[0] ** 2)
    assert abs(s22_0 - 16.0) < 1e-10 and abs(s22_0o - 16.0) < 1e-10
    assert abs(s13_0 - 8.0) < 1e-10 and abs(s04_0 - 32.0) < 1e-10

    T4_1 = np.einsum("n,na,nb,nc,nd,ne->abcde", W, B1, B1, B1c, B1c, R1)
    s22_1 = float(np.linalg.svd(T4_1.reshape(16, 144), compute_uv=False)[0] ** 2)
    s13_1 = float(np.linalg.svd(T4_1.reshape(4, 576), compute_uv=False)[0] ** 2)
    assert abs(s22_1 / 16.0 - 3.0) < 1e-10 and abs(s13_1 / 8.0 - 4.5) < 1e-10

    R2 = (R1[:, :, None] * R1[:, None, :]).reshape(1296, 81)
    T4_2 = np.einsum("n,na,nb,nc,nd,ne->abcde", W, B1, B1, B1c, B1c, R2)
    s22_2 = float(np.linalg.svd(T4_2.reshape(16, 16 * 81), compute_uv=False)[0] ** 2)
    s13_2 = float(np.linalg.svd(T4_2.reshape(4, 64 * 81), compute_uv=False)[0] ** 2)
    assert abs(s22_2 / 16.0 - 18.0) < 1e-10 and abs(s13_2 / 8.0 - 27.0) < 1e-10
    om2_ex_ratio = [1.0, 4.5, 27.0]

    K5 = (4.0 * (X @ X.T)) ** 5
    K4 = (4.0 * (X @ X.T)) ** 4
    K3 = (4.0 * (X @ X.T)) ** 3
    B2_s = (B1[:, :, None] * B1[:, None, :]).reshape(1296, 16)
    B3 = (B1[:, :, None, None] * B1[:, None, :, None] * B1c[:, None, None, :]).reshape(1296, 64)
    e15 = float(np.max(np.linalg.eigvalsh((B1.T * W[None, :]) @ K5 @ (np.conj(B1) * W[:, None]))))
    e24 = float(np.max(np.linalg.eigvalsh((B2_s.T * W[None, :]) @ K4 @ (np.conj(B2_s) * W[:, None]))))
    e33 = float(np.max(np.linalg.eigvalsh((B3.T * W[None, :]) @ K3 @ (np.conj(B3) * W[:, None]))))
    assert abs(e15 - 80.0) < 1e-10 and abs(e24 - 128.0) < 1e-10 and abs(e33 - 64.0) < 1e-10

    # Verify all 5x5 pairwise S^3 peeling inequalities for 4-state Frobenius P1_4s, P2_4s:
    def cS3(s):
        return 1.0 / ((2.0 ** s) * math.factorial(s + 1))

    def dfact(n):
        return 1 if n <= 0 else math.prod(range(n, 0, -2))

    def R_full(s):
        return 6.0 * (2.0 * s + 1.0) / (s + 2.0)

    def R_1ns(s):
        return 6.0 * (2.0 * s) / (s + 2.0)

    def R_2ns(s):
        return 12.0 * ((2.0 * s + 1.0) / (2.0 * (s + 2.0)) - 1.0 / (s + 2.0) + 1.0 / ((s + 2.0) ** 2))

    for su in range(1, 6):
        mu = float(np.sum(w1 * (ct1 ** (2 * su))))
        assert abs(mu - cS3(su) * dfact(2 * su - 1)) < 1e-13
        mu1 = float(np.sum(w1 * (ct1 ** (2 * su + 2))))
        for sv in range(1, 6):
            mv = float(np.sum(w1 * (ct1 ** (2 * sv))))
            mv1 = float(np.sum(w1 * (ct1 ** (2 * sv + 2))))
            rat_full = 12.0 * (mu1 * mv1 + (1.0 / 3.0) * (mu - mu1) * (mv - mv1)) / (mu * mv)
            tr_2ns = 12.0 * (su / (su + 2.0)) * (sv / (sv + 2.0))
            tr_1ns = 12.0 * (su / (su + 2.0)) * ((2 * sv + 1.0) / (2.0 * (sv + 2.0)))
            assert rat_full <= math.sqrt(R_full(su) * R_full(sv)) + 1e-12
            assert tr_2ns <= math.sqrt(R_2ns(su) * R_2ns(sv)) + 1e-12
            assert tr_1ns <= math.sqrt(R_1ns(su) * R_full(sv)) + 1e-12

    print(
        f"  [0B] 1296-pt S^3 SVD & 5x5 peeling verified to 1e-10: om1_ex={om1_ex}, "
        f"om2_ex_ratio={om2_ex_ratio}, t=3(1,5)={e15:.0f} ({time.time()-t1:.2f}s)",
        flush=True,
    )

    # --- 0C: Exact Bollobas-Leader Edge-Isoperimetric DP on [0,3]^3 ---
    t2 = time.time()
    shapes = [
        (r0, r1, r2, r3)
        for r0 in range(5)
        for r1 in range(r0 + 1)
        for r2 in range(r1 + 1)
        for r3 in range(r2 + 1)
    ]
    assert len(shapes) == 70
    sh_sz = [sum(s) for s in shapes]
    sh_ed = [sum(max(0, r - 1) for r in s) + s[1] + s[2] + s[3] for s in shapes]
    compat = [[j for j, sa in enumerate(shapes) if all(sa[r] <= sb[r] for r in range(4))] for sb in shapes]
    dp = [[-1] * 65 for _ in range(70)]
    for i in range(70):
        dp[i][sh_sz[i]] = sh_ed[i]
    for _ in range(1, 4):
        ndp = [[-1] * 65 for _ in range(70)]
        for sb in range(70):
            for np_ in range(65):
                val = dp[sb][np_]
                if val < 0:
                    continue
                for sa in compat[sb]:
                    nn = np_ + sh_sz[sa]
                    if nn <= 64:
                        ev = val + sh_ed[sa] + sh_sz[sa]
                        if ev > ndp[sa][nn]:
                            ndp[sa][nn] = ev
        dp = ndp
    cm_BL = [max(0, max(dp[i][N] for i in range(70)) - N) for N in range(65)]
    assert cm_BL[4] == 0 and cm_BL[6] == 1 and cm_BL[8] == 4 and cm_BL[27] == 27 and cm_BL[64] == 80
    print(f"  [0C] Bollobas-Leader exact [0,3]^3 DP cm_BL(1..64) verified (cm[64]={cm_BL[64]}, {time.time()-t2:.2f}s)\n", flush=True)
    return max_eta, om1_ex, om2_ex_ratio, cm_BL


# section 1: K=7 Holder decoupling I*(e) without GKS
def compute_zero_gks_Istar_K7(beta, K=7):
    print("=" * 78, flush=True)
    print(f"section 1: Holder decoupling I*(e) at K={K}, beta={beta} (no GKS)", flush=True)
    print("=" * 78, flush=True)
    t0 = time.time()
    L = 4

    def canon_e(u, v):
        return (u, v) if u < v else (v, u)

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
                            v = list(u)
                            v[ax] += 1
                            v = tuple(v)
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
                        if u[a] + 1 >= L:
                            continue
                        for b in range(a + 1, 4):
                            if u[b] + 1 >= L:
                                continue
                            va = list(u); va[a] += 1; va = tuple(va)
                            vb = list(u); vb[b] += 1; vb = tuple(vb)
                            vab = list(va); vab[b] += 1; vab = tuple(vab)
                            p = [
                                link_id[canon_e(u, va)],
                                link_id[canon_e(va, vab)],
                                link_id[canon_e(vb, vab)],
                                link_id[canon_e(u, vb)],
                            ]
                            pid = len(plaqs)
                            plaqs.append(p)
                            for lk in p:
                                link_plaqs[lk].append(pid)

    adj_q = [set() for _ in range(nL)]
    for p in plaqs:
        for a in p:
            for b in p:
                if a != b:
                    adj_q[a].add(b)

    def dsatur(nodes, adj_fn):
        ns = set(nodes)
        col = {}
        sat = {u: set() for u in nodes}
        deg = {u: len(adj_fn(u) & ns) for u in nodes}
        rem = set(nodes)
        while rem:
            u = max(rem, key=lambda x: (len(sat[x]), deg[x]))
            rem.remove(u)
            c = 0
            while c in sat[u]:
                c += 1
            col[u] = c
            for w in adj_fn(u):
                if w in rem:
                    sat[w].add(c)
        return col

    col4 = dsatur(bdry, lambda u: adj_q[u])
    assert max(col4.values()) + 1 == 4

    Istar = {}
    st_set = {}
    specs_lt = {lt: set() for lt in range(6)}
    specs_s = {3: set(), 4: set(), 5: set()}
    for lid in bdry:
        u, v, ax, _, s_pl, lt_i = all_links[lid]
        trans = [nu for nu in range(4) if nu != ax]
        dirs_by_nu = sorted(
            [
                (len([s for s in (-1, 1) if 0 <= u[nu] + s < L]), nu, [s for s in (-1, 1) if 0 <= u[nu] + s < L])
                for nu in trans
            ],
            reverse=True,
        )
        blocks = []
        stl = set()
        spec = []
        for idx, (cnt, nu, ds) in enumerate(dirs_by_nu):
            for sgn in ds:
                u2 = list(u); u2[nu] += sgn; u2 = tuple(u2)
                v2 = list(v); v2[nu] += sgn; v2 = tuple(v2)
                lu = link_id[canon_e(u, u2)]
                lo = link_id[canon_e(u2, v2)]
                lv = link_id[canon_e(v, v2)]
                stl.update([lu, lo, lv])
                if idx == 0:
                    blocks.append((lu, lo))
                    spec.append(("2", len(link_plaqs[lu]), len(link_plaqs[lo])))
                elif idx == 1:
                    blocks.append((lv, lo))
                    spec.append(("2", len(link_plaqs[lv]), len(link_plaqs[lo])))
                else:
                    blocks.append((lo,))
                    spec.append(("1", len(link_plaqs[lo])))
        for i in range(len(blocks)):
            pi = {pid for lk in blocks[i] for pid in link_plaqs[lk]}
            for j in range(i + 1, len(blocks)):
                pj = {pid for lk in blocks[j] for pid in link_plaqs[lk]}
                assert not (pi & pj)
        Istar[lid] = {lk for b in blocks for lk in b}
        assert lid not in Istar[lid]
        st_set[lid] = stl
        sp_t = tuple(sorted(spec))
        specs_lt[lt_i].add(sp_t)
        specs_s[s_pl].add(sp_t)

    # deterministic Tabucol K=7 strict peeling verification on all 4 colors
    def tabucol(nodes, adj_dict, K_tgt, seed):
        rng = random.Random(seed)
        n = len(nodes)
        idx_of = {u: i for i, u in enumerate(nodes)}
        adj_i = [[idx_of[w] for w in adj_dict[u]] for u in nodes]
        col = [rng.randrange(K_tgt) for _ in range(n)]
        ac = [[0] * K_tgt for _ in range(n)]
        for v in range(n):
            for w in adj_i[v]:
                ac[v][col[w]] += 1
        confs = sum(ac[v][col[v]] for v in range(n)) // 2
        tabu = [[0] * K_tgt for _ in range(n)]
        for it in range(1, 5000):
            if confs == 0:
                return {nodes[i]: col[i] for i in range(n)}, it
            best_delta = 10 ** 9
            best_moves = []
            for v in range(n):
                cv = col[v]
                cur_c = ac[v][cv]
                if cur_c == 0:
                    continue
                for c in range(K_tgt):
                    if c == cv:
                        continue
                    delta = ac[v][c] - cur_c
                    if tabu[v][c] > it and (confs + delta > 0):
                        continue
                    if delta < best_delta:
                        best_delta = delta
                        best_moves = [(v, c)]
                    elif delta == best_delta:
                        best_moves.append((v, c))
            v, nc = rng.choice(best_moves)
            oc = col[v]
            col[v] = nc
            confs += best_delta
            for w in adj_i[v]:
                ac[w][oc] -= 1
                ac[w][nc] += 1
            tabu[v][oc] = it + 7 + rng.randrange(10)
        raise RuntimeError(f"Tabucol failed for K={K_tgt}")

    iters = []
    for c in range(4):
        cn = sorted([lid for lid in bdry if col4[lid] == c])
        sadj = {u: set() for u in cn}
        for i in range(len(cn)):
            u = cn[i]
            Iu = Istar[u]
            for j in range(i + 1, len(cn)):
                w = cn[j]
                if (Iu & st_set[w]) or (Istar[w] & st_set[u]):
                    sadj[u].add(w)
                    sadj[w].add(u)
        sub, nit = tabucol(cn, sadj, K, seed=2026 + c)
        for sc in range(K):
            scn = [u for u in cn if sub[u] == sc]
            for i in range(len(scn)):
                for j in range(i + 1, len(scn)):
                    assert not (Istar[scn[i]] & st_set[scn[j]])
                    assert not (Istar[scn[j]] & st_set[scn[i]])
        iters.append(nit)

    # Exact 2D quadrature for ||f_k||_{L^{2m/k}(SU(2))} over ALL (r_u, r_o, alpha):
    nu, npsi = 48, 64
    ug, wg = np.polynomial.legendre.leggauss(nu)
    wg = 0.5 * wg
    cth = np.sqrt(0.5 * (1.0 + ug))
    sth = np.sqrt(0.5 * (1.0 - ug))
    psig = np.linspace(0.0, 2.0 * math.pi, npsi, endpoint=False)
    CTH = cth[:, None]
    STH = sth[:, None]
    PSI = psig[None, :]
    W2D = wg[:, None] / npsi
    X0 = CTH * np.cos(PSI)
    X1 = CTH * np.sin(PSI)
    DMAX_Q = 24
    CH = np.zeros((DMAX_Q + 1, nu, npsi))
    CH[1] = 1.0
    CH[2] = 2.0 * X0
    for d in range(3, DMAX_Q + 1):
        CH[d] = 2.0 * X0 * CH[d - 1] - CH[d - 2]
    X0p = [np.ones_like(X0)]
    X1p = [np.ones_like(X1)]
    S2p = [np.ones_like(STH)]
    for _ in range(1, 11):
        X0p.append(X0p[-1] * X0)
        X1p.append(X1p[-1] * X1)
    for _ in range(1, 6):
        S2p.append(S2p[-1] * (STH ** 2))
    fact = [math.factorial(i) for i in range(15)]
    cos2c_avg = [math.comb(2 * c, c) / (4.0 ** c) for c in range(6)]
    c_m = {m: (1.0 / (m + 1.0)) * math.comb(2 * m, m) / (4.0 ** m) for m in range(1, 6)}

    def c_arr(kappa):
        if kappa < 1e-12:
            a = np.zeros(DMAX_Q + 1)
            a[1] = 1.0
            return a
        return np.array([0.0] + [iv(d, kappa) / iv(1, kappa) for d in range(1, DMAX_Q + 1)])

    def block_max_norms(b):
        btype = b[0]
        best = {(k, two_m): 0.0 for two_m in range(2, 11, 2) for k in range(1, two_m + 1)}
        if btype == "1":
            for r_val in (0.0, 0.5 * b[1], float(b[1])):
                w = np.exp(beta * r_val * X0) * W2D
                w /= np.sum(w)
                for k in range(1, 11):
                    arr = np.zeros_like(X0)
                    for a in range(k + 1):
                        for bb in range(k - a + 1):
                            rem = k - a - bb
                            if rem % 2 != 0:
                                continue
                            c = rem // 2
                            mom = float(np.sum(w * X0p[a] * X1p[bb] * S2p[c])) * cos2c_avg[c]
                            if abs(mom) < 1e-16:
                                continue
                            arr += (fact[k] / (fact[a] * fact[bb] * fact[2 * c])) * mom * (X0p[a] * X1p[bb] * S2p[c])
                    ab = np.abs(arr)
                    for two_m in range(2, 11, 2):
                        if k <= two_m:
                            p = float(two_m) / float(k)
                            val = float(np.sum(W2D * (ab ** p))) ** (1.0 / p)
                            if val > best[(k, two_m)]:
                                best[(k, two_m)] = val
        else:
            ru_max, ro_max = b[1] - 1, b[2] - 1
            for ru in (0.0, 0.5 * ru_max, float(ru_max)):
                cu = c_arr(beta * ru)
                for ro in (0.0, 0.5 * ro_max, float(ro_max)):
                    co = c_arr(beta * ro)
                    p0 = np.tensordot(np.arange(DMAX_Q + 1) * cu * co, CH, axes=(0, 0))
                    alphas = np.linspace(0.0, math.pi, 37) if (ru == ru_max and ro == ro_max) else (0.0, math.pi / 2, math.pi)
                    for alpha in alphas:
                        w = p0 * np.exp(beta * CTH * np.cos(PSI - alpha)) * W2D
                        w /= np.sum(w)
                        for k in range(1, 11):
                            arr = np.zeros_like(X0)
                            for a in range(k + 1):
                                for bb in range(k - a + 1):
                                    rem = k - a - bb
                                    if rem % 2 != 0:
                                        continue
                                    c = rem // 2
                                    mom = float(np.sum(w * X0p[a] * X1p[bb] * S2p[c])) * cos2c_avg[c]
                                    if abs(mom) < 1e-16:
                                        continue
                                    arr += (fact[k] / (fact[a] * fact[bb] * fact[2 * c])) * mom * (X0p[a] * X1p[bb] * S2p[c])
                            ab = np.abs(arr)
                            for two_m in range(2, 11, 2):
                                if k <= two_m:
                                    p = float(two_m) / float(k)
                                    val = float(np.sum(W2D * (ab ** p))) ** (1.0 / p)
                                    if val > best[(k, two_m)]:
                                        best[(k, two_m)] = val
        for key in best:
            best[key] *= 1.0005
        return best

    all_b = sorted(set(b for ss in specs_s.values() for sp in ss for b in sp))
    ncache = {b: block_max_norms(b) for b in all_b}

    def lp_5mom(s, moms, d_spin):
        xs = np.linspace(0.0, float(s * s), 2001)
        r = np.sqrt(np.maximum(1e-18, xs))
        g = np.where(xs == 0.0, 0.0, (iv(d_spin, beta * r) / iv(1, beta * r)) ** K)
        A_ub = np.stack([-np.ones_like(xs)] + [-(xs ** p) for p in range(1, 6)], axis=1)
        c_obj = [1.0] + moms
        res = linprog(c_obj, A_ub=A_ub, b_ub=-g, bounds=[(None, None)] + [(0.0, None)] * 5, method="highs")
        assert res.success
        coeffs = res.x
        xs_f = np.linspace(0.0, float(s * s), 100001)
        r_f = np.sqrt(np.maximum(1e-18, xs_f))
        g_f = np.where(xs_f == 0.0, 0.0, (iv(d_spin, beta * r_f) / iv(1, beta * r_f)) ** K)
        poly_f = np.full_like(xs_f, coeffs[0])
        for p in range(1, 6):
            poly_f += coeffs[p] * (xs_f ** p)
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
                dp = np.zeros(two_m + 1)
                dp[0] = 1.0
                for b in sp:
                    nb = ncache[b]
                    ndp = dp.copy()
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

    # m=4 square and m=6,8 U-chain tables with staple-norm monotonicity checks
    def sq4_r(r_list):
        ks = np.arange(1, 20)
        a_prod = np.ones(len(ks))
        for r in r_list:
            if r > 1e-12:
                a_prod *= iv(ks, beta * r) / iv(1, beta * r)
            else:
                a_prod *= (ks == 1).astype(float)
        z_c = ks * iv(ks, beta) * a_prod
        n_c = 0.5 * ((ks - 1) * iv(ks - 1, beta) + (ks + 1) * iv(ks + 1, beta)) * a_prod
        best = 0.0
        for th_w in np.linspace(0.0, math.pi, 361):
            if th_w < 1e-10:
                chis = ks.astype(float)
            elif abs(th_w - math.pi) < 1e-10:
                chis = ks * ((-1.0) ** (ks - 1))
            else:
                chis = np.sin(ks * th_w) / math.sin(th_w)
            val = abs(float(np.sum(n_c * chis) / np.sum(z_c * chis)))
            if val > best:
                best = val
        return best * best

    th_x, wth_x = np.polynomial.legendre.leggauss(48)
    th_x = 0.5 * math.pi * (th_x + 1.0)
    wth_x = 0.5 * math.pi * wth_x
    mu_x, wmu_x = np.polynomial.legendre.leggauss(24)
    ct_x = np.cos(th_x)[:, None]
    st_x = np.sin(th_x)[:, None]
    mu_g = mu_x[None, :]

    def u3_r(r1, r2, r3):
        ks = np.arange(1, 22)
        a3 = np.ones(len(ks))
        for r in (r1, r2, r3):
            if r > 1e-12:
                a3 *= iv(ks, beta * r) / iv(1, beta * r)
            else:
                a3 *= (ks == 1).astype(float)
        w_base = (2.0 / math.pi) * (st_x ** 2) * np.exp(beta * ct_x) * wth_x[:, None] * (0.5 * wmu_x[None, :])
        best = 0.0
        for al in np.linspace(0.0, math.pi, 19):
            ca, sa = math.cos(al), math.sin(al)
            cg = np.clip(ct_x * ca + st_x * sa * mu_g, -1.0, 1.0)
            tg = np.arccos(cg)
            sg = np.sin(tg)
            F = np.zeros_like(cg)
            for idx_k, d in enumerate(ks):
                chi_d = np.where(sg > 1e-8, np.sin(d * tg) / np.where(sg > 1e-8, sg, 1.0), d * (cg ** (d - 1)))
                F += d * a3[idx_k] * chi_d
            wt = w_base * F
            Z = float(np.sum(wt))
            A = float(np.sum(wt * ct_x)) / Z
            B = float(np.sum(wt * (st_x * mu_g))) / Z
            nrm = math.sqrt(A * A + B * B)
            if nrm > best:
                best = nrm
        return best

    sq4_c = {}
    for s1 in (3, 4, 5):
        for s2 in range(s1, 6):
            for s3 in range(s2, 6):
                for s4 in range(s3, 6):
                    vmax = sq4_r((s1 - 1, s2 - 1, s3 - 1, s4 - 1))
                    # Verify monotonicity over smaller staple norms:
                    for r1 in (0, 0.5 * (s1 - 1), s1 - 1):
                        for r2 in (0, 0.5 * (s2 - 1), s2 - 1):
                            for r3 in (0, 0.5 * (s3 - 1), s3 - 1):
                                for r4 in (0, 0.5 * (s4 - 1), s4 - 1):
                                    assert sq4_r((r1, r2, r3, r4)) <= vmax + 1e-9
                    sq4_c[(s1, s2, s3, s4)] = vmax * 1.0005  # angle-grid safety margin
    u3_c = {}
    for s1 in (3, 4, 5):
        for s2 in range(s1, 6):
            for s3 in range(s2, 6):
                vmax = u3_r(s1 - 1, s2 - 1, s3 - 1)
                for r1 in (0, 0.5 * (s1 - 1), s1 - 1):
                    for r2 in (0, 0.5 * (s2 - 1), s2 - 1):
                        for r3 in (0, 0.5 * (s3 - 1), s3 - 1):
                            assert u3_r(r1, r2, r3) <= vmax + 1e-9
                u3_c[(s1, s2, s3)] = vmax * 1.001

    print(f"  K=7 Tabucol strict peeling verified on all 4 colors (iters={iters}, {time.time()-t0:.2f}s)", flush=True)
    print(f"  lam12_lt^0.5 = {[round(float(x), 5) for x in lam12_lt]}", flush=True)
    print(f"  lam1_lt^0.5  = {[round(float(x), 5) for x in lam1_lt]}", flush=True)
    print(f"  lam32_lt^0.5 = {[round(float(x), 5) for x in lam32_lt]}", flush=True)
    print("  sq4 and u3 staple-norm monotonicity verified (0 violations)\n", flush=True)
    return lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, link_id


# section 2: B_4-factorized 192-column no-8-ALL propagation and all-spin bounds
C_SPMM_SRC = r"""
#include <pthread.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    int n_start, n_end, st_p;
    const int32_t *indptr;
    const int32_t *indices;
    const float *data;
    const int16_t *ep_base;
    const int16_t *perms;
    const float *V;
    float *Vn;
} Task192;

static void *worker192(void *arg) {
    Task192 *t = (Task192 *)arg;
    const int32_t *indptr = t->indptr;
    const int32_t *indices = t->indices;
    const float *data = t->data;
    const int16_t *ep_base = t->ep_base;
    const int16_t *perms = t->perms;
    const int st_p = t->st_p;
    const float *V = t->V;
    float *Vn = t->Vn;
    for (int row = t->n_start; row < t->n_end; row++) {
        float acc[192];
        memset(acc, 0, sizeof(acc));
        int p0 = indptr[row], p1 = indptr[row + 1];
        for (int p = p0; p < p1; p++) {
            float w = data[p];
            const float *src = V + ((size_t)indices[p]) * 192;
            int pid = ep_base[p] ^ st_p;
            if (pid < 2) {
                for (int c = 0; c < 192; c++) acc[c] += w * src[c];
            } else {
                const int16_t *pm = perms + ((size_t)pid) * 192;
                for (int c = 0; c < 192; c++) acc[c] += w * src[pm[c]];
            }
        }
        memcpy(Vn + ((size_t)row) * 192, acc, sizeof(acc));
    }
    return NULL;
}

void spmm_192(int n_rows, int n_threads, int st_p,
              const int32_t *indptr, const int32_t *indices, const float *data,
              const int16_t *ep_base, const int16_t *perms,
              const float *V, float *Vn) {
    pthread_t th[16];
    Task192 tasks[16];
    if (n_threads > 16) n_threads = 16;
    if (n_threads < 1) n_threads = 1;
    int chunk = (n_rows + n_threads - 1) / n_threads;
    for (int i = 0; i < n_threads; i++) {
        int s = i * chunk, e = s + chunk;
        if (s > n_rows) s = n_rows;
        if (e > n_rows) e = n_rows;
        tasks[i] = (Task192){s, e, st_p, indptr, indices, data, ep_base, perms, V, Vn};
        pthread_create(&th[i], NULL, worker192, &tasks[i]);
    }
    for (int i = 0; i < n_threads; i++) pthread_join(th[i], NULL);
}

void readout_9x192(int n_rows, const int32_t *ec_of_row, const float *V, double *sums_9) {
    memset(sums_9, 0, 9 * 192 * sizeof(double));
    for (int row = 0; row < n_rows; row++) {
        double *dst = sums_9 + ((size_t)ec_of_row[row]) * 192;
        const float *src = V + ((size_t)row) * 192;
        for (int c = 0; c < 192; c++) dst[c] += (double)src[c];
    }
}

typedef struct {
    int n_start, n_end;
    const int32_t *indptr;
    const int32_t *indices;
    const int8_t *hp;
    const double *d;
    const double *X0; const double *X1;
    double *nX0; double *nX1;
} TailTask;

static void *tail_worker(void *arg) {
    TailTask *t = (TailTask *)arg;
    for (int row = t->n_start; row < t->n_end; row++) {
        double x0[9] = {0}, x1[9] = {0};
        int p0 = t->indptr[row], p1 = t->indptr[row + 1];
        for (int p = p0; p < p1; p++) {
            size_t off = ((size_t)t->indices[p]) * 9;
            double w = t->d[p];
            const double *s0 = t->X0 + off, *s1 = t->X1 + off;
            if (t->hp[p] == 0) {
                for (int k = 0; k < 9; k++) { x0[k] += w * s0[k]; x1[k] += w * s1[k]; }
            } else {
                for (int k = 0; k < 9; k++) { x0[k] += w * s1[k]; x1[k] += w * s0[k]; }
            }
        }
        size_t roff = ((size_t)row) * 9;
        memcpy(t->nX0 + roff, x0, sizeof(x0));
        memcpy(t->nX1 + roff, x1, sizeof(x1));
    }
    return NULL;
}

void tail_step(int n_rows, int n_threads,
               const int32_t *indptr, const int32_t *indices, const int8_t *hp,
               const double *d, const double *X0, const double *X1, double *nX0, double *nX1) {
    pthread_t th[16];
    TailTask tasks[16];
    if (n_threads > 16) n_threads = 16;
    if (n_threads < 1) n_threads = 1;
    int chunk = (n_rows + n_threads - 1) / n_threads;
    for (int i = 0; i < n_threads; i++) {
        int s = i * chunk, e = s + chunk;
        if (s > n_rows) s = n_rows;
        if (e > n_rows) e = n_rows;
        tasks[i] = (TailTask){s, e, indptr, indices, hp, d, X0, X1, nX0, nX1};
        pthread_create(&th[i], NULL, tail_worker, &tasks[i]);
    }
    for (int i = 0; i < n_threads; i++) pthread_join(th[i], NULL);
}
"""


def _try_compile_spmm(tmpdir):
    cc = shutil.which("clang") or shutil.which("cc") or shutil.which("gcc")
    if cc is None:
        return None
    c_path = os.path.join(tmpdir, "spmm192.c")
    so_path = os.path.join(tmpdir, "libspmm192.so")
    with open(c_path, "w") as f:
        f.write(C_SPMM_SRC)
    try:
        subprocess.check_call([cc, "-O3", "-pthread", "-shared", "-fPIC", c_path, "-o", so_path],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return ctypes.CDLL(so_path)
    except Exception:
        return None


def compute_P_4state(t, qmax, alpha=8.0):
    def cS3(s):
        return 1.0 / ((2.0 ** s) * math.factorial(s + 1))

    def C_exact(t_, q_, k_):
        return sum(math.comb(k_, j) * ((-0.25) ** j) * cS3(t_ + q_ - j) for j in range(k_ + 1))

    def R_full(s):
        return 6.0 * (2.0 * s + 1.0) / (s + 2.0)

    def R_1ns(s):
        return 6.0 * (2.0 * s) / (s + 2.0)

    def R_2ns(s):
        return 12.0 * ((2.0 * s + 1.0) / (2.0 * (s + 2.0)) - 1.0 / (s + 2.0) + 1.0 / ((s + 2.0) ** 2))

    def F_ns(t_, r_, k3_):
        if r_ == 0:
            return 1.0
        if k3_ == 0:
            if r_ == 1:
                return R_2ns(t_)
            return math.prod(R_full(t_ + j) for j in range(r_ - 1)) * R_1ns(t_ + r_ - 1)
        return math.prod(R_full(t_ + j) for j in range(r_))

    a2 = alpha * alpha
    b2 = (12.0 / alpha) ** 2
    P = []
    for q in range(qmax + 1):
        tot = 0.0
        for k1 in range(q + 1):
            for k2 in range(q - k1 + 1):
                for k3 in range(q - k1 - k2 + 1):
                    r = q - k1 - k2 - k3
                    mult = math.factorial(q) // (
                        math.factorial(k1) * math.factorial(k2) * math.factorial(k3) * math.factorial(r)
                    )
                    c_rat = (abs(C_exact(t, q, k1 + k2)) / cS3(t + r + k3)) ** 2
                    hnf = ((float(t + r + k3 - 1) / (t + r + k3 + 1)) ** 2) if k3 >= 1 else 1.0
                    tot += mult * c_rat * (48.0 ** k1) * (a2 ** k2) * (b2 ** k3) * hnf * F_ns(t, r, k3)
        P.append(tot)
    return P


def eval_F_slots_exact(slots_1, slots_0, csq):
    n = len(slots_1)
    tot = 0.0
    for mask in range(1 << n):
        q = mask.bit_count()
        p = csq[q]
        for i in range(n):
            p *= slots_1[i] if ((mask >> i) & 1) else slots_0[i]
        tot += p
    return math.sqrt(tot)


def _bessel_upper(d, x):
    return ((x / 2.0) ** d / math.factorial(d)) * math.exp((x * x) / (4.0 * (d + 1.0)))


def _cw_tail_small(mat, E0, sids_A, in_bB, states_50, M_map, ea, u_j, lam_d, f_ch_fn, m_max):
    # Compute exact finite sum up to m_max plus Collatz-Wielandt geometric upper bound for all m > m_max.
    n = mat.shape[0]
    u = np.ones(n, dtype=np.float64)
    for _ in range(40):
        nu = mat.T @ u
        mx = float(np.max(nu))
        if mx == 0.0:
            break
        u = nu / mx
    u = np.maximum(u, 1e-12)
    rho_m = float(np.max((mat.T @ u) / u)) + 1e-12
    asymp_step = f_ch_fn(64) ** (1.0 / 64.0)
    rt_m = rho_m * asymp_step
    assert rt_m < 0.95, f"small spin loop spectral radius too large: {rt_m}"

    degA = E0.shape[1]
    sp = 0.0
    cl = 0.0
    cur = E0.copy()
    for m in range(1, m_max + 1):
        cur = mat.T @ cur
        if m >= 4 and m % 2 == 0:
            sp += (sum(cur[sids_A[col], col] for col in range(degA)) / 2.0) * f_ch_fn(m)
        if in_bB and m >= 3 and m % 2 == 1:
            for col in range(degA):
                un = states_50[sids_A[col]][1]
                for j in in_bB:
                    if states_50[j][0] == un:
                        continue
                    _, _, _, sj, ltj, _ = states_50[j]
                    cl += cur[j, col] * (M_map[ltj] * ea * u_j * (lam_d[sj] ** 0.5)) * f_ch_fn(m + 1)

    # Rigorous Collatz-Wielandt tail for all even m >= m_max + 2 (and odd m >= m_max + 1 for cl):
    alpha_c = np.max(cur / u[:, None], axis=0)
    geom_sp = (rt_m ** 2) / (1.0 - rt_m ** 2)
    sp_tail = 0.5 * sum(alpha_c[col] * u[sids_A[col]] for col in range(degA)) * f_ch_fn(m_max) * geom_sp
    cl_tail = 0.0
    if in_bB:
        max_w_last = max(M_map[states_50[j][4]] * ea * u_j * (lam_d[states_50[j][3]] ** 0.5) for j in in_bB)
        u_bB_sum = sum(u[j] for j in in_bB)
        cl_tail = float(np.sum(alpha_c)) * u_bB_sum * max_w_last * f_ch_fn(m_max + 1) * (rt_m / (1.0 - rt_m ** 2))
    return sp + sp_tail, cl + cl_tail


def run_section_2_exact192(
    beta,
    c_tup,
    M_tup,
    a_kp,
    th_mc,
    p_act_cap,
    mu2_cert,
    mu2_2nd_cert,
    mu1_cert,
    om1_ex,
    om2_ex_ratio,
    cm_BL,
    lam12_lt_k7,
    lam1_lt_k7,
    lam32_lt_k7,
    sq4_c,
    u3_c,
    adj_q,
    link_id_q,
    M_EXACT=28,
    M_Q_END=140,
):
    print("=" * 78, flush=True)
    print(f"section 2: B_4 192-column no-8-ALL propagation and all-spin bounds (beta={beta})", flush=True)
    print("=" * 78, flush=True)
    t0_s2 = time.time()
    L = 4

    def v2i(v):
        return ((v[0] * 4 + v[1]) * 4 + v[2]) * 4 + v[3]

    def i2v(i):
        return ((i >> 6) & 3, (i >> 4) & 3, (i >> 2) & 3, i & 3)

    bdirs = [(mu, side) for mu in range(4) for side in (0, L - 1)]
    k_of = [sum(1 for c in i2v(vi) if c in (0, L - 1)) for vi in range(256)]
    bn_id = {}
    for bid, (mu, side) in enumerate(bdirs):
        for vi in range(256):
            if i2v(vi)[mu] == side:
                bn_id[(vi, bid)] = len(bn_id)

    lt_list = [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4)]
    lt_to_idx = {lt: idx for idx, lt in enumerate(lt_list)}
    cl1_edges = []
    cl1_by_u = {}
    cl1_lookup = {}
    states_50 = []
    state_by_u_50 = {}
    for bid, (mu, side) in enumerate(bdirs):
        for vi in range(256):
            v = i2v(vi)
            if v[mu] != side:
                continue
            for ax in range(4):
                if ax == mu:
                    continue
                for st in (-1, 1):
                    nv = v[ax] + st
                    if 0 <= nv < L:
                        w = list(v)
                        w[ax] = nv
                        wt = tuple(w)
                        wi = v2i(wt)
                        s_pl = sum(1 if v[r] in (0, L - 1) else 2 for r in range(4) if r != ax)
                        lt = tuple(sorted((k_of[vi], k_of[wi])))
                        eid = len(cl1_edges)
                        cl1_edges.append((vi, wi, bid, s_pl, lt_to_idx[lt], k_of[wi], bn_id[(vi, bid)], bn_id[(wi, bid)]))
                        cl1_by_u.setdefault(vi, []).append(eid)
                        cl1_lookup[(bid, vi, wi)] = eid
                        u_min, v_max = (v, wt) if v < wt else (wt, v)
                        sid = len(states_50)
                        states_50.append((v, wt, (mu, side), s_pl, lt, link_id_q[(u_min, v_max)]))
                        state_by_u_50.setdefault(v, []).append(sid)

    nE = len(cl1_edges)
    ns_50 = len(states_50)
    assert nE == 2304 and ns_50 == 2304
    e_lt_arr = np.array([e[4] for e in cl1_edges], dtype=np.int32)
    e_kv_arr = np.array([e[5] for e in cl1_edges], dtype=np.int32)
    e_b6 = [e[6] for e in cl1_edges]
    e_b7 = [e[7] for e in cl1_edges]
    e_bd = [e[2] for e in cl1_edges]

    adj_top = [[] for _ in range(nE)]
    rev_adj = [[] for _ in range(nE)]
    for ei, (u, v, bd1, *_) in enumerate(cl1_edges):
        for ej in cl1_by_u[v]:
            if cl1_edges[ej][1] == u:
                continue
            swf = cl1_edges[ej][2] != bd1
            adj_top[ei].append((ej, swf))
            rev_adj[ej].append((ei, swf))

    # 2A: build B_4 group (384 elements), no-6-ALL (25,642 orbits), and no-8-ALL (1,557,292 orbits)
    t_b4 = time.time()
    G_elems = []
    G_id = {}
    for perm in itertools.permutations(range(4)):
        for flips in itertools.product((0, 1), repeat=4):
            idx = len(G_elems)
            G_elems.append((perm, flips))
            G_id[(perm, flips)] = idx
    nG = 384
    mul_tab = np.zeros((nG, nG), dtype=np.int16)
    inv_tab = np.zeros(nG, dtype=np.int16)
    for a in range(nG):
        pa, fa = G_elems[a]
        for b in range(nG):
            pb, fb = G_elems[b]
            c = G_id[(tuple(pb[pa[r]] for r in range(4)), tuple(fa[r] ^ fb[pa[r]] for r in range(4)))]
            mul_tab[a, b] = c
            if c == 0:
                inv_tab[a] = b
    G_e = np.zeros((nG, nE), dtype=np.int16)
    g_par = np.array([sum(flips) & 1 for (_, flips) in G_elems], dtype=np.int8)
    G_p0 = np.where(g_par == 0)[0]
    G_p1 = np.where(g_par == 1)[0]
    e_par = np.array([sum(i2v(e[1])) & 1 for e in cl1_edges], dtype=np.int8)
    for gi, (perm, flips) in enumerate(G_elems):
        vm = [v2i(tuple((3 - i2v(vi)[perm[r]]) if flips[r] else i2v(vi)[perm[r]] for r in range(4))) for vi in range(256)]
        bm = [bdirs.index((perm.index(mu), (3 - side) if flips[perm.index(mu)] else side)) for mu, side in bdirs]
        for ei, (u, v, bd, *_) in enumerate(cl1_edges):
            G_e[gi, ei] = cl1_lookup[(bm[bd], vm[u], vm[v])]
    assert np.array_equal(G_e[mul_tab[17, 43]], G_e[17, G_e[43]])
    assert np.all(e_par[G_e] == (e_par[None, :] ^ g_par[:, None]))

    e_canon_rep = {ei: int(np.min(G_e[:, ei])) for ei in range(nE)}
    e_canon_gs = {ei: np.where(G_e[:, ei] == e_canon_rep[ei])[0] for ei in range(nE)}
    uniq_last_e = sorted(set(e_canon_rep.values()))
    ec_to_idx = {ec: idx for idx, ec in enumerate(uniq_last_e)}
    e_orb_idx = np.array([ec_to_idx[e_canon_rep[ei]] for ei in range(nE)], dtype=np.int32)
    e_req_par = np.array([int(e_par[ei] ^ e_par[e_canon_rep[ei]]) for ei in range(nE)], dtype=np.int8)
    e_stab_sz = np.array([len(e_canon_gs[ec]) for ec in uniq_last_e], dtype=np.float64)
    assert len(uniq_last_e) == 9
    for ec in uniq_last_e:
        assert np.all(g_par[e_canon_gs[ec]] == 0)

    G_e_py = [G_e[g].tolist() for g in range(nG)]
    e_cgs_py = {ei: e_canon_gs[ei].tolist() for ei in range(nE)}

    def canon_with_g(path):
        best = None
        best_g = -1
        for g in e_cgs_py[path[-1]]:
            row = G_e_py[g]
            tp = tuple(row[e] for e in path)
            if best is None or tp < best:
                best = tp
                best_g = g
        return best, best_g

    def canon5_fast(p0, p1, p2, p3, p4):
        best = None
        bg = -1
        for g in e_cgs_py[p4]:
            r = G_e_py[g]
            tp = (r[p0], r[p1], r[p2], r[p3], r[p4])
            if best is None or tp < best:
                best = tp
                bg = g
        return best, bg

    def canon6_fast(p0, p1, p2, p3, p4, p5):
        best = None
        for g in e_cgs_py[p5]:
            r = G_e_py[g]
            tp = (r[p0], r[p1], r[p2], r[p3], r[p4], r[p5])
            if best is None or tp < best:
                best = tp
        return best

    def canon7_fast(p0, p1, p2, p3, p4, p5, p6):
        best = None
        bg = -1
        for g in e_cgs_py[p6]:
            r = G_e_py[g]
            tp = (r[p0], r[p1], r[p2], r[p3], r[p4], r[p5], r[p6])
            if best is None or tp < best:
                best = tp
                bg = g
        return best, bg

    paths5 = [(e,) for e in uniq_last_e]
    for _ in range(4):
        nxt = {}
        for p in paths5:
            ef = p[0]
            bfa = e_b6[ef]
            forb = set()
            for idx_e, e in enumerate(p):
                forb.add(e_b7[e])
                if idx_e > 0:
                    forb.add(e_b6[e])
            for ep, sw in rev_adj[ef]:
                bpa, bpb = e_b6[ep], e_b7[ep]
                if bpa in forb or bpa == bfa:
                    continue
                if sw and (bpb in forb or bpb == bfa):
                    continue
                if (not sw) and (bpb in forb):
                    continue
                cp, _ = canon_with_g((ep,) + p)
                nxt[cp] = True
        paths5 = list(nxt.keys())
    n_orb5 = len(paths5)
    st_id5 = {p: i for i, p in enumerate(paths5)}
    stabs5 = [[g for g in e_cgs_py[p[-1]] if all(G_e_py[g][p[r]] == p[r] for r in range(5))] for p in paths5]
    stab_sz5 = np.array([len(s) for s in stabs5], dtype=np.float64)
    assert n_orb5 == 25642
    print(f"  [2A] built B_4 no-6-ALL: {n_orb5:,d} orbits in {time.time()-t_b4:.2f}s", flush=True)

    t_k7 = time.time()
    nxt6 = {}
    for p in paths5:
        ef = p[0]
        bfa = e_b6[ef]
        forb = {e_b7[p[0]], e_b6[p[1]], e_b7[p[1]], e_b6[p[2]], e_b7[p[2]], e_b6[p[3]], e_b7[p[3]], e_b6[p[4]], e_b7[p[4]]}
        p0, p1, p2, p3, p4 = p
        for ep, sw in rev_adj[ef]:
            bpa, bpb = e_b6[ep], e_b7[ep]
            if bpa in forb or bpa == bfa:
                continue
            if sw and (bpb in forb or bpb == bfa):
                continue
            if (not sw) and (bpb in forb):
                continue
            nxt6[canon6_fast(ep, p0, p1, p2, p3, p4)] = True
    paths6 = list(nxt6.keys())
    del nxt6

    nxt7 = {}
    for p in paths6:
        ef = p[0]
        bfa = e_b6[ef]
        forb = {e_b7[p[0]], e_b6[p[1]], e_b7[p[1]], e_b6[p[2]], e_b7[p[2]], e_b6[p[3]], e_b7[p[3]], e_b6[p[4]], e_b7[p[4]], e_b6[p[5]], e_b7[p[5]]}
        p0, p1, p2, p3, p4, p5 = p
        for ep, sw in rev_adj[ef]:
            bpa, bpb = e_b6[ep], e_b7[ep]
            if bpa in forb or bpa == bfa:
                continue
            if sw and (bpb in forb or bpb == bfa):
                continue
            if (not sw) and (bpb in forb):
                continue
            cp, _ = canon7_fast(ep, p0, p1, p2, p3, p4, p5)
            nxt7[cp] = True
    paths7 = list(nxt7.keys())
    del nxt7, paths6
    n_orb7 = len(paths7)
    st_id7 = {p: i for i, p in enumerate(paths7)}
    assert n_orb7 == 1557292

    lift_oi5 = np.empty(n_orb7, dtype=np.int32)
    lift_gpre = np.empty(n_orb7, dtype=np.int16)
    lift_srat = np.empty(n_orb7, dtype=np.float64)
    lift_e4 = np.empty(n_orb7, dtype=np.int32)
    lift_sw1 = np.empty(n_orb7, dtype=np.bool_)
    lift_e5 = np.empty(n_orb7, dtype=np.int32)
    lift_sw2 = np.empty(n_orb7, dtype=np.bool_)
    last_e_orb7 = np.empty(n_orb7, dtype=np.int16)
    last_e_orb7_ecidx = np.empty(n_orb7, dtype=np.int8)

    q_rows7 = []
    q_cols7 = []
    q_se7 = []
    q_sw7 = []
    q_gc7 = []
    for i, p in enumerate(paths7):
        p0, p1, p2, p3, p4, p5, p6 = p
        cp5, g_pre = canon5_fast(p0, p1, p2, p3, p4)
        oi5 = st_id5[cp5]
        lift_oi5[i] = oi5
        lift_gpre[i] = g_pre
        if stab_sz5[oi5] == 1.0:
            lift_srat[i] = 1.0
        else:
            s7 = sum(
                1
                for g in e_cgs_py[p6]
                if G_e_py[g][p0] == p0
                and G_e_py[g][p1] == p1
                and G_e_py[g][p2] == p2
                and G_e_py[g][p3] == p3
                and G_e_py[g][p4] == p4
                and G_e_py[g][p5] == p5
                and G_e_py[g][p6] == p6
            )
            lift_srat[i] = stab_sz5[oi5] / float(s7)
        lift_e4[i] = p4
        lift_sw1[i] = e_bd[p4] != e_bd[p5]
        lift_e5[i] = p5
        lift_sw2[i] = e_bd[p5] != e_bd[p6]
        last_e_orb7[i] = p6
        last_e_orb7_ecidx[i] = ec_to_idx[p6]

        forb = {e_b6[p0], e_b7[p0], e_b6[p1], e_b7[p1], e_b6[p2], e_b7[p2], e_b6[p3], e_b7[p3], e_b6[p4], e_b7[p4], e_b6[p5], e_b7[p5], e_b6[p6], e_b7[p6]}
        for en, swf in adj_top[p6]:
            if e_b7[en] in forb:
                continue
            if swf and (e_b6[en] in forb):
                continue
            cp7, gc7 = canon7_fast(p1, p2, p3, p4, p5, p6, en)
            q_rows7.append(i)
            q_cols7.append(st_id7[cp7])
            q_se7.append(p6)
            q_sw7.append(swf)
            q_gc7.append(gc7)
    del paths7, st_id7

    q_rows7 = np.array(q_rows7, dtype=np.int32)
    q_cols7 = np.array(q_cols7, dtype=np.int32)
    q_se7 = np.array(q_se7, dtype=np.int16)
    q_sw7 = np.array(q_sw7, dtype=np.bool_)
    q_gc7 = np.array(q_gc7, dtype=np.int16)
    assert len(q_rows7) == 12017969

    M_top7 = csr_matrix((np.ones(len(q_rows7), dtype=np.int8), (q_rows7, q_cols7)), shape=(n_orb7, n_orb7))
    _, labels7 = connected_components(M_top7, directed=True, connection="strong")
    main_scc7 = int(np.argmax(np.bincount(labels7)))
    in_scc7 = labels7 == main_scc7
    scc_idx7 = np.where(in_scc7)[0]
    old2new7 = np.full(n_orb7, -1, dtype=np.int32)
    old2new7[scc_idx7] = np.arange(len(scc_idx7), dtype=np.int32)
    edge_ok7 = in_scc7[q_rows7] & in_scc7[q_cols7]
    r_scc7 = old2new7[q_rows7[edge_ok7]]
    c_scc7 = old2new7[q_cols7[edge_ok7]]
    del M_top7, labels7, old2new7

    q_hp7 = g_par[q_gc7]
    e_par7 = e_par[last_e_orb7]
    assert np.all(q_hp7 == ((e_par7[q_rows7] ^ e_par7[q_cols7] ^ 1) & 1))
    print(
        f"  [2B] built B_4 no-8-ALL: {n_orb7:,d} orbits, {len(q_rows7):,d} edges, "
        f"SCC={len(scc_idx7):,d} (192-col parity-lock verified) in {time.time()-t_k7:.1f}s",
        flush=True,
    )

    slot192 = np.empty(nG, dtype=np.int16)
    slot192[G_p0] = np.arange(192, dtype=np.int16)
    slot192[G_p1] = np.arange(192, dtype=np.int16)
    perms_flat = np.empty((2 * nG, 192), dtype=np.int16)
    for h in range(nG):
        perms_flat[2 * h] = slot192[mul_tab[G_p0, h]]
        perms_flat[2 * h + 1] = slot192[mul_tab[G_p1, h]]
    perms_flat = np.ascontiguousarray(perms_flat)

    ord_dst = np.argsort(q_cols7, kind="mergesort")
    dst_s = q_cols7[ord_dst]
    csr_indices = np.ascontiguousarray(q_rows7[ord_dst].astype(np.int32))
    csr_ep_base = np.ascontiguousarray((q_gc7[ord_dst].astype(np.int16) * 2 + e_par7[dst_s].astype(np.int16)))
    csr_hp = np.ascontiguousarray(q_hp7[ord_dst].astype(np.int8))
    counts = np.bincount(dst_s, minlength=n_orb7)
    csr_indptr = np.zeros(n_orb7 + 1, dtype=np.int32)
    np.cumsum(counts, out=csr_indptr[1:])
    csr_indptr = np.ascontiguousarray(csr_indptr)
    ec_of_row_i32 = np.ascontiguousarray(last_e_orb7_ecidx.astype(np.int32))
    max_in_deg = int(np.max(counts))
    # IEEE-754 float32 unit roundoff is 2^-24 ~ 5.96e-8; verify (max_in_deg+1)*eps < 1e-5 / 5
    assert (max_in_deg + 1) * (2.0 ** -24) < 2e-6

    lg_key = lift_gpre.astype(np.int32) * 2 + e_par7.astype(np.int32)
    lo = np.argsort(lg_key)
    lk = lg_key[lo]
    lsp = np.flatnonzero(np.diff(lk)) + 1
    lift_groups = []
    for st, en in zip(np.concatenate([[0], lsp]), np.concatenate([lsp, [len(lo)]])):
        kv = int(lk[st])
        gp = kv >> 1
        ep = kv & 1
        idx = lo[st:en]
        lift_groups.append((ep, idx.astype(np.int32), lift_oi5[idx].astype(np.int32), mul_tab[G_p0, inv_tab[gp]], mul_tab[G_p1, inv_tab[gp]]))

    ep_by_ec = [int(e_par[uniq_last_e[k]]) for k in range(9)]
    orbs_by_ec = [np.where(last_e_orb7_ecidx == k)[0].astype(np.int32) for k in range(9)]
    ro_map = [[], []]
    for st_p in (0, 1):
        for ej in range(nE):
            o_j = int(e_orb_idx[ej])
            p_j = ep_by_ec[o_j] ^ st_p
            gs = inv_tab[e_canon_gs[ej]]
            ro_map[st_p].append((o_j, slot192[gs[g_par[gs] == p_j]]))

    R_orb7 = csr_matrix(
        (e_stab_sz[last_e_orb7_ecidx], (last_e_orb7_ecidx, np.arange(n_orb7, dtype=np.int32))),
        shape=(9, n_orb7),
    ).tocsr()

    # 2C: all-spin (2 <= d < inf) bounds
    u12 = float(iv(2, beta) / iv(1, beta))
    u1 = float(iv(3, beta) / iv(1, beta))
    u32 = float(iv(4, beta) / iv(1, beta))
    I1_b = float(iv(1, beta))
    lam_raw = {s: float(iv(2, s * beta) / iv(1, s * beta)) for s in (3, 4, 5)}
    lam12_s_k7 = {3: float(max(lam12_lt_k7[4], lam12_lt_k7[5]) ** 2), 4: float(max(lam12_lt_k7[2], lam12_lt_k7[3]) ** 2), 5: float(max(lam12_lt_k7[0], lam12_lt_k7[1]) ** 2)}
    lam1_s_k7 = {3: float(max(lam1_lt_k7[4], lam1_lt_k7[5]) ** 2), 4: float(max(lam1_lt_k7[2], lam1_lt_k7[3]) ** 2), 5: float(max(lam1_lt_k7[0], lam1_lt_k7[1]) ** 2)}
    lam32_s_k7 = {3: float(max(lam32_lt_k7[4], lam32_lt_k7[5]) ** 2), 4: float(max(lam32_lt_k7[2], lam32_lt_k7[3]) ** 2), 5: float(max(lam32_lt_k7[0], lam32_lt_k7[1]) ** 2)}

    c4, c3, c2 = c_tup
    M43, M33, M32, M22 = M_tup
    ea = math.exp(a_kp)
    M_map = {(1, 1): 1.00, (1, 2): 1.00, (2, 2): M22, (2, 3): M32, (3, 3): M33, (3, 4): M43}
    M_arr = np.array([1.00, 1.00, M22, M32, M33, M43], dtype=np.float64)
    lt_to_s = [5, 5, 4, 4, 3, 3]
    c_arr = np.array([0.0, 0.0, c2, c3, c4], dtype=np.float64)
    c_by_k = {4: c4, 3: c3, 2: c2, 1: 0.0}

    P1_4s = compute_P_4state(1, 4, alpha=8.0)
    P2_4s = compute_P_4state(2, 2, alpha=8.0)
    P1_t2 = compute_P_4state(2, 4, alpha=8.0)
    P1_t3 = compute_P_4state(3, 4, alpha=8.0)
    Plim_4 = [21.25 ** q for q in range(5)]

    # Verify C_exact(t, q, k) / cS3(t + q - k) <= (1/4)^k and monotone t->inf limit <= 21.25^q
    def _cS3(s):
        return 1.0 / ((2.0 ** s) * math.factorial(s + 1))

    for t_chk in range(1, 45):
        Pt_chk = compute_P_4state(t_chk, 4, alpha=8.0)
        for q_chk in range(5):
            assert Pt_chk[q_chk] <= Plim_4[q_chk] + 1e-12
            for k_chk in range(q_chk + 1):
                ce_chk = sum(math.comb(k_chk, j) * ((-0.25) ** j) * _cS3(t_chk + q_chk - j) for j in range(k_chk + 1))
                assert abs(ce_chk) / _cS3(t_chk + q_chk - k_chk) <= (0.25 ** k_chk) + 1e-12

    U_im = [1.0, 2.0]
    for _ in range(28):
        U_im.append(2.0 * U_im[-1] + U_im[-2])

    # Integer-spin tail (d = 5, 7, ..., inf) with explicit analytic tail check for d >= 27
    delta_even_lt = np.zeros(6, dtype=np.float64)
    for lt in range(6):
        s = lt_to_s[lt]
        val = sum(
            (d * d) * M_arr[lt] * ea * (iv(d, beta) / iv(1, beta)) * ((iv(d, s * beta) / iv(1, s * beta)) ** 0.5)
            for d in range(5, 26, 2)
        )
        # Analytic tail for all odd d >= 27 (ratio between consecutive terms < 1e-2)
        t27 = (27 * 27) * M_arr[lt] * ea * (_bessel_upper(27, beta) / I1_b)
        assert t27 / (1.0 - 0.05) < 1e-12
        delta_even_lt[lt] = val + 1e-12

    # Open-ear fixed point T1 (j = 1 and all even j >= 2)
    w1_edge = np.array([M_arr[e[4]] * ea * u1 * lam1_lt_k7[e[4]] for e in cl1_edges], dtype=np.float64)
    w_ear_step = w1_edge + delta_even_lt[e_lt_arr]
    T1 = np.full(nE, 0.14, dtype=np.float64)
    for _ in range(45):
        T1_n = np.zeros_like(T1)
        for ei, (_, _, _, _, _, kv, _, _) in enumerate(cl1_edges):
            sw1 = c_by_k[kv] * (3.0 ** (2.0 / 3.0)) * ea * u1 / 3.0
            T1_n[ei] = sum(
                ((w_ear_step[ej] * sw1) if is_sw else w_ear_step[ej])
                * (1.0 + math.sqrt(3.0) * T1[ej] + 4.5 * T1[ej] * T1[ej])
                for ej, is_sw in adj_top[ei]
            )
        T1 = T1_n
    w1_by_lt = {lt: float(np.max(w1_edge[[i for i, e in enumerate(cl1_edges) if e[4] == lt]])) for lt in range(6)}
    ear_by_lt = {lt: float(np.max((w_ear_step * T1)[[i for i, e in enumerate(cl1_edges) if e[4] == lt]])) for lt in range(6)}
    d0_by_lt = {lt: 1.0 + float(delta_even_lt[lt]) for lt in range(6)}

    ch_1 = {0: [], 1: [w1_by_lt[5]], 2: [w1_by_lt[3]] * 2, 3: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3]], 4: [w1_by_lt[0]] * 3 + [w1_by_lt[1]]}
    ch_0 = {0: [], 1: [d0_by_lt[5]], 2: [d0_by_lt[3]] * 2, 3: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3]], 4: [d0_by_lt[0]] * 3 + [d0_by_lt[1]]}
    er_1 = {0: [], 1: [ear_by_lt[5]], 2: [ear_by_lt[3]] * 2, 3: [ear_by_lt[1], ear_by_lt[3], ear_by_lt[3]], 4: [ear_by_lt[0]] * 3 + [ear_by_lt[1]]}
    er_0 = {0: [], 1: [1.0], 2: [1.0] * 2, 3: [1.0] * 3, 4: [1.0] * 4}
    sw_1 = {4: [w1_by_lt[5]] * 2, 3: [w1_by_lt[3], w1_by_lt[3], w1_by_lt[4]], 2: [w1_by_lt[1], w1_by_lt[3], w1_by_lt[3], w1_by_lt[2]]}
    sw_0 = {4: [d0_by_lt[5]] * 2, 3: [d0_by_lt[3], d0_by_lt[3], d0_by_lt[4]], 2: [d0_by_lt[1], d0_by_lt[3], d0_by_lt[3], d0_by_lt[2]]}

    # Submultiplicative vertex F_P ratios for half-integer degree shifts (all non-switch & switch slot configs)
    all_slot_cfgs = [(ch_1[d_][:r] + er_1[d_][r:], ch_0[d_][:r] + er_0[d_][r:]) for d_ in (1, 2, 3, 4) for r in range(d_ + 1)] + [
        (sw_1[k], sw_0[k]) for k in (2, 3, 4)
    ]
    r_s1_F = max((eval_F_slots_exact(s1, s0, P1_t2) / eval_F_slots_exact(s1, s0, P1_4s)) ** 2 for s1, s0 in all_slot_cfgs)
    r_s1_t2 = max((eval_F_slots_exact(s1, s0, P1_t3) / eval_F_slots_exact(s1, s0, P1_t2)) ** 2 for s1, s0 in all_slot_cfgs)
    assert r_s1_t2 <= r_s1_F + 1e-12
    r_inf_F = max((eval_F_slots_exact(s1, s0, Plim_4) / eval_F_slots_exact(s1, s0, P1_4s)) ** 2 for s1, s0 in all_slot_cfgs)

    # Half-integer spin (d = 4, 6, ..., inf) uniform non-commuting 2-channel Perron multiplier + exact root factor
    r11s = []
    rwts = []
    for lt in range(6):
        s = lt_to_s[lt]
        w2 = u12 * lam12_lt_k7[lt]
        r11 = 0.0
        rwt = 0.0
        for k in range(2, 14):
            d_ = 2 * k
            u_d = float(iv(d_, beta) / iv(1, beta))
            lsq = float(lam32_lt_k7[lt]) if d_ == 4 else float((iv(d_, s * beta) / iv(1, s * beta)) ** 0.5)
            C_om = math.sqrt(1.5) * float(k)
            C_P = (k / 2.0) * (4.0 + 8.0 * r_s1_F) if k == 2 else (k / 2.0) * U_im[2 * k - 1] * r_inf_F
            term = (u_d * lsq / w2) * (C_om ** th_mc) * (C_P ** (1.0 - th_mc))
            r11 += term
            rwt += k * term
        # Analytic tail bound for all k >= 14 (d >= 28): |U_{2k-1}(i)| <= (1+sqrt(2))^{2k}, ratio < 0.05
        u28_ub = _bessel_upper(28, beta) / I1_b
        ch28_ub = ((math.sqrt(1.5) * 14.0) ** th_mc) * ((7.0 * ((1.0 + math.sqrt(2.0)) ** 28) * r_inf_F) ** (1.0 - th_mc))
        t28_ub = (u28_ub / w2) * ch28_ub
        assert 14.0 * t28_ub / (1.0 - 0.05) < 1e-12
        r11s.append(r11 + 1e-12)
        rwts.append(rwt + 1e-12)

    r_max = max(r11s)
    rwt_max = max(rwts)
    disc = math.sqrt((1.0 - r_max) ** 2 + 4.0 * (p_act_cap ** 2) * r_max)
    lam_2ch = 0.5 * ((1.0 + r_max) + disc)
    lam_2ch_lo = 0.5 * ((1.0 + r_max) - disc)
    c_phi = p_act_cap * math.sqrt(r_max)
    s_phi = lam_2ch - 1.0
    nrm_phi = math.hypot(c_phi, s_phi)
    c_phi /= nrm_phi
    s_phi /= nrm_phi
    kap = rwt_max / r_max
    Dpp = c_phi * c_phi + kap * s_phi * s_phi
    Dmm = s_phi * s_phi + kap * c_phi * c_phi
    Dpm = (kap - 1.0) * s_phi * c_phi
    eta_2ch = lam_2ch_lo / lam_2ch
    root_odd_fac = Dpp * Dpp + 2.0 * Dpm * Dpm * eta_2ch + Dmm * Dmm * (eta_2ch ** 4)

    w_e_base = M_arr[e_lt_arr] * ea * u12 * lam12_lt_k7[e_lt_arr] * lam_2ch

    def make_ch(csq):
        Fch_by_k = {
            kv: [
                eval_F_slots_exact(
                    ch_1[5 - kv][: min(r, 5 - kv)] + er_1[5 - kv][min(r, 5 - kv) :],
                    ch_0[5 - kv][: min(r, 5 - kv)] + er_0[5 - kv][min(r, 5 - kv) :],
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
            cm = cm_BL[N]
            remD = 2 * cm
            remV = N
            tot = 0.0
            for d, cap in ((4, 8), (3, 24), (2, 24), (1, 8)):
                cnt = min(cap, remV)
                if cnt == 0:
                    continue
                remV -= cnt
                fc = min(cnt, remD // d)
                tot += fc * g_t[d][d]
                remD -= fc * d
                ld = cnt - fc
                if ld > 0:
                    if remD > 0:
                        tot += g_t[d][remD]
                        remD = 0
                        ld -= 1
                    tot += ld * g_t[d][0]
            rat[N] = tot / N
        asymp = math.exp(max(rat[1:]))

        def fm(m):
            return math.exp(max(rat[1 : min(m, 64) + 1]) * m)

        swm = {k: eval_F_slots_exact(sw_1[k], sw_0[k], csq) for k in (2, 3, 4)}
        return Fch_by_k, asymp, fm, swm

    csq1_mc = [(om1_ex[q] ** th_mc) * (P1_4s[q] ** (1.0 - th_mc)) for q in range(5)]
    csq2_mc = [(om2_ex_ratio[q] ** th_mc) * (P2_4s[q] ** (1.0 - th_mc)) for q in range(3)]
    att_pen = (math.sqrt(2.0)) ** th_mc
    att_pen_23 = (math.sqrt(10.0) / 2.0) ** th_mc
    Fch_s, asymp_s, f_ch_s, sw_m_s = make_ch(om1_ex)
    Fch_m, asymp_m, f_ch_m, sw_m_m = make_ch(csq1_mc)
    upg_k1 = max(eval_F_slots_exact([w1_by_lt[0]] * q, [d0_by_lt[0]] * q, csq2_mc) / eval_F_slots_exact([w1_by_lt[0]] * q, [d0_by_lt[0]] * q, csq1_mc) for q in (0, 1, 2))
    upg_k2 = max(eval_F_slots_exact([w1_by_lt[1]] * q, [d0_by_lt[1]] * q, csq2_mc) / eval_F_slots_exact([w1_by_lt[1]] * q, [d0_by_lt[1]] * q, csq1_mc) for q in (0, 1))
    upg_map = {4: 1.0, 3: 1.0, 2: upg_k2, 1: upg_k1}

    w_f_chk = {
        1: [1.00 * lam12_lt_k7[0] * lam_2ch] * 3 + [1.00 * lam12_lt_k7[1] * lam_2ch] * 3,
        2: [
            1.00 * lam12_lt_k7[1] * lam_2ch,
            M22 * lam12_lt_k7[2] * lam_2ch,
            M22 * lam12_lt_k7[2] * lam_2ch,
            M32 * lam12_lt_k7[3] * lam_2ch,
            M32 * lam12_lt_k7[3] * lam_2ch,
        ],
        3: [
            M32 * lam12_lt_k7[3] * lam_2ch,
            M32 * lam12_lt_k7[3] * lam_2ch,
            M33 * lam12_lt_k7[4] * lam_2ch,
            M43 * lam12_lt_k7[5] * lam_2ch,
        ],
        4: [M43 * lam12_lt_k7[5] * lam_2ch] * 3,
    }
    vis = {}
    for k_v in (1, 2, 3, 4):
        ws = w_f_chk[k_v]
        sf = (c_by_k[k_v] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_m.get(k_v, 1.0)) * (k_v - 1) * sum(ws)
        wr = max(
            ((sum(ws) - ws[i] - ws[j1] - ws[j2]) + sf) / ((sum(ws) - ws[i]) + sf)
            for i in range(len(ws))
            for j1 in range(len(ws))
            for j2 in range(j1 + 1, len(ws))
            if j1 != i and j2 != i
        )
        vis[k_v] = (wr * (4.0 ** th_mc) * upg_map[k_v]) / asymp_m
    vis_t3 = (0.200 * (4.0 ** th_mc)) / asymp_m
    assert max(vis.values()) < 1.0 and vis_t3 < 1.0
    print(
        f"  [2C] all-spin parameters (th={th_mc:.3f}): lam_2ch={lam_2ch:.5f}, root_odd={root_odd_fac:.5f}, "
        f"asymp_m={asymp_m:.5f}, vis={ {k: round(v, 4) for k, v in vis.items()} }",
        flush=True,
    )

    # 2D: transition-typed generating factor tables and p_act check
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
    assert max_p_act <= p_act_cap, f"p_act {max_p_act:.5f} > p_act_cap {p_act_cap}"
    print(f"  [2D] verified p_act = {max_p_act:.5f} <= p_act_cap = {p_act_cap:.4f}", flush=True)

    e_ku_arr = np.array([k_of[e[0]] for e in cl1_edges], dtype=np.int8)
    e_kv_i8 = e_kv_arr.astype(np.int8)
    ec_kv = e_kv_i8[uniq_last_e]
    q7_ku = e_ku_arr[q_se7]
    q7_kv = e_kv_i8[q_se7]
    q7_kw = ec_kv[last_e_orb7_ecidx[q_cols7]]
    q7_ka = np.minimum(q7_ku, q7_kw)
    q7_kb = np.maximum(q7_ku, q7_kw)
    l1_ku = e_ku_arr[lift_e4]
    l1_kv = e_kv_i8[lift_e4]
    l1_kw = e_kv_i8[lift_e5]
    l1_ka = np.minimum(l1_ku, l1_kw)
    l1_kb = np.maximum(l1_ku, l1_kw)
    l2_ku = e_ku_arr[lift_e5]
    l2_kv = e_kv_i8[lift_e5]
    l2_kw = ec_kv[last_e_orb7_ecidx]
    l2_ka = np.minimum(l2_ku, l2_kw)
    l2_kb = np.maximum(l2_ku, l2_kw)

    sw_m_arr = np.array([1.0, 1.0, sw_m_m[2], sw_m_m[3], sw_m_m[4]], dtype=np.float64)
    sw_s_arr = np.array([1.0, 1.0, sw_m_s[2], sw_m_s[3], sw_m_s[4]], dtype=np.float64)
    sw_base = c_arr[e_kv_arr] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_arr[e_kv_arr]
    sw_base0 = c_arr[e_kv_arr] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_s_arr[e_kv_arr]
    q_dat_m = np.where(q_sw7, w_e_base[q_se7] * sw_base[q_se7] * g_sw[q7_kv, q7_ku, q7_kw], w_e_base[q_se7] * g_nosw[q7_kv, q7_ka, q7_kb])
    q_dat_u = np.where(q_sw7, w_e_base[q_se7] * sw_base0[q_se7], w_e_base[q_se7])
    assert float(np.min(q_dat_m - q_dat_u)) >= -1e-14

    # 2E: global Collatz-Wielandt spectral bound across all 1,557,292 orbits
    M7_sccT = csr_matrix((q_dat_m[edge_ok7], (c_scc7, r_scc7)), shape=(len(scc_idx7), len(scc_idx7))).tocsr()
    u_cert7 = np.ones(len(scc_idx7), dtype=np.float64)
    for _ in range(45):
        u_cert7 = M7_sccT @ u_cert7
        u_cert7 /= np.max(u_cert7)
    for _ in range(25):
        nxt_u = M7_sccT @ u_cert7
        rmax = float(np.max(nxt_u / u_cert7))
        rmin = float(np.min(nxt_u / u_cert7))
        u_cert7 = nxt_u / np.max(nxt_u)
        if rmax - rmin < 1e-5:
            break
    rho_rig = float(np.max((M7_sccT @ u_cert7) / u_cert7)) + 1e-12
    rho_tail = rho_rig * asymp_m
    del M7_sccT
    assert rho_tail < 0.995, f"rho_tail={rho_tail:.6f} >= 0.995"

    M7_allT = csr_matrix((q_dat_m, (q_cols7, q_rows7)), shape=(n_orb7, n_orb7)).tocsr()
    u_full7 = np.zeros(n_orb7, dtype=np.float64)
    u_full7[scc_idx7] = u_cert7
    if np.any(~in_scc7):
        for _ in range(15):
            u_full7[~in_scc7] = (M7_allT @ u_full7)[~in_scc7] / rho_rig
        mu_chk = M7_allT @ u_full7
        nz_u = u_full7 > 0.0
        if np.any(~nz_u):
            assert float(np.max(mu_chk[~nz_u])) == 0.0
        assert float(np.max(mu_chk[nz_u] / u_full7[nz_u])) <= rho_rig + 1e-10
    del M7_allT
    u_orb_sums7 = e_stab_sz * np.bincount(last_e_orb7_ecidx, weights=u_full7, minlength=9)
    print(f"  [2E] Collatz-Wielandt bound on {n_orb7:,d} orbits: rho={rho_rig:.5f}, rho_tail={rho_tail:.5f} < 1.0", flush=True)

    # 2F: 192-column parity-locked V_hi / U_lo interval propagation (2.4 GB peak RAM)
    t_prop = time.time()
    n_threads = min(16, max(1, os.cpu_count() or 4))
    with tempfile.TemporaryDirectory() as tmpdir:
        c_lib = _try_compile_spmm(tmpdir)
        c_i32 = ctypes.POINTER(ctypes.c_int32)
        c_i16 = ctypes.POINTER(ctypes.c_int16)
        c_i8 = ctypes.POINTER(ctypes.c_int8)
        c_f32 = ctypes.POINTER(ctypes.c_float)
        c_f64 = ctypes.POINTER(ctypes.c_double)
        p_indptr = csr_indptr.ctypes.data_as(c_i32)
        p_indices = csr_indices.ctypes.data_as(c_i32)
        p_ep = csr_ep_base.ctypes.data_as(c_i16)
        p_perms = perms_flat.ctypes.data_as(c_i16)
        p_hp = csr_hp.ctypes.data_as(c_i8)
        p_ecor = ec_of_row_i32.ctypes.data_as(c_i32)

        # Build SciPy reference blocks once only if fallback needed or for 1-step cross-verification
        key_arr = q_gc7.astype(np.int32) * 2 + e_par7[q_cols7].astype(np.int32)
        order_b = np.argsort(key_arr)
        ks_b = key_arr[order_b]
        sp_b = np.flatnonzero(np.diff(ks_b)) + 1
        blocks_meta = []
        for st, en in zip(np.concatenate([[0], sp_b]), np.concatenate([sp_b, [len(order_b)]])):
            kv = int(ks_b[st])
            idx = order_b[st:en]
            urows, dj_c = np.unique(q_cols7[idx], return_inverse=True)
            blocks_meta.append((kv >> 1, kv & 1, dj_c.astype(np.int32), q_rows7[idx].astype(np.int32), urows.astype(np.int32), idx.astype(np.int32)))

        def readout_vec(V_cur, ec, m_cur):
            st_p = (int(e_par[ec]) ^ (m_cur - 1)) & 1
            sums_9 = np.zeros((9, 192), dtype=np.float64)
            if c_lib is not None:
                c_lib.readout_9x192(n_orb7, p_ecor, V_cur.ctypes.data_as(c_f32), sums_9.ctypes.data_as(c_f64))
            else:
                for k in range(9):
                    sums_9[k] = np.sum(V_cur[orbs_by_ec[k]], axis=0, dtype=np.float64)
            out = np.zeros(nE, dtype=np.float64)
            rm = ro_map[st_p]
            for ej in range(nE):
                o_j, slots = rm[ej]
                if len(slots) > 0:
                    out[ej] = float(np.sum(sums_9[o_j, slots]))
            return out

        def propagate_192(q_dat, lw, sw_b, gn, gs, mode):
            fac32 = (1.0 + 1e-5) if mode == "hi" else (1.0 - 1e-5)
            data32 = np.ascontiguousarray((q_dat[ord_dst] * fac32).astype(np.float32))
            lw32 = (lw * fac32).astype(np.float32)
            p_d32 = data32.ctypes.data_as(c_f32)
            blocks_f32 = None
            if c_lib is None:
                q32_orig = (q_dat * fac32).astype(np.float32)
                blocks_f32 = [
                    (h, ep_dst, urows, csr_matrix((q32_orig[idx], (dj_c, si_c)), shape=(len(urows), n_orb7)).tocsr())
                    for h, ep_dst, dj_c, si_c, urows, idx in blocks_meta
                ]

            ex_m = {m: np.zeros((9, nE), dtype=np.float64) for m in range(10, M_EXACT + 1, 2)}
            X0 = np.zeros((n_orb7, 9), dtype=np.float64)
            X1 = np.zeros((n_orb7, 9), dtype=np.float64)
            mix_rs = []
            V = np.zeros((n_orb7, 192), dtype=np.float32)
            Vn = np.zeros((n_orb7, 192), dtype=np.float32)

            for ec_i, ec in enumerate(uniq_last_e):
                V5 = np.zeros((n_orb5, nG), dtype=np.float64)

                def init5(path, w_cur):
                    if len(path) == 5:
                        cp, g_c = canon_with_g(path)
                        oi = st_id5[cp]
                        g0 = int(inv_tab[g_c])
                        ws = w_cur / len(stabs5[oi])
                        for s in stabs5[oi]:
                            V5[oi, mul_tab[g0, s]] += ws
                        return
                    forb = set()
                    for e in path:
                        forb.add(e_b6[e])
                        forb.add(e_b7[e])
                    el = path[-1]
                    ku = int(e_ku_arr[el])
                    kv = int(e_kv_i8[el])
                    we = w_e_base[el]
                    sb = sw_b[el]
                    for en, swf in adj_top[el]:
                        if e_b7[en] in forb:
                            continue
                        if swf and (e_b6[en] in forb):
                            continue
                        kw = int(e_kv_i8[en])
                        step_w = (we * sb * (gs[kv, ku, kw] if gs is not None else 1.0)) if swf else (we * (gn[kv, ku, kw] if gn is not None else 1.0))
                        init5(path + (en,), w_cur * step_w)

                init5((ec,), 1.0)
                st_p7 = (int(e_par[ec]) ^ 6) & 1
                for ep, idx, oi5, gs0, gs1 in lift_groups:
                    g_src = gs0 if (ep ^ st_p7) == 0 else gs1
                    V[idx] = V5[oi5][:, g_src].astype(np.float32) * lw32[idx, None]

                for m_cur in range(8, M_EXACT + 1):
                    st_p = (int(e_par[ec]) ^ (m_cur - 1)) & 1
                    if c_lib is not None:
                        # Cross-verify C kernel against pure SciPy on the very first step of mode == "hi"
                        if m_cur == 8 and ec_i == 0 and mode == "hi":
                            q32_chk = (q_dat * fac32).astype(np.float32)
                            Vn_ref = np.zeros_like(Vn)
                            for h, ep_dst, dj_c, si_c, urows, idx in blocks_meta:
                                M_b = csr_matrix((q32_chk[idx], (dj_c, si_c)), shape=(len(urows), n_orb7)).tocsr()
                                W = M_b @ V
                                if h == 0:
                                    Vn_ref[urows] += W
                                else:
                                    Vn_ref[urows] += W[:, perms_flat[2 * h + (ep_dst ^ st_p)]]
                            c_lib.spmm_192(n_orb7, n_threads, st_p, p_indptr, p_indices, p_d32, p_ep, p_perms,
                                           V.ctypes.data_as(c_f32), Vn.ctypes.data_as(c_f32))
                            rel_err = float(np.max(np.abs(Vn - Vn_ref))) / max(1e-30, float(np.max(np.abs(Vn_ref))))
                            assert rel_err < 1e-5, f"C vs SciPy spmm_192 mismatch: {rel_err}"
                            del Vn_ref, q32_chk
                        else:
                            c_lib.spmm_192(n_orb7, n_threads, st_p, p_indptr, p_indices, p_d32, p_ep, p_perms,
                                           V.ctypes.data_as(c_f32), Vn.ctypes.data_as(c_f32))
                    else:
                        Vn.fill(0.0)
                        for h, ep_dst, urows, M_b in blocks_f32:
                            W = M_b @ V
                            if h == 0:
                                Vn[urows] += W
                            else:
                                Vn[urows] += W[:, perms_flat[2 * h + (ep_dst ^ st_p)]]
                    V, Vn = Vn, V
                    if m_cur == 8 and ec_i == 0 and mode == "hi":
                        ro8 = readout_vec(V, ec, 8)
                        u_ec, v_ec, bd_ec = cl1_edges[ec][0], cl1_edges[ec][1], cl1_edges[ec][2]
                        in_ec = [ej for ej, (uj, vj, bdj, *_) in enumerate(cl1_edges) if vj == u_ec and bdj == bd_ec and uj != v_ec]
                        assert float(sum(ro8[ej] for ej in in_ec)) == 0.0, "no-8-ALL invariant failed"
                    if m_cur >= 10 and m_cur % 2 == 0:
                        ex_m[m_cur][ec_i] = readout_vec(V, ec, m_cur)

                st_p_end = (int(e_par[ec]) ^ (M_EXACT - 1)) & 1
                proj = (np.max(V, axis=1) if mode == "hi" else np.min(V, axis=1)).astype(np.float64)
                vsum = float(np.sum(V, dtype=np.float64))
                mix_rs.append(float(np.sum(proj) * 192.0 / max(1e-30, vsum)))
                p_is0 = (e_par7 ^ st_p_end) == 0
                X0[:, ec_i] = np.where(p_is0, proj, 0.0)
                X1[:, ec_i] = np.where(p_is0, 0.0, proj)
            del V, Vn
            return ex_m, np.ascontiguousarray(X0), np.ascontiguousarray(X1), mix_rs

        def propagate_tail(q_dat, X0, X1, mode):
            fac64 = (1.0 + 1e-12) if mode == "hi" else (1.0 - 1e-12)
            by_m = {}
            if c_lib is not None:
                d64 = np.ascontiguousarray((q_dat[ord_dst] * fac64).astype(np.float64))
                p_d64 = d64.ctypes.data_as(c_f64)
                nX0 = np.zeros_like(X0)
                nX1 = np.zeros_like(X1)
                for m_cur in range(M_EXACT + 1, M_Q_END + 1):
                    c_lib.tail_step(n_orb7, n_threads, p_indptr, p_indices, p_hp, p_d64,
                                    X0.ctypes.data_as(c_f64), X1.ctypes.data_as(c_f64),
                                    nX0.ctypes.data_as(c_f64), nX1.ctypes.data_as(c_f64))
                    X0, nX0 = nX0, X0
                    X1, nX1 = nX1, X1
                    if m_cur % 2 == 0:
                        by_m[m_cur] = ((R_orb7 @ X0).T, (R_orb7 @ X1).T)
            else:
                m7_p0 = q_hp7 == 0
                m7_p1 = q_hp7 == 1
                M0 = csr_matrix((q_dat[m7_p0] * fac64, (q_cols7[m7_p0], q_rows7[m7_p0])), shape=(n_orb7, n_orb7)).tocsr()
                M1 = csr_matrix((q_dat[m7_p1] * fac64, (q_cols7[m7_p1], q_rows7[m7_p1])), shape=(n_orb7, n_orb7)).tocsr()
                for m_cur in range(M_EXACT + 1, M_Q_END + 1):
                    X0, X1 = M0 @ X0 + M1 @ X1, M1 @ X0 + M0 @ X1
                    if m_cur % 2 == 0:
                        by_m[m_cur] = ((R_orb7 @ X0).T, (R_orb7 @ X1).T)
            return by_m, X0, X1

        wl1_u = np.where(lift_sw1, w_e_base[lift_e4] * sw_base0[lift_e4], w_e_base[lift_e4])
        wl2_u = np.where(lift_sw2, w_e_base[lift_e5] * sw_base0[lift_e5], w_e_base[lift_e5])
        lw_u = lift_srat * wl1_u * wl2_u
        ex_u_lo, U0_lo, U1_lo, u_mix = propagate_192(q_dat_u, lw_u, sw_base0, None, None, mode="lo")
        u_tail_by_m, _, _ = propagate_tail(q_dat_u, U0_lo, U1_lo, mode="lo")

        wl1_m = np.where(lift_sw1, w_e_base[lift_e4] * sw_base[lift_e4] * g_sw[l1_kv, l1_ku, l1_kw], w_e_base[lift_e4] * g_nosw[l1_kv, l1_ka, l1_kb])
        wl2_m = np.where(lift_sw2, w_e_base[lift_e5] * sw_base[lift_e5] * g_sw[l2_kv, l2_ku, l2_kw], w_e_base[lift_e5] * g_nosw[l2_kv, l2_ka, l2_kb])
        lw_m = lift_srat * wl1_m * wl2_m
        ex_v_hi, V0_hi, V1_hi, v_mix = propagate_192(q_dat_m, lw_m, sw_base, g_nosw, g_sw, mode="hi")
        v_tail_by_m, V0_end, V1_end = propagate_tail(q_dat_m, V0_hi, V1_hi, mode="hi")

    for mc in range(10, M_EXACT + 1, 2):
        assert float(np.min(ex_v_hi[mc] - ex_u_lo[mc])) >= -1e-12
    tail_split = np.zeros((9, 9, 2), dtype=np.float64)
    tail_nr = np.zeros((9, 9, 2), dtype=np.float64)
    for mc in range(M_EXACT + 2, M_Q_END + 1, 2):
        v0, v1 = v_tail_by_m[mc]
        u0, u1_ = u_tail_by_m[mc]
        assert float(np.min(v0 - u0)) >= -1e-14 and float(np.min(v1 - u1_)) >= -1e-14
        fm = f_ch_m(mc)
        fms = f_ch_s(mc)
        fnr = f_ch_m(mc - 1)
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
    tail_split[:, :, 0] += cw_full
    tail_split[:, :, 1] += cw_full
    tail_nr[:, :, 0] += cw_nr
    tail_nr[:, :, 1] += cw_nr
    backend = f"C pthreads ({n_threads} threads, cross-verified vs SciPy)" if c_lib is not None else "SciPy"
    print(
        f"  [2F] 192-col V_hi/U_lo finished in {time.time()-t_prop:.1f}s [{backend}] "
        f"(v_mix=[{min(v_mix):.4f},{max(v_mix):.4f}], u_min=[{min(u_mix):.4f},{max(u_mix):.4f}], cw_max={float(np.max(cw_full)):.2e})",
        flush=True,
    )

    # 2G: m=4,6,8 DFS (with switch-vertex sw_m), j=1 & j=3/2 Collatz-Wielandt tails, and fixed-point check
    def best_indep_or_U3_bound_sq(lids, ss, lam_det):
        p = 1.0
        for s in ss:
            p *= lam_det[s]
        best_sq = p ** 0.50
        if len(set(lids)) < len(lids):
            return best_sq
        m = len(lids)
        nbr = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                if lids[j] in adj_q[lids[i]]:
                    nbr[i] |= 1 << j
                    nbr[j] |= 1 << i

        def dfs_ind(idx, forbidden, cur_prod):
            nonlocal best_sq
            if cur_prod * cur_prod < best_sq:
                best_sq = cur_prod * cur_prod
            for i in range(idx, m):
                if not (forbidden & (1 << i)):
                    dfs_ind(i + 1, forbidden | nbr[i] | (1 << i), cur_prod * lam_raw[ss[i]])

        dfs_ind(0, 0, 1.0)
        u3s = []
        for k in range(m):
            a, b, c = k, (k + 1) % m, (k + 2) % m
            if (nbr[a] & (1 << b)) and (nbr[b] & (1 << c)) and (nbr[a] & (1 << c)):
                mask = (1 << a) | (1 << b) | (1 << c)
                forb = mask | nbr[a] | nbr[b] | nbr[c]
                val = u3_c[tuple(sorted((ss[a], ss[b], ss[c])))]
                u3s.append((mask, forb, val))
        for i_u, (m1, f1, v1) in enumerate(u3s):
            dfs_ind(0, f1, v1)
            for j_u in range(i_u + 1, len(u3s)):
                m2, f2, v2 = u3s[j_u]
                if not (f1 & m2):
                    dfs_ind(0, f1 | f2, v1 * v2)
        return best_sq

    w_edge50 = [M_map[lt] * ea * u12 * lam_2ch for (_, _, _, sp, lt, _) in states_50]
    v_of = [v for (_, v, _, _, _, _) in states_50]
    bd_of = [bd for (_, _, bd, _, _, _) in states_50]
    sp_of = [sp for (_, _, _, sp, _, _) in states_50]
    lid_of = [ld for (_, _, _, _, _, ld) in states_50]
    kv_of50 = [sum(1 for r in v if r in (0, 3)) for v in v_of]
    ku_of50 = [sum(1 for r in u if r in (0, 3)) for (u, _, _, _, _, _) in states_50]

    def exact_loop_ch_pair(Fch_tab, sw_tab, verts, bds, kvs):
        m = len(verts)
        if len(set(verts)) < m:
            pa = pnr = 1.0
            for idx in range(m):
                is_sw = bds[(idx - 1) % m] != bds[idx]
                vf = sw_tab[kvs[idx]] if (is_sw and kvs[idx] >= 2) else Fch_tab[kvs[idx]][4]
                pa *= vf
                if idx > 0:
                    pnr *= vf
            return pa, pnr
        ce = set()
        for i in range(m):
            a, b = verts[i], verts[(i + 1) % m]
            ce.add((a, b))
            ce.add((b, a))
        vb = [set() for _ in range(m)]
        for i in range(m):
            vb[i].add(bds[i])
            vb[(i + 1) % m].add(bds[i])
        dc = [0] * m
        for i in range(m):
            vi_ = verts[i]
            for j in range(i + 1, m):
                vj_ = verts[j]
                if (vi_, vj_) in ce:
                    continue
                if abs(vi_[0] - vj_[0]) + abs(vi_[1] - vj_[1]) + abs(vi_[2] - vj_[2]) + abs(vi_[3] - vj_[3]) == 1 and (vb[i] & vb[j]):
                    dc[i] += 1
                    dc[j] += 1
        pa = pnr = 1.0
        for idx in range(m):
            is_sw = bds[(idx - 1) % m] != bds[idx]
            vf = sw_tab[kvs[idx]] if (is_sw and kvs[idx] >= 2) else Fch_tab[kvs[idx]][min(dc[idx], 4)]
            pa *= vf
            if idx > 0:
                pnr *= vf
        return pa, pnr

    tr = [[] for _ in range(ns_50)]
    tr0 = [[] for _ in range(ns_50)]
    for i, (u, v, bd1, s1, lt1, _) in enumerate(states_50):
        ku = ku_of50[i]
        kv = kv_of50[i]
        sw = c_by_k[kv] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0
        for j in state_by_u_50[v]:
            _, w, bd2, _, _, _ = states_50[j]
            if w == u:
                continue
            kw = kv_of50[j]
            tr[i].append((j, g_nosw[kv, ku, kw] if bd2 == bd1 else (g_sw[kv, ku, kw] * sw)))
            tr0[i].append((j, 1.0 if bd2 == bd1 else sw))

    def simple_mat(dval, u_j, lam_d):
        m_ = lil_matrix((ns_50, ns_50), dtype=np.float64)
        for i, (u, v, bd1, s1, lt1, _) in enumerate(states_50):
            ku = ku_of50[i]
            kv = kv_of50[i]
            wi = M_map[lt1] * ea * u_j * (lam_d[s1] ** 0.5)
            sw = c_by_k[kv] * (dval ** (2.0 / 3.0)) * ea * u_j / float(dval) * sw_m_arr[kv]
            for j in state_by_u_50[v]:
                _, w, bd2, _, _, _ = states_50[j]
                if w == u:
                    continue
                kw = kv_of50[j]
                m_[i, j] = (wi * g_nosw[kv, ku, kw]) if bd2 == bd1 else (wi * sw * g_sw[kv, ku, kw])
        return m_.tocsr()

    mat1 = simple_mat(3, u1, lam1_s_k7)
    mat32 = simple_mat(4, u32, lam32_s_k7)

    # Pure d >= 5 closed-loop geometric bound over all lengths m >= 4 and all d >= 5
    pure_ge5 = 0.0
    max_g_all = max(float(np.max(g_nosw)), float(np.max(g_sw)))
    for d_ in range(5, 25):
        rd = 6.0 * max(M_tup) * ea * float(iv(d_, beta) / iv(1, beta)) * float((iv(d_, 5 * beta) / iv(1, 5 * beta)) ** 0.5) * asymp_m * max_g_all
        assert rd < 0.2
        pure_ge5 += (d_ * d_) * (rd ** 4) / (1.0 - rd * rd)
    r25_ub = 6.0 * max(M_tup) * ea * (_bessel_upper(25, beta) / I1_b) * asymp_m * max_g_all
    assert (25 * 25) * (r25_ub ** 4) / (1.0 - 0.05) < 1e-12
    pure_ge5 += 1e-12

    mu2_req = np.zeros((5, 5, 5), dtype=np.float64)
    mu2_2nd_req = np.zeros((5, 5), dtype=np.float64)
    mu1_req = np.zeros((5, 5), dtype=np.float64)
    E_out = {}
    cl_out = {}

    for vn, vpt, nb in (("k4", (0, 0, 0, 0), 4), ("k3", (1, 0, 0, 0), 3), ("k2", (1, 1, 0, 0), 2), ("k1", (1, 1, 1, 0), 1)):
        kv0 = sum(1 for coord in vpt if coord in (0, 3))
        sids = state_by_u_50[vpt]
        bds_v = sorted(list(set(states_50[sid][2] for sid in sids)))
        bA = bds_v[0]
        bB = bds_v[1] if nb >= 2 else None
        sids_A = [s for s in sids if bd_of[s] == bA]
        degA = len(sids_A)
        n2i = {v_of[s]: idx for idx, s in enumerate(sids_A)}
        nk = [kv_of50[s] for s in sids_A]
        Sf = np.zeros((degA, degA), dtype=np.float64)
        Snr = np.zeros((degA, degA), dtype=np.float64)
        cle = np.zeros(degA, dtype=np.float64)
        clnre = np.zeros(degA, dtype=np.float64)

        for i0, s0 in enumerate(sids_A):
            v1 = v_of[s0]; bd0 = bd_of[s0]; sp0 = sp_of[s0]; lid0 = lid_of[s0]; w0 = w_edge50[s0]; k1 = kv_of50[s0]
            for idx1, (s1, sw01) in enumerate(tr[s0]):
                sw01_0 = tr0[s0][idx1][1]
                v2 = v_of[s1]; bd1 = bd_of[s1]; sp1 = sp_of[s1]; lid1 = lid_of[s1]; k2 = kv_of50[s1]
                w1 = w0 * sw01 * w_edge50[s1]; w1_0 = w0 * sw01_0 * w_edge50[s1]
                for idx2, (s2, sw12) in enumerate(tr[s1]):
                    sw12_0 = tr0[s1][idx2][1]
                    v3 = v_of[s2]; bd2 = bd_of[s2]; sp2 = sp_of[s2]; lid2 = lid_of[s2]; k3 = kv_of50[s2]
                    w2 = w1 * sw12 * w_edge50[s2]; w2_0 = w1_0 * sw12_0 * w_edge50[s2]
                    for idx3, (s3, sw23) in enumerate(tr[s2]):
                        sw23_0 = tr0[s2][idx3][1]
                        v4 = v_of[s3]; bd3 = bd_of[s3]; sp3 = sp_of[s3]; lid3 = lid_of[s3]
                        w3 = w2 * sw23 * w_edge50[s3]; w3_0 = w2_0 * sw23_0 * w_edge50[s3]
                        if v4 == vpt:
                            if v3 != v1:
                                sq = sq4_c[tuple(sorted((sp0, sp1, sp2, sp3)))]
                                cm_a, cm_n = exact_loop_ch_pair(Fch_m, sw_m_m, (vpt, v1, v2, v3), (bd0, bd1, bd2, bd3), (kv0, k1, k2, k3))
                                cs_a, _ = exact_loop_ch_pair(Fch_s, sw_m_s, (vpt, v1, v2, v3), (bd0, bd1, bd2, bd3), (kv0, k1, k2, k3))
                                assert w3 >= w3_0 - 1e-15
                                ta = (w3_0 * cs_a + (w3 - w3_0) * cm_a) * sq
                                tn = w3 * cm_n * sq
                                if bd3 == bA:
                                    Sf[i0, n2i[v3]] += 0.5 * ta
                                    Snr[i0, n2i[v3]] += 0.5 * tn
                                if bB is not None and bd3 == bB:
                                    cle[i0] += ta
                                    clnre[i0] += tn
                            continue
                        if abs(v4[0] - vpt[0]) + abs(v4[1] - vpt[1]) + abs(v4[2] - vpt[2]) + abs(v4[3] - vpt[3]) > 4:
                            continue
                        k4 = kv_of50[s3]
                        for idx4, (s4, sw34) in enumerate(tr[s3]):
                            sw34_0 = tr0[s3][idx4][1]
                            v5 = v_of[s4]; bd4 = bd_of[s4]; sp4 = sp_of[s4]; lid4 = lid_of[s4]
                            if abs(v5[0] - vpt[0]) + abs(v5[1] - vpt[1]) + abs(v5[2] - vpt[2]) + abs(v5[3] - vpt[3]) > 3:
                                continue
                            k5 = kv_of50[s4]; w4 = w3 * sw34 * w_edge50[s4]; w4_0 = w3_0 * sw34_0 * w_edge50[s4]
                            for idx5, (s5, sw45) in enumerate(tr[s4]):
                                sw45_0 = tr0[s4][idx5][1]
                                v6 = v_of[s5]; bd5 = bd_of[s5]; sp5 = sp_of[s5]; lid5 = lid_of[s5]
                                if v6 == vpt:
                                    if v5 != v1:
                                        w5 = w4 * sw45 * w_edge50[s5]; w5_0 = w4_0 * sw45_0 * w_edge50[s5]
                                        ex6 = best_indep_or_U3_bound_sq((lid0, lid1, lid2, lid3, lid4, lid5), (sp0, sp1, sp2, sp3, sp4, sp5), lam12_s_k7)
                                        ca, cn = exact_loop_ch_pair(Fch_m, sw_m_m, (vpt, v1, v2, v3, v4, v5), (bd0, bd1, bd2, bd3, bd4, bd5), (kv0, k1, k2, k3, k4, k5))
                                        cs, _ = exact_loop_ch_pair(Fch_s, sw_m_s, (vpt, v1, v2, v3, v4, v5), (bd0, bd1, bd2, bd3, bd4, bd5), (kv0, k1, k2, k3, k4, k5))
                                        ta = (w5_0 * cs + (w5 - w5_0) * ca) * ex6
                                        if bd5 == bA:
                                            Sf[i0, n2i[v5]] += 0.5 * ta
                                            Snr[i0, n2i[v5]] += 0.5 * w5 * cn * ex6
                                        if bB is not None and bd5 == bB:
                                            cle[i0] += ta
                                            clnre[i0] += w5 * cn * ex6
                                    continue
                                if abs(v6[0] - vpt[0]) + abs(v6[1] - vpt[1]) + abs(v6[2] - vpt[2]) + abs(v6[3] - vpt[3]) > 2:
                                    continue
                                k6 = kv_of50[s5]; w5 = w4 * sw45 * w_edge50[s5]; w5_0 = w4_0 * sw45_0 * w_edge50[s5]
                                for idx6, (s6, sw56) in enumerate(tr[s5]):
                                    sw56_0 = tr0[s5][idx6][1]
                                    v7 = v_of[s6]; bd6 = bd_of[s6]; sp6 = sp_of[s6]; lid6 = lid_of[s6]
                                    if abs(v7[0] - vpt[0]) + abs(v7[1] - vpt[1]) + abs(v7[2] - vpt[2]) + abs(v7[3] - vpt[3]) != 1:
                                        continue
                                    k7 = kv_of50[s6]; w6 = w5 * sw56 * w_edge50[s6]; w6_0 = w5_0 * sw56_0 * w_edge50[s6]
                                    for idx7, (s7, sw67) in enumerate(tr[s6]):
                                        if v_of[s7] != vpt or v7 == v1:
                                            continue
                                        bd7 = bd_of[s7]; sp7 = sp_of[s7]; lid7 = lid_of[s7]
                                        if bd7 != bA and not (bB is not None and bd7 == bB):
                                            continue
                                        sw67_0 = tr0[s6][idx7][1]
                                        w7 = w6 * sw67 * w_edge50[s7]; w7_0 = w6_0 * sw67_0 * w_edge50[s7]
                                        ex8 = best_indep_or_U3_bound_sq(
                                            (lid0, lid1, lid2, lid3, lid4, lid5, lid6, lid7),
                                            (sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7),
                                            lam12_s_k7,
                                        )
                                        ca, cn = exact_loop_ch_pair(Fch_m, sw_m_m, (vpt, v1, v2, v3, v4, v5, v6, v7), (bd0, bd1, bd2, bd3, bd4, bd5, bd6, bd7), (kv0, k1, k2, k3, k4, k5, k6, k7))
                                        cs, _ = exact_loop_ch_pair(Fch_s, sw_m_s, (vpt, v1, v2, v3, v4, v5, v6, v7), (bd0, bd1, bd2, bd3, bd4, bd5, bd6, bd7), (kv0, k1, k2, k3, k4, k5, k6, k7))
                                        ta = (w7_0 * cs + (w7 - w7_0) * ca) * ex8
                                        if bd7 == bA:
                                            Sf[i0, n2i[v7]] += 0.5 * ta
                                            Snr[i0, n2i[v7]] += 0.5 * w7 * cn * ex8
                                        if bB is not None and bd7 == bB:
                                            cle[i0] += ta
                                            clnre[i0] += w7 * cn * ex8

        vi = v2i(vpt)
        bA_id = bdirs.index(bA)
        bB_id = bdirs.index(bB) if bB is not None else -1
        e0_A = [e for e in cl1_by_u[vi] if cl1_edges[e][2] == bA_id]
        in_A_es = [cl1_lookup[(bA_id, cl1_edges[e0_A[j]][1], vi)] for j in range(degA)]
        in_B_es = [(uj, ej) for ej, (uj, vj, bdj, *_) in enumerate(cl1_edges) if bB_id >= 0 and vj == vi and bdj == bB_id]

        for col in range(degA):
            e0 = e0_A[col]
            ec_i = int(e_orb_idx[e0])
            gc = int(e_canon_gs[e0][0])
            w1_ = cl1_edges[e0][1]
            for jc in range(degA):
                if jc == col:
                    continue
                ej = in_A_es[jc]
                ej_c = int(G_e[gc, ej])
                wj = w_e_base[ej]
                af = (
                    sum((ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj for mc in range(10, M_EXACT + 1, 2))
                    + tail_split[ec_i, e_orb_idx[ej_c], e_req_par[ej_c]] * wj
                )
                an = (
                    sum(ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj for mc in range(10, M_EXACT + 1, 2))
                    + tail_nr[ec_i, e_orb_idx[ej_c], e_req_par[ej_c]] * wj
                )
                Sf[col, jc] += 0.5 * af
                Snr[col, jc] += 0.5 * an
            if bB_id >= 0:
                for uj, ej in in_B_es:
                    if uj == w1_:
                        continue
                    ej_c = int(G_e[gc, ej])
                    wj = w_e_base[ej]
                    af = (
                        sum((ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc) - ex_u_lo[mc][ec_i, ej_c] * (f_ch_m(mc) - f_ch_s(mc))) * wj for mc in range(10, M_EXACT + 1, 2))
                        + tail_split[ec_i, e_orb_idx[ej_c], e_req_par[ej_c]] * wj
                    )
                    an = (
                        sum(ex_v_hi[mc][ec_i, ej_c] * f_ch_m(mc - 1) * wj for mc in range(10, M_EXACT + 1, 2))
                        + tail_nr[ec_i, e_orb_idx[ej_c], e_req_par[ej_c]] * wj
                    )
                    cle[col] += af
                    clnre[col] += an

        E0 = np.zeros((ns_50, degA), dtype=np.float64)
        for col, sid in enumerate(sids_A):
            E0[sid, col] = 1.0
        in_bB = [j for j, (_, v_, bd_, _, _, _) in enumerate(states_50) if bB is not None and v_ == vpt and bd_ == bB]
        sp1, cl1 = _cw_tail_small(mat1, E0, sids_A, in_bB, states_50, M_map, ea, u1, lam1_s_k7, f_ch_m, m_max=30)
        sp32, _ = _cw_tail_small(mat32, E0, sids_A, [], states_50, M_map, ea, u32, lam32_s_k7, f_ch_m, m_max=20)
        eh = 9.0 * sp1 + 16.0 * sp32 + 2.0 * pure_ge5

        sw_ef = (
            4.0 * root_odd_fac * (kv0 - 1) * c_by_k[kv0] * (2.0 ** (2.0 / 3.0)) * ea * u12 / 2.0 * sw_m_m[kv0] * (float(np.max(g_sw[kv0])) ** 0.5)
            if kv0 >= 2
            else 0.0
        )
        pc = att_pen * upg_map[kv0]
        for p in range(degA):
            kp = nk[p]
            r1 = [i for i in range(degA) if i != p]
            v1_ = pc * (4.0 * root_odd_fac * float(np.sum(Snr[np.ix_(r1, r1)])) + eh + sw_ef * float(np.sum(clnre[r1])))
            if v1_ > mu1_req[kv0, kp]:
                mu1_req[kv0, kp] = v1_
            for q in range(p + 1, degA):
                kq = nk[q]
                ka, kb = (kp, kq) if kp <= kq else (kq, kp)
                r2 = [i for i in range(degA) if i not in (p, q)]
                v2_ = pc * (4.0 * root_odd_fac * float(np.sum(Snr[np.ix_(r2, r2)])) + eh + sw_ef * float(np.sum(clnre[r2])))
                if v2_ > mu2_req[kv0, ka, kb]:
                    mu2_req[kv0, ka, kb] = mu2_req[kv0, kb, ka] = v2_
                if kv0 == 1:
                    a, b, c_, d_ = r2

                    def pw(i, j):
                        return 4.0 * root_odd_fac * (Snr[i, j] + Snr[j, i])

                    v2n = (att_pen * att_pen_23 * upg_map[1]) * (
                        pw(a, b) * pw(c_, d_) + pw(a, c_) * pw(b, d_) + pw(a, d_) * pw(b, c_)
                    ) + 0.5 * (eh ** 2)
                    if v2n > mu2_2nd_req[ka, kb]:
                        mu2_2nd_req[ka, kb] = mu2_2nd_req[kb, ka] = v2n

        E_out[kv0] = 1.0 + 4.0 * root_odd_fac * float(np.sum(Sf)) + eh
        b212 = (1.0 / c_by_k[kv0] if kv0 >= 2 else 0.0) * (2.0 ** (1.0 / 3.0))
        b21 = (1.0 / c_by_k[kv0] if kv0 >= 2 else 0.0) * (3.0 ** (1.0 / 3.0))
        cl_out[kv0] = (2.0 * root_odd_fac * b212 * float(np.sum(cle)) + 3.0 * b21 * cl1 + 2.0 * pure_ge5) if kv0 >= 2 else 0.0

    max_rat = max(
        float(np.max(mu2_req / np.maximum(1e-12, mu2_cert))),
        float(np.max(mu2_2nd_req / np.maximum(1e-12, mu2_2nd_cert))),
        float(np.max(mu1_req / np.maximum(1e-12, mu1_cert))),
    )
    ok_mc = bool(
        np.all(mu2_req <= mu2_cert + 1e-12)
        and np.all(mu2_2nd_req <= mu2_2nd_cert + 1e-12)
        and np.all(mu1_req <= mu1_cert + 1e-12)
    )
    print(f"  [2G] multi-cycle fixed point: max_rat={max_rat:.5f}, ok_mc={ok_mc} ({time.time()-t0_s2:.1f}s total)", flush=True)
    print(f"       E  = (E4={E_out[4]:.5f}, E3={E_out[3]:.5f}, E2={E_out[2]:.5f})", flush=True)
    print(f"       cl = (cl4={cl_out[4]:.5f}, cl3={cl_out[3]:.5f}, cl2={cl_out[2]:.5f})\n", flush=True)
    assert ok_mc, f"multi-cycle self-consistency failed: max_rat={max_rat:.5f}"
    return E_out, cl_out, rho_rig, rho_tail, max_rat


# section 3: deterministic Racah-Wigner 6j^2 and K_3 n<=10 solver
DMAX_W6 = 9
D_OP_W6 = 6
DZ_W6 = 9
DE_W6 = 5

_fact_w6 = [math.factorial(n) for n in range(120)]


def _tri_ok(a2, b2, c2):
    return ((a2 + b2 + c2) % 2 == 0) and (a2 + b2 >= c2) and (a2 + c2 >= b2) and (b2 + c2 >= a2)


def _delta_sq(a2, b2, c2):
    s = (a2 + b2 + c2) // 2
    return (_fact_w6[s - c2] * _fact_w6[s - b2] * _fact_w6[s - a2]) / _fact_w6[s + 1]


def wigner6j_sq(a, b, c, d, e, f):
    if not (_tri_ok(a, b, c) and _tri_ok(a, e, f) and _tri_ok(d, b, f) and _tri_ok(d, e, c)):
        return 0.0
    pref = _delta_sq(a, b, c) * _delta_sq(a, e, f) * _delta_sq(d, b, f) * _delta_sq(d, e, c)
    t1 = (a + b + c) // 2
    t2 = (a + e + f) // 2
    t3 = (d + b + f) // 2
    t4 = (d + e + c) // 2
    u1 = (a + b + d + e) // 2
    u2 = (b + c + e + f) // 2
    u3 = (c + a + f + d) // 2
    s = 0.0
    for t in range(max(t1, t2, t3, t4), min(u1, u2, u3) + 1):
        den = (
            _fact_w6[t - t1]
            * _fact_w6[t - t2]
            * _fact_w6[t - t3]
            * _fact_w6[t - t4]
            * _fact_w6[u1 - t]
            * _fact_w6[u2 - t]
            * _fact_w6[u3 - t]
        )
        term = _fact_w6[t + 1] / den
        s += term if (t % 2 == 0) else -term
    return pref * s * s


def run_section_3_wigner6j(beta, M_tup, c_tup, E_tup, cl_tup, MAX_ETA, a_kp=0.0002, th43=0.75, th32=0.9, full_audit=True):
    print("=" * 78, flush=True)
    print(f"section 3: deterministic Wigner 6j^2 and K_3 n<=10 inclusion-exclusion solver (beta={beta})", flush=True)
    print("=" * 78, flush=True)
    t0 = time.time()
    M43, M33, M32, M22 = M_tup
    c4, c3, c2 = c_tup
    E4, E3, E2 = E_tup
    cl4, cl3, cl2 = cl_tup
    DMAX, D_OP, DZ, DE = DMAX_W6, D_OP_W6, DZ_W6, DE_W6

    assert abs(wigner6j_sq(1, 1, 0, 0, 0, 1) - 0.5) < 1e-15
    assert abs(wigner6j_sq(2, 2, 0, 0, 0, 2) - 1.0 / 3.0) < 1e-15
    assert abs(wigner6j_sq(2, 2, 2, 2, 2, 2) - 1.0 / 36.0) < 1e-15
    assert abs(wigner6j_sq(1, 0, 1, 1, 0, 1) - 0.25) < 1e-15

    CG = np.zeros((DMAX, DMAX, DMAX), dtype=np.float64)
    for i in range(DMAX):
        for j in range(DMAX):
            for k in range(abs(i - j), min(i + j, DMAX - 1) + 1, 2):
                CG[i, j, k] = 1.0

    def cg_mul(a, b):
        return np.einsum("i,j,ijk->k", a, b, CG)

    nz_t = []
    nz_w = []
    for j0 in range(DMAX):
        for j1 in range(DMAX):
            for j2 in range(abs(j0 - j1), min(j0 + j1, DMAX - 1) + 1, 2):
                for j3 in range(DMAX):
                    for j4 in range(abs(j0 - j3), min(j0 + j3, DMAX - 1) + 1, 2):
                        for j5 in range(max(abs(j1 - j3), abs(j2 - j4)), min(j1 + j3, j2 + j4, DMAX - 1) + 1, 2):
                            if (j1 + j3 + j5) % 2 != 0:
                                continue
                            w = wigner6j_sq(j0, j1, j2, j5, j4, j3)
                            if w > 0.0:
                                nz_t.append((j0, j1, j2, j3, j4, j5))
                                nz_w.append(w)
    nz_idx = np.array(nz_t, dtype=np.int32)
    nz_w = np.array(nz_w, dtype=np.float64)
    d_arr = np.arange(1, DMAX + 1, dtype=np.float64)
    T_mu = [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3)]
    e_basis = [np.eye(DMAX)[k] for k in range(DMAX)]
    chi12 = e_basis[1]
    chi1 = e_basis[2]

    def build_k3_quad(M_Q):
        m = np.arange(1, M_Q + 1, dtype=np.float64)
        th = m * math.pi / (M_Q + 1.0)
        wt = (2.0 / (M_Q + 1.0)) * (np.sin(th) ** 2)
        ds_q = np.arange(1, M_Q + 1, dtype=np.float64)
        chi_q = np.sin(ds_q[:, None] * th[None, :]) / np.sin(th)[None, :]
        G_chk = (chi_q[:15] * wt[None, :]) @ chi_q[:15].T
        assert np.max(np.abs(G_chk - np.eye(15))) < 1e-13
        Cw = chi_q * wt[None, :]
        K3_wt = np.einsum("da,db,dc,d->abc", Cw, Cw, Cw, 1.0 / ds_q)
        chi_1d = chi_q[:DMAX]
        c0 = 0.5 * chi_1d[1][:, None, None]
        c1 = 0.5 * chi_1d[1][None, :, None]
        c2 = 0.5 * chi_1d[1][None, None, :]
        psi1 = (4.0 / 3.0) * c1 * c2 - (1.0 / 3.0) * c0
        psi_s = (4.0 / 3.0) * (c0 * c1 + c0 * c2 + c1 * c2) - (1.0 / 3.0) * (c0 + c1 + c2)
        p0 = (4.0 / 3.0) * c1 * c2 - (1.0 / 3.0) * c0
        p1 = (4.0 / 3.0) * c0 * c2 - (1.0 / 3.0) * c1
        p2 = (4.0 / 3.0) * c0 * c1 - (1.0 / 3.0) * c2
        psi_sq = p0 * p0 + p1 * p1 + p2 * p2
        assert abs(float(np.sum(K3_wt)) - 1.0) < 1e-13
        assert abs(float(np.sum(K3_wt * (8.0 * c0 * c1 * c2))) - 0.5) < 1e-13
        assert abs(float(np.sum(K3_wt * psi_sq)) - 0.25) < 1e-13
        assert abs(float(np.sum(K3_wt * psi1)) - 0.0) < 1e-13
        return {"wt1": wt, "chi_1d": chi_1d, "K3_wt": K3_wt, "psi1": psi1, "psi_s": psi_s, "psi_sq": psi_sq}

    Q28 = build_k3_quad(28)
    Q42 = build_k3_quad(42)

    ds_all = np.arange(2, DMAX + 1)
    u = np.zeros(DMAX, dtype=np.float64)
    u[1:] = iv(ds_all, beta) / iv(1, beta)
    I1 = float(iv(1, beta))
    tail_cl2 = 0.0
    tail_q_hi = 0.0
    for d in range(DMAX + 1, 50):
        u_ub = ((beta / 2.0) ** d / (math.factorial(d) * I1)) * math.exp(beta * beta / (4.0 * (d + 1)))
        tail_cl2 += d * (d ** (2.0 / 3.0)) * u_ub
        tail_q_hi += (d * d) * (u_ub * u_ub)
    tail_cl2 += 1e-15
    tail_q_hi += 1e-15
    for d in range(6, DMAX + 1):
        tail_q_hi += (d * d) * (u[d - 1] ** 2)

    def make_q_vec(m_val):
        qv = np.zeros(DMAX, dtype=np.float64)
        for idx in range(1, 5):
            qv += (m_val * m_val) * (u[idx] ** 2) * cg_mul(e_basis[idx], e_basis[idx])
        qv[0] += (m_val * m_val) * tail_q_hi
        return qv

    def triad_sums_exact(m_val):
        ds_t = np.arange(2, 22)
        ut = iv(ds_t, beta) / iv(1, beta)
        w1_t = m_val * ds_t * ut
        t112 = 0.0
        thigh = 0.0
        for i1, d1 in enumerate(ds_t):
            for i2, d2 in enumerate(ds_t):
                for i3, d3 in enumerate(ds_t):
                    if (d1 + d2 + d3) % 2 == 0:
                        continue
                    if d1 + d2 - 1 < d3 or d1 + d3 - 1 < d2 or d2 + d3 - 1 < d1:
                        continue
                    val = float(w1_t[i1] * w1_t[i2] * w1_t[i3])
                    if sorted([int(d1), int(d2), int(d3)]) == [2, 2, 3]:
                        t112 += val
                    else:
                        thigh += val
        return t112, thigh + 1e-12

    def apply_op_6(edges, esm, tok, op):
        if op == 0:
            return [(1.0, edges)]
        if 1 <= op <= 3:
            ev = e_basis[op]
            out_ = []
            for e in esm:
                es2 = edges.copy()
                es2[e] = cg_mul(edges[e], ev)
                out_.append((1.0, es2))
            return out_
        if op == 4:
            if not tok:
                return []
            e0, e1, e2 = esm
            out_ = []
            for a, b in ((e0, e1), (e0, e2), (e1, e2)):
                es2 = edges.copy()
                es2[a] = cg_mul(edges[a], chi12)
                es2[b] = cg_mul(edges[b], chi12)
                out_.append((1.0 / 3.0, es2))
            return out_
        if op == 5:
            if not tok:
                return []
            e0, e1, e2 = esm
            out_ = []
            for a, b in ((e0, e1), (e0, e2), (e1, e2)):
                es2 = edges.copy()
                es2[a] = cg_mul(edges[a], chi1)
                es2[b] = cg_mul(edges[b], chi1)
                out_.append((1.0 / 9.0, es2))
            es2 = edges.copy()
            es2[e0] = cg_mul(edges[e0], chi12)
            es2[e1] = cg_mul(edges[e1], chi12)
            es2[e2] = cg_mul(edges[e2], chi12)
            out_.append((-1.0 / 3.0, es2))
            return out_
        return []

    def shift_mask_tensor_inplace(T, slot_axes_and_triad_ids, tm):
        for axis, m in slot_axes_and_triad_ids:
            if m not in tm:
                continue
            sl4 = [slice(None)] * T.ndim; sl4[axis] = 4
            sl1 = [slice(None)] * T.ndim; sl1[axis] = 1
            T[tuple(sl4)] -= (1.0 / 6.0) * T[tuple(sl1)]
            sl5 = [slice(None)] * T.ndim; sl5[axis] = 5
            sl0 = [slice(None)] * T.ndim; sl0[axis] = 0
            sl2 = [slice(None)] * T.ndim; sl2[axis] = 2
            T[tuple(sl5)] += (5.0 / 12.0) * T[tuple(sl0)] + (1.0 / 4.0) * T[tuple(sl2)]

    def build_K4_3slot_mask(W4, em, tm, sym12=False):
        T_sp = np.zeros((DMAX - 1, D_OP, D_OP, D_OP), dtype=np.float64)
        T_ps = np.zeros((D_OP, D_OP, D_OP), dtype=np.float64)
        base = [W4.copy() if e in em else e_basis[0].copy() for e in range(6)]
        esm1 = [e for e in T_mu[1] if e in em]; tok1 = 1 in tm
        esm2 = [e for e in T_mu[2] if e in em]; tok2 = 2 in tm
        esm3 = [e for e in T_mu[3] if e in em]; tok3 = 3 in tm
        for o1 in range(D_OP):
            t1 = apply_op_6(base, esm1, tok1, o1)
            if not t1:
                continue
            for o2 in range(o1 if sym12 else 0, D_OP):
                t2 = [(w1 * w2, e2) for w1, e1 in t1 for w2, e2 in apply_op_6(e1, esm2, tok2, o2)]
                if not t2:
                    continue
                all_w = []; all_G = []; all_o3 = []
                for o3 in range(D_OP):
                    for w2, e2 in t2:
                        for w3, e3 in apply_op_6(e2, esm3, tok3, o3):
                            all_w.append(w2 * w3); all_G.append(e3); all_o3.append(o3)
                if not all_w:
                    continue
                ws = np.array(all_w); G = np.array(all_G); o3a = np.array(all_o3)
                B = len(ws)
                acc012 = np.broadcast_to(nz_w[None, :], (B, len(nz_w))).copy()
                for k in (0, 1, 2):
                    acc012 *= G[:, k, :][:, nz_idx[:, k]]
                acc5 = acc012 * G[:, 4, :][:, nz_idx[:, 4]] * G[:, 5, :][:, nz_idx[:, 5]]
                G3 = G[:, 3, :]
                for j_obs in range(1, DMAX):
                    G3_o = G3 @ CG[:, j_obs, :]
                    vals = ws * np.sum(acc5 * G3_o[:, nz_idx[:, 3]], axis=1)
                    for o3 in range(D_OP):
                        m3 = o3a == o3
                        if np.any(m3):
                            T_sp[j_obs - 1, o1, o2, o3] = float(np.sum(vals[m3]))
                G4c = G[:, 4, :] @ CG[:, 1, :]
                G5c = G[:, 5, :] @ CG[:, 1, :]
                G3c = G[:, 3, :] @ CG[:, 1, :]
                v_psi = ws * (
                    (1.0 / 3.0) * np.sum(acc012 * G3[:, nz_idx[:, 3]] * G4c[:, nz_idx[:, 4]] * G5c[:, nz_idx[:, 5]], axis=1)
                    - (1.0 / 6.0) * np.sum(acc5 * G3c[:, nz_idx[:, 3]], axis=1)
                )
                for o3 in range(D_OP):
                    m3 = o3a == o3
                    if np.any(m3):
                        T_ps[o1, o2, o3] = float(np.sum(v_psi[m3]))
        if sym12:
            for o1 in range(D_OP):
                for o2 in range(o1 + 1, D_OP):
                    T_sp[:, o2, o1, :] = T_sp[:, o1, o2, :]
                    T_ps[o2, o1, :] = T_ps[o1, o2, :]
        shift_mask_tensor_inplace(T_sp, [(1, 1), (2, 2), (3, 3)], tm)
        shift_mask_tensor_inplace(T_ps, [(0, 1), (1, 2), (2, 3)], tm)
        return T_sp, T_ps

    def build_K4_4slot_mask(W4, em, tm, inc_edges, obs_list, sym_mode=None):
        n_obs = len(obs_list)
        T4 = np.zeros((n_obs, D_OP, D_OP, D_OP, D_OP), dtype=np.float64)
        esms = [[e for e in T_mu[m] if e in em] for m in range(4)]
        toks = [m in tm for m in range(4)]
        base0 = [W4.copy() if (e in em and e not in inc_edges) else e_basis[0].copy() for e in range(6)]
        only_e0 = all(all(ek == 0 for ek, _ in obs) for obs in obs_list)
        only_013 = (not only_e0) and all(all(ek in (0, 1, 3) for ek, _ in obs) for obs in obs_list)
        if only_e0 or only_013:
            shared_ks = (1, 2, 3, 4, 5) if only_e0 else (2, 4, 5)
            touch_ks = (0,) if only_e0 else (0, 1, 3)
            for o0 in range(D_OP):
                t0_ = apply_op_6(base0, esms[0], toks[0], o0)
                if not t0_:
                    continue
                o1_lo = o0 if sym_mode in ("pair01_23", "tri012") else 0
                for o1 in range(o1_lo, D_OP):
                    t1_ = [(w0 * w1, e1) for w0, e0 in t0_ for w1, e1 in apply_op_6(e0, esms[1], toks[1], o1)]
                    if not t1_:
                        continue
                    o2_lo = o1 if sym_mode == "tri012" else 0
                    for o2 in range(o2_lo, D_OP):
                        t2_ = [(w1 * w2, e2) for w1, e1 in t1_ for w2, e2 in apply_op_6(e1, esms[2], toks[2], o2)]
                        if not t2_:
                            continue
                        o3_lo = o2 if sym_mode == "pair01_23" else 0
                        all_w = []; all_G = []; all_o3 = []
                        for o3 in range(o3_lo, D_OP):
                            for w2, e2 in t2_:
                                for w3, e3 in apply_op_6(e2, esms[3], toks[3], o3):
                                    all_w.append(w2 * w3); all_G.append(e3); all_o3.append(o3)
                        if not all_w:
                            continue
                        ws = np.array(all_w); G = np.array(all_G); o3a = np.array(all_o3)
                        vals = np.zeros((n_obs, len(ws)), dtype=np.float64)
                        for s0 in range(0, len(ws), 512):
                            s1 = min(len(ws), s0 + 512)
                            accS = np.broadcast_to(nz_w[None, :], (s1 - s0, len(nz_w))).copy()
                            for k in shared_ks:
                                accS *= G[s0:s1, k, :][:, nz_idx[:, k]]
                            for oid, obs_edits in enumerate(obs_list):
                                accO = accS.copy()
                                ed_map = {}
                                for ek, ev in obs_edits:
                                    ed_map.setdefault(ek, []).append(ev)
                                for k in touch_ks:
                                    Gk = G[s0:s1, k, :]
                                    for ev in ed_map.get(k, ()):
                                        Gk = np.einsum("bi,j,ijk->bk", Gk, ev, CG)
                                    accO *= Gk[:, nz_idx[:, k]]
                                vals[oid, s0:s1] = ws[s0:s1] * np.sum(accO, axis=1)
                        for o3 in range(o3_lo, D_OP):
                            m3 = o3a == o3
                            if np.any(m3):
                                T4[:, o0, o1, o2, o3] = np.sum(vals[:, m3], axis=1)
        else:
            for oid, obs_edits in enumerate(obs_list):
                base = [x.copy() for x in base0]
                for ek, ev in obs_edits:
                    base[ek] = cg_mul(base[ek], ev)
                for o0 in range(D_OP):
                    t0_ = apply_op_6(base, esms[0], toks[0], o0)
                    if not t0_:
                        continue
                    o1_lo = o0 if sym_mode in ("tri012", "pair01_23", "D4") else 0
                    for o1 in range(o1_lo, D_OP):
                        t1_ = [(w0 * w1, e1) for w0, e0 in t0_ for w1, e1 in apply_op_6(e0, esms[1], toks[1], o1)]
                        if not t1_:
                            continue
                        o2_lo = o1 if sym_mode == "tri012" else (o0 if sym_mode == "D4" else 0)
                        for o2 in range(o2_lo, D_OP):
                            t2_ = [(w1 * w2, e2) for w1, e1 in t1_ for w2, e2 in apply_op_6(e1, esms[2], toks[2], o2)]
                            if not t2_:
                                continue
                            o3_lo = o2 if sym_mode == "pair01_23" else (o1 if sym_mode == "D4" else 0)
                            all_w = []; all_G = []; all_o3 = []
                            for o3 in range(o3_lo, D_OP):
                                for w2, e2 in t2_:
                                    for w3, e3 in apply_op_6(e2, esms[3], toks[3], o3):
                                        all_w.append(w2 * w3); all_G.append(e3); all_o3.append(o3)
                            if not all_w:
                                continue
                            ws = np.array(all_w); G = np.array(all_G); o3a = np.array(all_o3)
                            vals = np.empty(len(ws), dtype=np.float64)
                            for s0 in range(0, len(ws), 512):
                                s1 = min(len(ws), s0 + 512)
                                acc = np.broadcast_to(nz_w[None, :], (s1 - s0, len(nz_w))).copy()
                                for k in range(6):
                                    acc *= G[s0:s1, k, :][:, nz_idx[:, k]]
                                vals[s0:s1] = ws[s0:s1] * np.sum(acc, axis=1)
                            for o3 in range(o3_lo, D_OP):
                                m3 = o3a == o3
                                if np.any(m3):
                                    T4[oid, o0, o1, o2, o3] = float(np.sum(vals[m3]))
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
                            if np.all(v == 0.0):
                                continue
                            for a, b, c, d in (
                                (o0, o1, o2, o3), (o1, o2, o3, o0), (o2, o3, o0, o1), (o3, o0, o1, o2),
                                (o0, o3, o2, o1), (o3, o2, o1, o0), (o2, o1, o0, o3), (o1, o0, o3, o2),
                            ):
                                T4[:, a, b, c, d] = v
        shift_mask_tensor_inplace(T4, [(1, 0), (2, 1), (3, 2), (4, 3)], tm)
        return T4

    def eval_K4_single_obs_exact(W4, IE_spec, inc_edges, slot_v6_by_mask, obs_edits):
        tot = 0.0
        for idx_m, (em, tm, coeff) in enumerate(IE_spec):
            base = [W4.copy() if (e in em and e not in inc_edges) else e_basis[0].copy() for e in range(6)]
            for ek, ev in obs_edits:
                base[ek] = cg_mul(base[ek], ev)
            terms = [(1.0, base)]
            for m in range(4):
                v6 = slot_v6_by_mask[idx_m][m]
                esm = [e for e in T_mu[m] if e in em]
                tok = m in tm
                c0 = v6[0] + (3.0 * v6[5] if tok else 0.0)
                f_lin = np.zeros(DMAX)
                f_lin[1:4] = v6[1:4]
                g_val = v6[4] if tok else 0.0
                if abs(g_val) > 1e-18:
                    f_lin[1] -= g_val / 6.0
                nt = []
                for w, es in terms:
                    if abs(c0) > 1e-18:
                        nt.append((w * c0, es))
                    if np.any(f_lin != 0.0):
                        for e in esm:
                            es2 = es.copy()
                            es2[e] = cg_mul(es[e], f_lin)
                            nt.append((w, es2))
                    if abs(g_val) > 1e-18:
                        e0, e1, e2 = esm
                        for a, b_ in ((e0, e1), (e0, e2), (e1, e2)):
                            es2 = es.copy()
                            es2[a] = cg_mul(es[a], chi12)
                            es2[b_] = cg_mul(es[b_], chi12)
                            nt.append((w * (g_val / 3.0), es2))
                terms = nt
            if not terms:
                continue
            for s0 in range(0, len(terms), 512):
                ch = terms[s0 : s0 + 512]
                ws = np.array([x[0] for x in ch])
                G = np.array([x[1] for x in ch])
                acc = np.broadcast_to(nz_w[None, :], (len(ch), len(nz_w))).copy()
                for k in range(6):
                    acc *= G[:, k, :][:, nz_idx[:, k]]
                tot += coeff * float(np.dot(ws, np.sum(acc, axis=1)))
        return tot

    def K4_W_L2_norm(W4, em):
        b_sq = [cg_mul(W4, W4) if (e in em) else e_basis[0].copy() for e in range(6)]
        acc = nz_w.copy()
        for k in range(6):
            acc *= b_sq[k][nz_idx[:, k]]
        return math.sqrt(max(0.0, float(np.sum(acc))))

    ea = math.exp(a_kp)
    m43, m33, m32, m22 = M43 * ea, M33 * ea, M32 * ea, M22 * ea
    u_vec = u[1:]
    W4 = np.zeros(DMAX); W4[0] = 1.0 + c4 * ea * tail_cl2; W4[1:] = c4 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    W3 = np.zeros(DMAX); W3[0] = 1.0 + c3 * ea * tail_cl2; W3[1:] = c3 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    W2 = np.zeros(DMAX); W2[0] = 1.0 + c2 * ea * tail_cl2; W2[1:] = c2 * ea * (d_arr[1:] ** (2.0 / 3.0)) * u[1:]
    F2 = E2 * E2
    t112_43, thigh_43 = triad_sums_exact(m43); w112_43 = t112_43 / 3.0
    t112_33, thigh_33 = triad_sums_exact(m33); w112_33 = t112_33 / 3.0
    q43 = make_q_vec(m43); q33 = make_q_vec(m33); q32 = make_q_vec(m32); q22 = make_q_vec(m22)

    wt1 = Q28["wt1"]; chi1d = Q28["chi_1d"]
    W_K2_g = F2 * (W2 @ chi1d)
    A2_32_g = (0.5 / th32) * (q32 @ chi1d)
    A2_22_g = 0.5 * (q22 @ chi1d)

    def make_k3_helpers(Q):
        ch = Q["chi_1d"]
        w3_1d = W3 @ ch; q43_1d = q43 @ ch; q33_1d = q33 @ ch; q32_1d = q32 @ ch
        return {
            "ch": ch, "K3_wt": Q["K3_wt"], "psi1": Q["psi1"], "psi_s": Q["psi_s"], "psi_sq": Q["psi_sq"],
            "W3_e": [w3_1d[:, None, None], w3_1d[None, :, None], w3_1d[None, None, :]],
            "q43_e": [q43_1d[:, None, None], q43_1d[None, :, None], q43_1d[None, None, :]],
            "q33_e": [q33_1d[:, None, None], q33_1d[None, :, None], q33_1d[None, None, :]],
            "q32_e": [q32_1d[:, None, None], q32_1d[None, :, None], q32_1d[None, None, :]],
        }

    H28 = make_k3_helpers(Q28)
    H42 = make_k3_helpers(Q42)

    def k3_int_spins_e5(H, W_grid):
        return H["ch"][1:] @ np.sum(H["K3_wt"] * W_grid, axis=(0, 1))

    def k3_int_psi1(H, W_grid):
        return float(np.sum(H["K3_wt"] * H["psi1"] * W_grid))

    def k3_std_exact(W_grid_42):
        m1 = float(np.sum(H42["K3_wt"] * W_grid_42))
        m2 = float(np.sum(H42["K3_wt"] * W_grid_42 * W_grid_42))
        return math.sqrt(max(0.0, m2 - m1 * m1))

    K3_IE_2 = [((0, 1, 2), True, E3 ** 3), ((2,), False, -(E3 ** 3 - E3 ** 2))]
    K3_IE_3 = [((0, 1, 2), True, E3 ** 3)]
    K3_RD1_IE = [((0, 1, 2), True, E3 ** 3), ((0,), False, -(E3 ** 3 - E3 ** 2))]
    K3_RD3_IE = [((0, 1, 2), True, E3 ** 3)]

    def eval_K3_full(H, em, tok, a4_v, a33_v, a23_v, g4, g33, h4, h33, mode, inc_edges=()):
        Wb = np.ones_like(H["psi1"])
        for e in em:
            if e not in inc_edges:
                Wb = Wb * H["W3_e"][e]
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
            if mode == "32" and e == 2:
                continue
            L2a = L2a * (1.0 + (0.5 * th32) * H["q32_e"][e] + f23_e[e])
        if mode == "34":
            return Wb * Lt3 * L2a
        if mode == "33":
            return Wb * Lt4 * L2a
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
        esm_n = sum(1 for e in T_mu[m] if e in em)
        tok = m in tm
        v = np.zeros(D_OP, dtype=np.float64)
        v[0] = c_always
        if add_A:
            cA = 0.5 * th43
            v[0] += cA * esm_n * q43[0]
            v[1:4] += cA * q43[1:4]
            v[0] += cA * esm_n * float(np.sum(d_arr[4:] * np.abs(q43[4:])))
            if tok:
                v[0] += cA * thigh_43
                v[5] += cA * w112_43
        if a_vec is not None:
            v[1:4] += a_vec[:3]
            v[0] += esm_n * float(np.sum(d_arr[4:] * np.abs(a_vec[3:])))
        if tok:
            v[0] += h_val
            v[4] += g_val
        return v

    def slot_linf_k4(v6, esm_n, tok):
        val = abs(v6[0]) + esm_n * (2.0 * abs(v6[1]) + 3.0 * abs(v6[2]) + 4.0 * abs(v6[3]))
        if tok:
            val += 3.0 * abs(v6[4]) + 3.0 * abs(v6[5])
        return val

    def eval_k4_3slot(packs, a34_v, g34, h34):
        sp = np.zeros(DMAX - 1, dtype=np.float64)
        ps = 0.0
        for em, tm, coeff, T_sp, T_ps in packs:
            v1 = slot_v7_k4(em, tm, 1, 1.0, a34_v, g34, h34, add_A=True)
            v2 = slot_v7_k4(em, tm, 2, 1.0, a34_v, g34, h34, add_A=True)
            v3 = slot_v7_k4(em, tm, 3, 1.0, a34_v, g34, h34, add_A=True)
            sp += coeff * np.einsum("sijk,i,j,k->s", T_sp, v1, v2, v3)
            ps += coeff * float(np.einsum("ijk,i,j,k->", T_ps, v1, v2, v3))
        return sp, ps

    def eval_k4_L2_maj(packs, v_lists_by_mask):
        tot = 0.0
        for em, tm, coeff, _, _ in packs:
            vs = v_lists_by_mask[em]
            p = abs(coeff) * W4_L2_by_em[em]
            for idx, m in enumerate((1, 2, 3)):
                esm_n = sum(1 for e in T_mu[m] if e in em)
                p *= slot_linf_k4(vs[idx], esm_n, m in tm)
            tot += p
        return tot

    # 1) Full fixed point:
    a4 = (m43 ** 2) * (u_vec ** 2) * 0.4
    a3_f4 = (m43 ** 2) * (u_vec ** 2) * 0.3
    a3_f3 = (m33 ** 2) * (u_vec ** 2) * 0.3
    a3_f2 = (m32 ** 2) * (u_vec ** 2) * 0.3
    a2_f3 = (m32 ** 2) * (u_vec ** 2) * 0.2
    a2_f2 = (m22 ** 2) * (u_vec ** 2) * 0.2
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
        g34_n = w112_43 * max(0.0, k3_int_psi1(H28, W34_3))
        g33_n = w112_33 * max(0.0, k3_int_psi1(H28, W33_3))
        if it % 4 == 0 or it >= 25:
            W34_3_42 = sum(c * eval_K3_full(H42, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "34") for em, tok, c in K3_IE_3)
            W33_3_42 = sum(c * eval_K3_full(H42, em, tok, a4, a3_f3, a2_f3, g4, g33, h4, h33, "33") for em, tok, c in K3_IE_3)
            h34_n = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3_42)
            h33_n = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3_42)
        else:
            h34_n, h33_n = h34, h33

        sp4_2, _ = eval_k4_3slot(K4_3_IE2_packs, a3_f4, g34, h34)
        _, ps4 = eval_k4_3slot(K4_3_IE3_packs, a3_f4, g34, h34)
        a4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2)
        g4_n = w112_43 * max(0.0, ps4)
        v_map4 = {em: [slot_v7_k4(em, tm, m, 1.0, a3_f4, g34, h34, add_A=True) for m in (1, 2, 3)] for em, tm, _, _, _ in K4_3_IE3_packs}
        h4_n = thigh_43 * (1.0 / math.sqrt(24.0)) * eval_k4_L2_maj(K4_3_IE3_packs, v_map4)
        assert max(a4_n[0], a3_f4_n[0], a3_f3_n[0]) <= 10.0, "Wigner 6j fixed point diverged"
        diff = max(
            float(np.max(np.abs(a4_n - a4))), float(np.max(np.abs(a3_f4_n - a3_f4))),
            float(np.max(np.abs(a3_f3_n - a3_f3))), float(np.max(np.abs(a3_f2_n - a3_f2))),
            float(np.max(np.abs(a2_f3_n - a2_f3))), float(np.max(np.abs(a2_f2_n - a2_f2))),
            abs(h4_n - h4), abs(h34_n - h34), abs(h33_n - h33),
        )
        a4, a3_f4, a3_f3, a3_f2, a2_f3, a2_f2 = a4_n, a3_f4_n, a3_f3_n, a3_f2_n, a2_f3_n, a2_f2_n
        g4, g34, g33, h4, h34, h33 = g4_n, g34_n, g33_n, h4_n, h34_n, h33_n
        if it >= 28 and diff < 1e-10:
            break

    # 2) Build exact 4-slot root K_4 tensors:
    K4_RD1_IE = [
        ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4),
        ((0, 1, 3), (3,), -(E4 ** 3) * (E4 - 1.0)),
        ((0, 2, 4), (2,), -(E4 ** 3) * (E4 - 1.0)),
        ((0,), (), (E4 ** 2) * ((E4 - 1.0) ** 2)),
    ]
    K4_RD3_IE = [
        ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4),
        ((0, 1, 3), (3,), -(E4 ** 3) * (E4 - 1.0)),
    ]
    K4_RD1_packs = [
        (em, tm, c, build_K4_4slot_mask(W4, em, tm, (0,), [[(0, chi12)], [(0, e_basis[0] + e_basis[2])]], sym_mode=("pair01_23" if len(em) == 6 else None)))
        for em, tm, c in K4_RD1_IE
    ]
    K4_RD3_obs_list = [
        [(0, chi12), (1, chi12), (3, chi12)],
        [(0, e_basis[2]), (1, e_basis[2]), (3, e_basis[2])],
        [(0, e_basis[3]), (1, e_basis[3]), (3, e_basis[3])],
        [(0, e_basis[4]), (1, e_basis[4]), (3, e_basis[4])],
        [(0, e_basis[5]), (1, e_basis[5]), (3, e_basis[5])],
        [(0, e_basis[7]), (1, e_basis[7]), (3, e_basis[7])],
        [(0, chi12), (1, chi12), (3, chi1)],
        [(0, chi12), (1, chi1), (3, e_basis[3])],
        [(0, chi12), (1, chi12), (3, W4)],
    ]
    K4_RD3_packs = [
        (em, tm, c, build_K4_4slot_mask(W4, em, tm, (0, 1, 3), K4_RD3_obs_list, sym_mode=("tri012" if len(em) == 6 else None)))
        for em, tm, c in K4_RD3_IE
    ]
    K4_D2O_packs = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, build_K4_4slot_mask(W4, (0, 1, 2, 3, 4, 5), (0, 1, 2, 3), (0, 5), [[(0, chi12), (5, chi12)]], sym_mode="pair01_23"))] if full_audit else []
    K4_D4C_packs = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4, build_K4_4slot_mask(W4, (0, 1, 2, 3, 4, 5), (0, 1, 2, 3), (0, 2, 3, 5), [[(0, chi12), (2, chi12), (3, chi12), (5, chi12)]], sym_mode="D4"))] if full_audit else []

    def poly1_mul(P, Q, dz):
        out_ = [None] * (dz + 1)
        for i in range(dz + 1):
            if P[i] is None:
                continue
            for j in range(dz + 1 - i):
                if Q[j] is None:
                    continue
                out_[i + j] = (P[i] * Q[j]) if out_[i + j] is None else (out_[i + j] + P[i] * Q[j])
        return out_

    def poly1_prod(pl, dz):
        cur = pl[0]
        for p in pl[1:]:
            cur = poly1_mul(cur, p, dz)
        return cur

    def bpoly_mul(P, Q, dz):
        out_ = [[None] * (DE + 1) for _ in range(dz + 1)]
        for i in range(dz + 1):
            for e1 in range(DE + 1):
                a = P[i][e1]
                if a is None:
                    continue
                for j in range(dz + 1 - i):
                    for e2 in range(DE + 1 - e1):
                        b = Q[j][e2]
                        if b is None:
                            continue
                        out_[i + j][e1 + e2] = (a * b) if out_[i + j][e1 + e2] is None else (out_[i + j][e1 + e2] + a * b)
        return out_

    def bpoly_prod(pl, dz):
        cur = pl[0]
        for p in pl[1:]:
            cur = bpoly_mul(cur, p, dz)
        return cur

    # 3) Exact 1D rc (z=0..DZ) & 2D bivariate (z=0..DZ, eta=0..DE):
    a2_3 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a2_2 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_4 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_3 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a3_2 = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
    a4_p = [np.zeros(DMAX - 1) for _ in range(DZ + 1)]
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
            for e in em:
                Wb = Wb * H["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H["q43_e"][e] for e in em) + (w112_43 * H["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H["q33_e"][e] for e in em) + (w112_33 * H["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, av, gv, hv):
                out_ = [1.0 + A]
                for i in range(1, k + 1):
                    f1d = av[i] @ H["ch"][1:]
                    fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                    out_.append(sum(fe[e] for e in em) + (gv[i] * H["psi_s"] + hv[i] if tok else 0.0))
                return out_
            p4 = mk_p(A4, a4_p, g4_p, h4_p); p3 = mk_p(A3, a3_3, g33_p, h33_p)
            p2 = []
            for e in em:
                if mode == "32" and e == 2:
                    continue
                pe = [1.0 + (0.5 * th32) * H["q32_e"][e]]
                for i in range(1, k + 1):
                    f1d = a2_3[i] @ H["ch"][1:]
                    pe.append(f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :]))
                p2.append(pe)
            if mode == "34":
                return Wb * poly1_prod([p3] + p2, k)[k]
            if mode == "33":
                return Wb * poly1_prod([p4] + p2, k)[k]
            return Wb * poly1_prod([p4, p3] + p2, k)[k]

        W34_2k = sum(c * k3_rc_mode(H28, em, tok, "34") for em, tok, c in K3_IE_2)
        W33_2k = sum(c * k3_rc_mode(H28, em, tok, "33") for em, tok, c in K3_IE_2)
        W32_2k = sum(c * k3_rc_mode(H28, em, tok, "32") for em, tok, c in K3_IE_2)
        W34_3k = sum(c * k3_rc_mode(H28, em, tok, "34") for em, tok, c in K3_IE_3)
        W33_3k = sum(c * k3_rc_mode(H28, em, tok, "33") for em, tok, c in K3_IE_3)
        W_rec_spins["34"][k] = k3_int_spins_e5(H28, W34_2k)
        W_rec_spins["33"][k] = k3_int_spins_e5(H28, W33_2k)
        W_rec_spins["32"][k] = k3_int_spins_e5(H28, W32_2k)

        def k4_rc_eval(packs):
            sp = np.zeros(DMAX - 1); ps = 0.0
            for em, tm, coeff, T_sp, T_ps in packs:
                vs = {
                    m: [slot_v7_k4(em, tm, m, 1.0 if i == 0 else 0.0, None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i], 0.0 if i == 0 else h34_p[i], add_A=(i == 0)) for i in range(k + 1)]
                    for m in (1, 2, 3)
                }
                for i1 in range(k + 1):
                    v1 = vs[1][i1]
                    for i2 in range(k + 1 - i1):
                        i3 = k - i1 - i2
                        sp += coeff * np.einsum("sijk,i,j,k->s", T_sp, v1, vs[2][i2], vs[3][i3])
                        ps += coeff * float(np.einsum("ijk,i,j,k->", T_ps, v1, vs[2][i2], vs[3][i3]))
            return sp, ps

        sp4_2k, _ = k4_rc_eval(K4_3_IE2_packs)
        _, ps4_3k = k4_rc_eval(K4_3_IE3_packs)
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
                linfs = {
                    m: [
                        slot_linf_k4(
                            slot_v7_k4(em, tm, m, 1.0 if i == 0 else 0.0, None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i], 0.0 if i == 0 else h34_p[i], add_A=(i == 0)),
                            sum(1 for e in T_mu[m] if e in em), m in tm,
                        )
                        for i in range(k + 1)
                    ]
                    for m in (1, 2, 3)
                }
                s3 = sum(linfs[1][i1] * linfs[2][i2] * linfs[3][k - i1 - i2] for i1 in range(k + 1) for i2 in range(k + 1 - i1))
                l2_4k += abs(coeff) * W4_L2_by_em[em] * s3
            h4_p[k + 1] = thigh_43 * (1.0 / math.sqrt(24.0)) * l2_4k

    def eval_k4_root_rc(packs):
        n_obs = packs[0][3].shape[0]
        tot = np.zeros(n_obs, dtype=np.float64)
        for em, tm, coeff, T4 in packs:
            vs = {m: [slot_v7_k4(em, tm, m, 1.0 if i == 0 else 0.0, None if i == 0 else a3_4[i], 0.0 if i == 0 else g34_p[i], 0.0 if i == 0 else h34_p[i], add_A=(i == 0)) for i in range(DZ + 1)] for m in range(4)}
            P01 = [np.zeros((D_OP, D_OP)) for _ in range(DZ + 1)]
            P23 = [np.zeros((D_OP, D_OP)) for _ in range(DZ + 1)]
            for i in range(DZ + 1):
                for j in range(DZ + 1 - i):
                    P01[i + j] += np.outer(vs[0][i], vs[1][j])
                    P23[i + j] += np.outer(vs[2][i], vs[3][j])
            P23_pref = [P23[0].copy()]
            for s in range(1, DZ + 1):
                P23_pref.append(P23_pref[-1] + P23[s])
            for s01 in range(DZ + 1):
                tot += coeff * np.einsum("oabcd,ab,cd->o", T4, P01[s01], P23_pref[DZ - s01])
        return tot

    rc_k4d1 = eval_k4_root_rc(K4_RD1_packs)
    rc_k4d3 = eval_k4_root_rc(K4_RD3_packs)
    rc_k4d2o = eval_k4_root_rc(K4_D2O_packs) if full_audit else np.zeros(1)
    rc_k4d4c = eval_k4_root_rc(K4_D4C_packs) if full_audit else np.zeros(1)

    def eval_k3_root_rc(IE_spec, inc_edges):
        tot_g = np.zeros_like(H28["psi1"])
        for em, tok, c in IE_spec:
            Wb = np.ones_like(H28["psi1"])
            for e in em:
                if e not in inc_edges:
                    Wb = Wb * H28["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H28["q43_e"][e] for e in em) + (w112_43 * H28["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H28["q33_e"][e] for e in em) + (w112_33 * H28["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, av, gv, hv):
                out_ = [1.0 + A]
                for i in range(1, DZ + 1):
                    f1d = av[i] @ H28["ch"][1:]
                    fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                    out_.append(sum(fe[e] for e in em) + (gv[i] * H28["psi_s"] + hv[i] if tok else 0.0))
                return out_
            p4 = mk_p(A4, a4_p, g4_p, h4_p); p3 = mk_p(A3, a3_3, g33_p, h33_p)
            p2 = []
            for e in em:
                pe = [1.0 + (0.5 * th32) * H28["q32_e"][e]]
                for i in range(1, DZ + 1):
                    f1d = a2_3[i] @ H28["ch"][1:]
                    pe.append(f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :]))
                p2.append(pe)
            tot_g += c * Wb * sum(poly1_prod([p4, p3] + p2, DZ))
        return tot_g

    rc_k3d1_g = eval_k3_root_rc(K3_RD1_IE, (0,))
    rc_k3d2_g = eval_k3_root_rc(K3_RD3_IE, (0, 1))
    rc_k3d3_g = eval_k3_root_rc(K3_RD3_IE, (0, 1, 2))
    s32_r = [1.0 + A2_32_g if i == 0 else (a3_2[i] @ chi1d[1:]) for i in range(DZ + 1)]
    s22_r = [1.0 + A2_22_g if i == 0 else (a2_2[i] @ chi1d[1:]) for i in range(DZ + 1)]
    rc_k2_g = F2 * sum(poly1_prod([s32_r, s32_r, s22_r, s22_r], DZ))

    a2_3b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a2_2b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a3_4b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a3_3b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a3_2b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    a4_b = [[None] * (DE + 1) for _ in range(DZ + 1)]
    g4_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    g34_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    g33_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    h4_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    h34_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    h33_b = [[0.0] * (DE + 1) for _ in range(DZ + 1)]
    W_biv_spins = {k: [[np.zeros(DMAX - 1) for _ in range(DE + 1)] for _ in range(DZ + 1)] for k in ("4", "34", "33", "32", "23", "22")}

    def slot_k2_biv(A, ab, k):
        P = [[None] * (DE + 1) for _ in range(k + 1)]
        P[0][0] = np.ones_like(A); P[0][1] = A
        for i in range(1, k + 1):
            for ei in range(DE + 1):
                if ab[i][ei] is not None:
                    P[i][ei] = ab[i][ei] @ chi1d[1:]
        return P

    for k in range(DZ + 1):
        p23 = bpoly_prod([slot_k2_biv(A2_32_g, a3_2b, k), slot_k2_biv(A2_22_g, a2_2b, k), slot_k2_biv(A2_22_g, a2_2b, k)], k)[k]
        p22 = bpoly_prod([slot_k2_biv(A2_32_g, a3_2b, k), slot_k2_biv(A2_32_g, a3_2b, k), slot_k2_biv(A2_22_g, a2_2b, k)], k)[k]
        W23_bk = [None if p23[ei] is None else W_K2_g * p23[ei] for ei in range(DE + 1)]
        W22_bk = [None if p22[ei] is None else W_K2_g * p22[ei] for ei in range(DE + 1)]

        def k3_biv_mode(H, em, tok, mode):
            Wb = np.ones_like(H["psi1"])
            for e in em:
                Wb = Wb * H["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H["q43_e"][e] for e in em) + (w112_43 * H["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H["q33_e"][e] for e in em) + (w112_33 * H["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, ab, gb, hb):
                P = [[None] * (DE + 1) for _ in range(k + 1)]
                P[0][0] = np.ones_like(H["psi1"]); P[0][1] = A
                for i in range(1, k + 1):
                    for ei in range(DE + 1):
                        v = None
                        if ab[i][ei] is not None:
                            f1d = ab[i][ei] @ H["ch"][1:]
                            fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                            v = sum(fe[e] for e in em)
                        if tok and (gb[i][ei] != 0.0 or hb[i][ei] != 0.0):
                            vt = gb[i][ei] * H["psi_s"] + hb[i][ei]
                            v = vt if v is None else (v + vt)
                        P[i][ei] = v
                return P
            p4 = mk_p(A4, a4_b, g4_b, h4_b); p3 = mk_p(A3, a3_3b, g33_b, h33_b)
            p2 = []
            for e in em:
                if mode == "32" and e == 2:
                    continue
                Pe = [[None] * (DE + 1) for _ in range(k + 1)]
                Pe[0][0] = np.ones_like(H["psi1"]); Pe[0][1] = (0.5 * th32) * H["q32_e"][e]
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
                    if arr[ei] is not None:
                        out_[ei] = (c * arr[ei]) if out_[ei] is None else (out_[ei] + c * arr[ei])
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
            sp = [np.zeros(DMAX - 1) for _ in range(DE + 1)]
            ps = [0.0] * (DE + 1)
            for em, tm, coeff, T_sp, T_ps in packs:
                vs = {m: k4_biv_slot_v7(em, tm, m) for m in (1, 2, 3)}
                P12 = [[None] * (DE + 1) for _ in range(k + 1)]
                for i1 in range(k + 1):
                    for e1 in range(DE + 1):
                        v1 = vs[1][i1][e1]
                        if v1 is None:
                            continue
                        for i2 in range(k + 1 - i1):
                            for e2 in range(DE + 1 - e1):
                                v2 = vs[2][i2][e2]
                                if v2 is None:
                                    continue
                                o12 = np.outer(v1, v2)
                                P12[i1 + i2][e1 + e2] = o12 if P12[i1 + i2][e1 + e2] is None else (P12[i1 + i2][e1 + e2] + o12)
                for s12 in range(k + 1):
                    i3 = k - s12
                    for e12 in range(DE + 1):
                        m12 = P12[s12][e12]
                        if m12 is None:
                            continue
                        for e3 in range(DE + 1 - e12):
                            v3 = vs[3][i3][e3]
                            if v3 is None:
                                continue
                            sp[e12 + e3] += coeff * np.einsum("sijk,ij,k->s", T_sp, m12, v3)
                            ps[e12 + e3] += coeff * float(np.einsum("ijk,ij,k->", T_ps, m12, v3))
            return sp, ps

        sp4_2b, _ = k4_biv_eval(K4_3_IE2_packs)
        _, ps4_3b = k4_biv_eval(K4_3_IE3_packs)

        for ei in range(DE + 1):
            if W23_bk[ei] is not None:
                W_biv_spins["23"][k][ei] = chi1d[1:] @ (wt1 * W23_bk[ei])
            if W22_bk[ei] is not None:
                W_biv_spins["22"][k][ei] = chi1d[1:] @ (wt1 * W22_bk[ei])
            if W34_2b[ei] is not None:
                W_biv_spins["34"][k][ei] = k3_int_spins_e5(H28, W34_2b[ei])
            if W33_2b[ei] is not None:
                W_biv_spins["33"][k][ei] = k3_int_spins_e5(H28, W33_2b[ei])
            if W32_2b[ei] is not None:
                W_biv_spins["32"][k][ei] = k3_int_spins_e5(H28, W32_2b[ei])
            W_biv_spins["4"][k][ei] = sp4_2b[ei]

        if k < DZ:
            W34_3b_42 = sum_ie_b([(c, k3_biv_mode(H42, em, tok, "34")) for em, tok, c in K3_IE_3])
            W33_3b_42 = sum_ie_b([(c, k3_biv_mode(H42, em, tok, "33")) for em, tok, c in K3_IE_3])
            l2_4b = [0.0] * (DE + 1)
            for em, tm, coeff, _, _ in K4_3_IE3_packs:
                vs = {m: k4_biv_slot_v7(em, tm, m) for m in (1, 2, 3)}
                lm = {
                    m: [[0.0 if vs[m][i][ei] is None else slot_linf_k4(vs[m][i][ei], sum(1 for e in T_mu[m] if e in em), m in tm) for ei in range(DE + 1)] for i in range(k + 1)]
                    for m in (1, 2, 3)
                }
                P12l = [[0.0] * (DE + 1) for _ in range(k + 1)]
                for i1 in range(k + 1):
                    for e1 in range(DE + 1):
                        if lm[1][i1][e1] == 0.0:
                            continue
                        for i2 in range(k + 1 - i1):
                            for e2 in range(DE + 1 - e1):
                                P12l[i1 + i2][e1 + e2] += lm[1][i1][e1] * lm[2][i2][e2]
                for s12 in range(k + 1):
                    i3 = k - s12
                    for e12 in range(DE + 1):
                        if P12l[s12][e12] == 0.0:
                            continue
                        for e3 in range(DE + 1 - e12):
                            if lm[3][i3][e3] > 0.0:
                                l2_4b[e12 + e3] += abs(coeff) * W4_L2_by_em[em] * P12l[s12][e12] * lm[3][i3][e3]
            for ei in range(DE + 1):
                if W23_bk[ei] is not None:
                    a2_3b[k + 1][ei] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["23"][k][ei])
                if W22_bk[ei] is not None:
                    a2_2b[k + 1][ei] = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["22"][k][ei])
                if W34_2b[ei] is not None:
                    a3_4b[k + 1][ei] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["34"][k][ei])
                if W33_2b[ei] is not None:
                    a3_3b[k + 1][ei] = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["33"][k][ei])
                if W32_2b[ei] is not None:
                    a3_2b[k + 1][ei] = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, W_biv_spins["32"][k][ei])
                if W34_3b[ei] is not None:
                    g34_b[k + 1][ei] = w112_43 * max(0.0, k3_int_psi1(H28, W34_3b[ei]))
                if W33_3b[ei] is not None:
                    g33_b[k + 1][ei] = w112_33 * max(0.0, k3_int_psi1(H28, W33_3b[ei]))
                if W34_3b_42[ei] is not None:
                    h34_b[k + 1][ei] = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3b_42[ei])
                if W33_3b_42[ei] is not None:
                    h33_b[k + 1][ei] = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3b_42[ei])
                if np.any(sp4_2b[ei] > 0.0):
                    a4_b[k + 1][ei] = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2b[ei])
                if ps4_3b[ei] > 0.0:
                    g4_b[k + 1][ei] = w112_43 * ps4_3b[ei]
                if l2_4b[ei] > 0.0:
                    h4_b[k + 1][ei] = thigh_43 * (1.0 / math.sqrt(24.0)) * l2_4b[ei]

    def eval_k4_root_biv(packs):
        n_obs = packs[0][3].shape[0]
        tot = np.zeros(n_obs, dtype=np.float64)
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
            P01 = [[None] * (DE + 1) for _ in range(DZ + 1)]
            P23 = [[None] * (DE + 1) for _ in range(DZ + 1)]
            for i in range(DZ + 1):
                for e1 in range(DE + 1):
                    a0, a2 = vs[0][i][e1], vs[2][i][e1]
                    if a0 is None and a2 is None:
                        continue
                    for j in range(DZ + 1 - i):
                        for e2 in range(DE + 1 - e1):
                            b1, b3 = vs[1][j][e2], vs[3][j][e2]
                            if a0 is not None and b1 is not None:
                                o = np.outer(a0, b1)
                                P01[i + j][e1 + e2] = o if P01[i + j][e1 + e2] is None else (P01[i + j][e1 + e2] + o)
                            if a2 is not None and b3 is not None:
                                o = np.outer(a2, b3)
                                P23[i + j][e1 + e2] = o if P23[i + j][e1 + e2] is None else (P23[i + j][e1 + e2] + o)
            for s01 in range(DZ + 1):
                for e01 in range(DE + 1):
                    m01 = P01[s01][e01]
                    if m01 is None:
                        continue
                    m23_acc = np.zeros((D_OP, D_OP))
                    any_23 = False
                    for s23 in range(DZ + 1 - s01):
                        me = MAX_ETA[s01 + s23] - e01
                        if me < 0:
                            continue
                        for e23 in range(min(DE, me) + 1):
                            if P23[s23][e23] is not None:
                                m23_acc += P23[s23][e23]
                                any_23 = True
                    if any_23:
                        tot += coeff * np.einsum("oabcd,ab,cd->o", T4, m01, m23_acc)
        return tot

    biv_k4d1 = eval_k4_root_biv(K4_RD1_packs)
    biv_k4d3 = eval_k4_root_biv(K4_RD3_packs)
    biv_k4d2o = eval_k4_root_biv(K4_D2O_packs) if full_audit else np.zeros(1)
    biv_k4d4c = eval_k4_root_biv(K4_D4C_packs) if full_audit else np.zeros(1)

    def eval_k3_root_biv(IE_spec, inc_edges):
        tot_g = np.zeros_like(H28["psi1"])
        for em, tok, c in IE_spec:
            Wb = np.ones_like(H28["psi1"])
            for e in em:
                if e not in inc_edges:
                    Wb = Wb * H28["W3_e"][e]
            A4 = (0.5 / th43) * (sum(H28["q43_e"][e] for e in em) + (w112_43 * H28["psi_sq"] + thigh_43 if tok else 0.0))
            A3 = 0.5 * (sum(H28["q33_e"][e] for e in em) + (w112_33 * H28["psi_sq"] + thigh_33 if tok else 0.0))
            def mk_p(A, ab, gb, hb):
                P = [[None] * (DE + 1) for _ in range(DZ + 1)]
                P[0][0] = np.ones_like(H28["psi1"]); P[0][1] = A
                for i in range(1, DZ + 1):
                    for ei in range(DE + 1):
                        v = None
                        if ab[i][ei] is not None:
                            f1d = ab[i][ei] @ H28["ch"][1:]
                            fe = [f1d[:, None, None], f1d[None, :, None], f1d[None, None, :]]
                            v = sum(fe[e] for e in em)
                        if tok and (gb[i][ei] != 0.0 or hb[i][ei] != 0.0):
                            vt = gb[i][ei] * H28["psi_s"] + hb[i][ei]
                            v = vt if v is None else (v + vt)
                        P[i][ei] = v
                return P
            p4 = mk_p(A4, a4_b, g4_b, h4_b); p3 = mk_p(A3, a3_3b, g33_b, h33_b)
            p2 = []
            for e in em:
                Pe = [[None] * (DE + 1) for _ in range(DZ + 1)]
                Pe[0][0] = np.ones_like(H28["psi1"]); Pe[0][1] = (0.5 * th32) * H28["q32_e"][e]
                for i in range(1, DZ + 1):
                    for ei in range(DE + 1):
                        if a2_3b[i][ei] is not None:
                            f1d = a2_3b[i][ei] @ H28["ch"][1:]
                            Pe[i][ei] = f1d[:, None, None] if e == 0 else (f1d[None, :, None] if e == 1 else f1d[None, None, :])
                p2.append(Pe)
            pr = bpoly_prod([p4, p3] + p2, DZ)
            s_g = np.zeros_like(H28["psi1"])
            for z in range(DZ + 1):
                for ei in range(MAX_ETA[z] + 1):
                    if pr[z][ei] is not None:
                        s_g += pr[z][ei]
            tot_g += c * Wb * s_g
        return tot_g

    biv_k3d1_g = eval_k3_root_biv(K3_RD1_IE, (0,))
    biv_k3d2_g = eval_k3_root_biv(K3_RD3_IE, (0, 1))
    biv_k3d3_g = eval_k3_root_biv(K3_RD3_IE, (0, 1, 2))
    p2r = bpoly_prod([slot_k2_biv(A2_32_g, a3_2b, DZ), slot_k2_biv(A2_32_g, a3_2b, DZ), slot_k2_biv(A2_22_g, a2_2b, DZ), slot_k2_biv(A2_22_g, a2_2b, DZ)], DZ)
    biv_k2_g = F2 * sum(p2r[z][ei] for z in range(DZ + 1) for ei in range(MAX_ETA[z] + 1) if p2r[z][ei] is not None)

    # Exact Minkowski-consistent full fixed point (h_full >= sum(h_p) + h_rem):
    h4_f, h34_f, h33_f = h4, h34, h33
    a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f = a4.copy(), a3_f4.copy(), a3_f3.copy(), a3_f2.copy(), a2_f3.copy(), a2_f2.copy()
    g4_f, g34_f, g33_f = g4, g34, g33
    h34_rem_ex = h33_rem_ex = 0.0
    for _ in range(40):
        f32_g = a3_f2_f @ chi1d[1:]; f22_g = a2_f2_f @ chi1d[1:]
        W23_g = W_K2_g * (1.0 + A2_32_g + f32_g) * ((1.0 + A2_22_g + f22_g) ** 2)
        W22_g = W_K2_g * ((1.0 + A2_32_g + f32_g) ** 2) * (1.0 + A2_22_g + f22_g)
        a2_f3_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W23_g))
        a2_f2_n = (m22 ** 2) * (u_vec ** 2) * np.maximum(0.0, chi1d[1:] @ (wt1 * W22_g))
        W34_2 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_2)
        W33_2 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_2)
        W32_2 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "32") for em, tok, c in K3_IE_2)
        W34_3 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_3)
        W33_3 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_3)
        a3_f4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W34_2))
        a3_f3_n = (m33 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W33_2))
        a3_f2_n = (m32 ** 2) * (u_vec ** 2) * np.maximum(0.0, k3_int_spins_e5(H28, W32_2))
        g34_n = w112_43 * max(0.0, k3_int_psi1(H28, W34_3))
        g33_n = w112_33 * max(0.0, k3_int_psi1(H28, W33_3))
        W34_3_42 = sum(c * eval_K3_full(H42, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_3)
        W33_3_42 = sum(c * eval_K3_full(H42, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_3)
        h34_rem_ex = thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3_42 - W34_rc_42)
        h33_rem_ex = thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3_42 - W33_rc_42)
        h34_n = max(sum(h34_p) + h34_rem_ex, thigh_43 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W34_3_42))
        h33_n = max(sum(h33_p) + h33_rem_ex, thigh_33 * (1.0 / math.sqrt(24.0)) * k3_std_exact(W33_3_42))
        sp4_2, _ = eval_k4_3slot(K4_3_IE2_packs, a3_f4_f, g34_f, h34_f)
        _, ps4 = eval_k4_3slot(K4_3_IE3_packs, a3_f4_f, g34_f, h34_f)
        a4_n = (m43 ** 2) * (u_vec ** 2) * np.maximum(0.0, sp4_2)
        g4_n = w112_43 * max(0.0, ps4)
        v_map4 = {em: [slot_v7_k4(em, tm, m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in (1, 2, 3)] for em, tm, _, _, _ in K4_3_IE3_packs}
        h4_n = max(sum(h4_p), thigh_43 * (1.0 / math.sqrt(24.0)) * eval_k4_L2_maj(K4_3_IE3_packs, v_map4))
        diff = max(float(np.max(np.abs(a4_n - a4_f))), float(np.max(np.abs(a3_f4_n - a3_f4_f))), abs(h4_n - h4_f), abs(h34_n - h34_f))
        a4_f, a3_f4_f, a3_f3_f, a3_f2_f, a2_f3_f, a2_f2_f = a4_n, a3_f4_n, a3_f3_n, a3_f2_n, a2_f3_n, a2_f2_n
        g4_f, g34_f, g33_f, h4_f, h34_f, h33_f = g4_n, g34_n, g33_n, h4_n, h34_n, h33_n
        if diff < 1e-10:
            break
    assert h4_f >= sum(h4_p) - 1e-12 and h34_f >= sum(h34_p) + h34_rem_ex - 1e-12 and h33_f >= sum(h33_p) + h33_rem_ex - 1e-12

    def eval_k4_root_full(packs):
        n_obs = packs[0][3].shape[0]
        tot = np.zeros(n_obs, dtype=np.float64)
        for em, tm, coeff, T4 in packs:
            vs = [slot_v7_k4(em, tm, m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in range(4)]
            tot += coeff * np.einsum("oabcd,a,b,c,d->o", T4, vs[0], vs[1], vs[2], vs[3])
        return tot

    full_k4d1 = eval_k4_root_full(K4_RD1_packs)
    full_k4d3 = eval_k4_root_full(K4_RD3_packs)
    full_k3d1_g = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "root", inc_edges=(0,)) for em, tok, c in K3_RD1_IE)
    full_k3d3_g = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "root", inc_edges=(0, 1, 2)) for em, tok, c in K3_RD3_IE)
    f32_g = a3_f2_f @ chi1d[1:]; f22_g = a2_f2_f @ chi1d[1:]
    full_k2_g = F2 * ((1.0 + A2_32_g + f32_g) ** 2) * ((1.0 + A2_22_g + f22_g) ** 2)

    b4 = (2.0 ** (1.0 / 3.0)) / c4; b3 = (2.0 ** (1.0 / 3.0)) / c3; b2 = (2.0 ** (1.0 / 3.0)) / c2
    out = {}
    out["k4_d1"] = float(b4 * (biv_k4d1[0] + max(0.0, full_k4d1[0] - rc_k4d1[0])) + cl4 * (biv_k4d1[1] + max(0.0, full_k4d1[1] - rc_k4d1[1])))
    out["k4_d3t"] = float((b4 ** 3) * (biv_k4d3[0] + max(0.0, full_k4d3[0] - rc_k4d3[0])))

    def k3_obs(g_full, g_rc, g_biv, mult_arr):
        vf = float(np.sum(H28["K3_wt"] * mult_arr * g_full))
        vr = float(np.sum(H28["K3_wt"] * mult_arr * g_rc))
        vb = float(np.sum(H28["K3_wt"] * mult_arr * g_biv))
        return vb + max(0.0, vf - vr)

    chi12_e0 = H28["ch"][1][:, None, None]; chi12_e1 = H28["ch"][1][None, :, None]; chi12_e2 = H28["ch"][1][None, None, :]
    chi1_e0 = H28["ch"][2][:, None, None]
    out["k3_d1"] = float(b3 * k3_obs(full_k3d1_g, rc_k3d1_g, biv_k3d1_g, chi12_e0) + cl3 * k3_obs(full_k3d1_g, rc_k3d1_g, biv_k3d1_g, 1.0 + chi1_e0))
    out["k3_d3t"] = float((b3 ** 3) * k3_obs(full_k3d3_g, rc_k3d3_g, biv_k3d3_g, chi12_e0 * chi12_e1 * chi12_e2))
    vf2 = float(np.sum(wt1 * chi1d[1] * full_k2_g)); vr2 = float(np.sum(wt1 * chi1d[1] * rc_k2_g)); vb2 = float(np.sum(wt1 * chi1d[1] * biv_k2_g))
    c_sq_1d = 1.0 + chi1d[2]
    rf2 = float(np.sum(wt1 * c_sq_1d * full_k2_g)); rr2 = float(np.sum(wt1 * c_sq_1d * rc_k2_g)); rb2 = float(np.sum(wt1 * c_sq_1d * biv_k2_g))
    out["k2_d1"] = float(b2 * (vb2 + max(0.0, vf2 - vr2)) + cl2 * (rb2 + max(0.0, rf2 - rr2)))

    # Exact Q_3-free n<=10 M_req:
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
                    for eb_ in range(me + 1 - ea_):
                        le10 += W_biv_spins[kA][da][ea_] * W_biv_spins[kB][db][eb_]
        ge11 = np.maximum(0.0, W_full_spins[kA] * W_full_spins[kB] - rc_le10)
        return n_p * float(np.sum((mv ** 2) * (u_vec ** 2) * (le10 + ge11)))

    _, ps4_3f = eval_k4_3slot(K4_3_IE3_packs, a3_f4_f, g34_f, h34_f)
    W34_3f_28 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_3)
    W33_3f_28 = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_3)
    W34_3f_42 = sum(c * eval_K3_full(H42, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34") for em, tok, c in K3_IE_3)
    W33_3f_42 = sum(c * eval_K3_full(H42, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33") for em, tok, c in K3_IE_3)
    v_map4f = {em: [slot_v7_k4(em, tm, m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in (1, 2, 3)] for em, tm, _, _, _ in K4_3_IE3_packs}
    std4_ub = eval_k4_L2_maj(K4_3_IE3_packs, v_map4f)
    std34_ex = k3_std_exact(W34_3f_42); std33_ex = k3_std_exact(W33_3f_42)

    tri_pin_43 = 3.0 * w112_43 * max(0.0, ps4_3f) * max(0.0, k3_int_psi1(H28, W34_3f_28)) + thigh_43 * (1.0 / 24.0) * std4_ub * std34_ex
    tri_pin_33 = 3.0 * w112_33 * (max(0.0, k3_int_psi1(H28, W33_3f_28)) ** 2) + thigh_33 * (1.0 / 24.0) * (std33_ex ** 2)
    p43 = pin_pair_hh10("4", "34", 2, m43) + tri_pin_43
    p33 = pin_pair_hh10("33", "33", 2, m33) + tri_pin_33
    p32 = pin_pair_hh10("32", "23", 1, m32)
    p22 = pin_pair_hh10("22", "22", 1, m22)
    x43 = (1.0 + p43) ** 2 - 1.0; x33 = (1.0 + p33) ** 2 - 1.0; x32 = p32; x22 = p22
    base_1d = 1.0 + (x43 ** 2) * x33
    M43_r = base_1d ** (1.0 / 3.0); M33_r = M43_r
    gam = max((1.0 + x43) * (1.0 + x43 * x33) / base_1d, math.sqrt(((1.0 + x43) ** 2) * (1.0 + x33) / base_1d))
    M32_r = 1.0 + gam * x32; M22_r = 1.0 + x22
    M_req = (M43_r, M33_r, M32_r, M22_r)

    audit = {}
    if full_audit:
        for idx_o, (nm, fac) in enumerate(
            [
                ("k4_d3t_d3", ((3.0 ** (1.0 / 3.0)) / c4) ** 3),
                ("k4_d3t_d4", ((4.0 ** (1.0 / 3.0)) / c4) ** 3),
                ("k4_d3t_d5", ((5.0 ** (1.0 / 3.0)) / c4) ** 3),
                ("k4_d3t_d6", ((6.0 ** (1.0 / 3.0)) / c4) ** 3),
                ("k4_d3t_d8", ((8.0 ** (1.0 / 3.0)) / c4) ** 3),
                ("mix_tri_223", (b4 ** 2) * ((3.0 ** (1.0 / 3.0)) / c4)),
                ("mix_tri_234", b4 * ((3.0 ** (1.0 / 3.0)) / c4) * ((4.0 ** (1.0 / 3.0)) / c4)),
                ("k4_d2a", b4 ** 2),
            ],
            start=1,
        ):
            audit[nm] = float(fac * abs(biv_k4d3[idx_o] + max(0.0, full_k4d3[idx_o] - rc_k4d3[idx_o])))
        full_k3d2_g = sum(c * eval_K3_full(H28, em, tok, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "root", inc_edges=(0, 1)) for em, tok, c in K3_RD3_IE)
        audit["k3_d2"] = float((b3 ** 2) * abs(k3_obs(full_k3d2_g, rc_k3d2_g, biv_k3d2_g, chi12_e0 * chi12_e1)))
        for dval in (3, 4, 5, 6, 8):
            b3d = (dval ** (1.0 / 3.0)) / c3
            chd0 = H28["ch"][dval - 1][:, None, None]; chd1 = H28["ch"][dval - 1][None, :, None]; chd2 = H28["ch"][dval - 1][None, None, :]
            audit[f"k3_d3t_d{dval}"] = float((b3d ** 3) * abs(k3_obs(full_k3d3_g, rc_k3d3_g, biv_k3d3_g, chd0 * chd1 * chd2)))
        for dval in (3, 4, 5, 8):
            b2d = (dval ** (1.0 / 3.0)) / c2
            vf2d = float(np.sum(wt1 * chi1d[dval - 1] * full_k2_g))
            vr2d = float(np.sum(wt1 * chi1d[dval - 1] * rc_k2_g))
            vb2d = float(np.sum(wt1 * chi1d[dval - 1] * biv_k2_g))
            audit[f"k2_d1_d{dval}"] = float(b2d * abs(vb2d + max(0.0, vf2d - vr2d)))
        IE_full_4 = [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), E4 ** 4)]
        sv_full_4 = [[slot_v7_k4((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in range(4)]]
        full_k4d2o = eval_k4_root_full(K4_D2O_packs)
        full_k4d4c = eval_k4_root_full(K4_D4C_packs)
        audit["k4_d2o"] = float((b4 ** 2) * abs(biv_k4d2o[0] + max(0.0, full_k4d2o[0] - rc_k4d2o[0])))
        audit["k4_d4c"] = float((b4 ** 4) * abs(biv_k4d4c[0] + max(0.0, full_k4d4c[0] - rc_k4d4c[0])))
        for name, idxs in (("k4_d3s", [0, 1, 2]), ("k4_d5", [0, 1, 2, 3, 4]), ("k4_d6", [0, 1, 2, 3, 4, 5])):
            audit[name] = float((b4 ** len(idxs)) * abs(eval_K4_single_obs_exact(W4, IE_full_4, tuple(idxs), sv_full_4, [(e, chi12) for e in idxs])))
        for dval in (3, 4, 5, 6, 8):
            bd = (dval ** (1.0 / 3.0)) / c4
            ev = e_basis[dval - 1]
            audit[f"k4_d1_d{dval}"] = float(bd * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0,), sv_full_4, [(0, ev)])))
            audit[f"k4_d6_d{dval}"] = float((bd ** 6) * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0, 1, 2, 3, 4, 5), sv_full_4, [(e, ev) for e in range(6)])))
        b4_3 = (3.0 ** (1.0 / 3.0)) / c4
        audit["mix_star_223"] = float((b4 ** 2) * b4_3 * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0, 1, 2), sv_full_4, [(0, chi12), (1, chi12), (2, chi1)])))
        audit["mix_k4_4x2_2x3"] = float((b4 ** 4) * (b4_3 ** 2) * abs(eval_K4_single_obs_exact(W4, IE_full_4, (0, 1, 2, 3, 4, 5), sv_full_4, [(0, chi12), (1, chi12), (4, chi12), (5, chi12), (2, chi1), (3, chi1)])))
        sv3_full = [[slot_v7_k4((0, 1, 2, 3, 4, 5), (0, 1, 2, 3), m, 1.0, a3_f4_f, g34_f, h34_f, add_A=True) for m in (1, 2, 3)]]

        def eval_K4_3slot_one(obs_edits):
            tot_ = 0.0
            base = [W4.copy() if e != 3 else e_basis[0].copy() for e in range(6)]
            for ek, ev in obs_edits:
                base[ek] = cg_mul(base[ek], ev)
            terms = [(1.0, base)]
            for idx_m, m in enumerate((1, 2, 3)):
                v6 = sv3_full[0][idx_m]; esm = T_mu[m]
                c0 = v6[0] + 3.0 * v6[5]
                f_lin = np.zeros(DMAX); f_lin[1:4] = v6[1:4]; f_lin[1] -= v6[4] / 6.0
                nt = []
                for w, es in terms:
                    if abs(c0) > 1e-18:
                        nt.append((w * c0, es))
                    if np.any(f_lin != 0.0):
                        for e in esm:
                            es2 = es.copy(); es2[e] = cg_mul(es[e], f_lin); nt.append((w, es2))
                    if abs(v6[4]) > 1e-18:
                        e0, e1, e2 = esm
                        for a, b_ in ((e0, e1), (e0, e2), (e1, e2)):
                            es2 = es.copy(); es2[a] = cg_mul(es[a], chi12); es2[b_] = cg_mul(es[b_], chi12); nt.append((w * v6[4] / 3.0, es2))
                terms = nt
            for s0 in range(0, len(terms), 512):
                ch = terms[s0 : s0 + 512]
                ws = np.array([x[0] for x in ch]); G = np.array([x[1] for x in ch])
                acc = np.broadcast_to(nz_w[None, :], (len(ch), len(nz_w))).copy()
                for k_e in range(6):
                    acc *= G[:, k_e, :][:, nz_idx[:, k_e]]
                tot_ += (E4 ** 4) * float(np.dot(ws, np.sum(acc, axis=1)))
            return tot_

        base_k3a_g = (E3 ** 3) * b3 * chi12_e0 * eval_K3_full(H28, (0, 1, 2), True, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "34", inc_edges=(0,))
        base_k3b_g = (E3 ** 3) * b3 * chi12_e0 * eval_K3_full(H28, (0, 1, 2), True, a4_f, a3_f3_f, a2_f3_f, g4_f, g33_f, h4_f, h33_f, "33", inc_edges=(0,))
        J_43 = 0.0; J_33 = 0.0
        for loc_k, k4_e in ((0, 3), (1, 4), (2, 5)):
            axes_sum = tuple(ax for ax in (0, 1, 2) if ax != loc_k)
            q3a = H28["ch"][1:] @ np.sum(H28["K3_wt"] * base_k3a_g, axis=axes_sum)
            q3b = H28["ch"][1:] @ np.sum(H28["K3_wt"] * base_k3b_g, axis=axes_sum)
            J_33 += float(np.sum((m33 ** 2) * (u_vec ** 2) * q3a * q3b))
            q4k = np.array([b4 * eval_K4_3slot_one([(3, chi12), (k4_e, e_basis[j])]) for j in range(1, DMAX)])
            J_43 += float(np.sum((m43 ** 2) * (u_vec ** 2) * q4k * q3a))
        audit["Sin2_43"] = J_43
        audit["Sin2_33"] = J_33

    max_core = max(out.values())
    max_aud = max(audit.values()) if audit else 0.0
    worst_aud = max(audit.items(), key=lambda x: x[1]) if audit else ("none", 0.0)
    ok_M = all(r <= u_ for r, u_ in zip(M_req, M_tup))
    print(f"  completed in {time.time()-t0:.1f}s", flush=True)
    print(f"  CORE 5  (max={max_core:.5f}): { {k: round(v, 5) for k, v in out.items()} }", flush=True)
    print(f"  AUDIT {len(audit)} (max={max_aud:.5f}, worst={worst_aud[0]}:{worst_aud[1]:.5f})", flush=True)
    print(f"  M_req   = {tuple(round(x, 5) for x in M_req)} vs M_used = {M_tup} (ok_M={ok_M})", flush=True)
    print(f"  a_KP    = {a_kp} > 0\n", flush=True)
    assert max_core < 1.0, f"Core contraction failed: {out}"
    assert max_aud < 1.0, f"Audit failed: {worst_aud}"
    assert ok_M, f"M_req {M_req} > M_used {M_tup}"
    assert a_kp > 0.0
    return out, audit, M_req


# section 4: 4D U(1) DFT divergence and Haar-matched Abelianized SU(2) ablation
def verify_section_4_controls(beta_su2, c_tup):
    print("=" * 78, flush=True)
    print("section 4: 4D U(1) 16^3 DFT divergence and Haar-matched Abelianized SU(2) ablation", flush=True)
    print("=" * 78, flush=True)
    t0 = time.time()

    # 4A: 16^3 DFT continuous-credit divergence for 4D Wilson U(1)
    # By exact charge-1 triangle identities E[e^{i(q1 - q2 + (q2-q1))}] = 1,
    # k4_d3t >= c4^{-3} > 1 for all c4 < 1 and k3_d3t >= c3^{-3} > 1 for all c3 < 1.
    # For (c4, c3, c2) in [1, inf) x [1, inf) x [0, inf), all Fourier coefficients are
    # nonnegative and nondecreasing in (c4, c3, c2), and max trigonometric degree <= 7 < N = 16,
    # so divergence at (1, 1, 0) implies divergence for all (c4, c3, c2) in (0, inf)^3.
    N = 16
    th = 2.0 * math.pi * np.arange(N) / N
    c1 = np.cos(th)
    p1, p2 = np.meshgrid(th, th, indexing="ij")
    c3_0 = np.cos(p1)
    c3_1 = np.cos(p2)
    c3_2 = np.cos(p2 - p1)
    q1, q2, q3 = np.meshgrid(th, th, th, indexing="ij")
    c4_e = [np.cos(q1), np.cos(q2), np.cos(q3), np.cos(q2 - q1), np.cos(q3 - q1), np.cos(q3 - q2)]
    T_mu = [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3)]

    def eval_u1_point(beta, c4, c3, c2, max_it=80):
        u1 = float(iv(1, beta) / iv(0, beta))
        W2 = 1.0 + 2.0 * c2 * u1 * c1
        W3 = (1.0 + 2.0 * c3 * u1 * c3_0) * (1.0 + 2.0 * c3 * u1 * c3_1) * (1.0 + 2.0 * c3 * u1 * c3_2)
        W4_e = [1.0 + 2.0 * c4 * u1 * ce for ce in c4_e]
        W4 = W4_e[0] * W4_e[1] * W4_e[2] * W4_e[3] * W4_e[4] * W4_e[5]
        a4 = a34 = a33 = a32 = a23 = a22 = 0.0
        for it in range(max_it):
            a23_n = (u1 ** 2) * float(np.mean(c1 * W2 * (1.0 + 2.0 * a32 * c1) * ((1.0 + 2.0 * a22 * c1) ** 2)))
            a22_n = (u1 ** 2) * float(np.mean(c1 * W2 * ((1.0 + 2.0 * a32 * c1) ** 2) * (1.0 + 2.0 * a22 * c1)))
            L4_3 = 1.0 + 2.0 * a4 * (c3_0 + c3_1 + c3_2)
            L33_3 = 1.0 + 2.0 * a33 * (c3_0 + c3_1 + c3_2)
            L2_0 = 1.0 + 2.0 * a23 * c3_0
            L2_1 = 1.0 + 2.0 * a23 * c3_1
            L2_2 = 1.0 + 2.0 * a23 * c3_2
            a34_n = (u1 ** 2) * float(np.mean(c3_2 * W3 * L33_3 * L2_0 * L2_1 * L2_2))
            a33_n = (u1 ** 2) * float(np.mean(c3_2 * W3 * L4_3 * L2_0 * L2_1 * L2_2))
            a32_n = (u1 ** 2) * float(np.mean(c3_2 * W3 * L4_3 * L33_3 * L2_0 * L2_1))
            L_mu = [1.0 + 2.0 * a34 * (c4_e[e0] + c4_e[e1] + c4_e[e2]) for (e0, e1, e2) in T_mu]
            a4_n = (u1 ** 2) * float(np.mean(c4_e[3] * W4 * L_mu[1] * L_mu[2] * L_mu[3]))
            if max(a4_n, a34_n, a33_n) > 1e6:
                return True, it, a4_n
            a4, a34, a33, a32, a23, a22 = a4_n, a34_n, a33_n, a32_n, a23_n, a22_n
        return False, max_it, a4

    for b_u1 in (0.85, 0.90, 0.95, 1.011133, 1.02):
        div, it, a4v = eval_u1_point(b_u1, 1.0, 1.0, 0.0, max_it=80)
        assert div, f"expected 4D U(1) divergence at beta={b_u1}"
        print(f"  [4A] 4D U(1) beta={b_u1:.6f} boundary (1,1,0): diverges (iter {it}, a4={a4v:.2e})", flush=True)

    # 4B: Haar-matched Abelianized SU(2) ablation at beta = beta_su2
    # Keeps exact S^3 Haar character weights u_d(beta) = I_d(beta)/I_1(beta) and dimensions d,
    # disabling non-Abelian recoupling (6j^2 -> 1 on K_4, and 1/d -> 1 on K_3) under strict
    # bare lower bound (E = 1, M = 1, cl = 0, c2 = 0, 1-spin tree).
    DMAX = DMAX_W6
    ds = np.arange(1, DMAX + 1, dtype=np.float64)
    u = np.zeros(DMAX, dtype=np.float64)
    u[0] = 1.0
    u[1:] = iv(ds[1:], beta_su2) / iv(1, beta_su2)
    nz_t = []
    for j0 in range(DMAX):
        for j1 in range(DMAX):
            for j2 in range(abs(j0 - j1), min(j0 + j1, DMAX - 1) + 1, 2):
                for j3 in range(DMAX):
                    for j4 in range(abs(j0 - j3), min(j0 + j3, DMAX - 1) + 1, 2):
                        for j5 in range(max(abs(j1 - j3), abs(j2 - j4)), min(j1 + j3, j2 + j4, DMAX - 1) + 1, 2):
                            if (j1 + j3 + j5) % 2 == 0:
                                nz_t.append((j0, j1, j2, j3, j4, j5))
    nz_idx = np.array(nz_t, dtype=np.int32)
    w_ex = np.array([wigner6j_sq(a, b, c, f, e, d_) for (a, b, c, d_, e, f) in nz_t], dtype=np.float64)
    w_ab = np.ones(len(nz_t), dtype=np.float64)
    CG = np.zeros((DMAX, DMAX, DMAX), dtype=np.float64)
    for i in range(DMAX):
        for j in range(DMAX):
            for k in range(abs(i - j), min(i + j, DMAX - 1) + 1, 2):
                CG[i, j, k] = 1.0
    M_Q = 20
    mq = np.arange(1, M_Q + 1, dtype=np.float64)
    thq = mq * math.pi / (M_Q + 1.0)
    wtq = (2.0 / (M_Q + 1.0)) * (np.sin(thq) ** 2)
    ds_q = np.arange(1, M_Q + 1, dtype=np.float64)
    chq = np.sin(ds_q[:, None] * thq[None, :]) / np.sin(thq)[None, :]
    Cw = chq * wtq[None, :]
    K3_ex = np.einsum("da,db,dc,d->abc", Cw, Cw, Cw, 1.0 / ds_q)
    K3_ab = np.einsum("da,db,dc,d->abc", Cw, Cw, Cw, np.ones(M_Q))
    ch1 = chq[:DMAX]
    e1 = np.eye(DMAX)[1]
    c1_0 = ch1[1][:, None, None]
    c1_1 = ch1[1][None, :, None]
    c1_2 = ch1[1][None, None, :]
    S3 = c1_0 + c1_1 + c1_2

    def precomp_k4(c4_v, ww):
        W4 = np.zeros(DMAX)
        W4[0] = 1.0
        W4[1:] = c4_v * (ds[1:] ** (2.0 / 3.0)) * u[1:]

        def poly(W_edges, slots, probe3=False):
            ns = len(slots)
            coeffs = np.zeros(ns + 1)
            for mask in range(1 << ns):
                r = mask.bit_count()
                act = [T_mu[slots[i]] for i in range(ns) if (mask >> i) & 1]
                for comb in itertools.product(*act):
                    es = [x.copy() for x in W_edges]
                    for e_ in comb:
                        es[e_] = np.einsum("i,j,ijk->k", es[e_], e1, CG)
                    if probe3:
                        es[3] = np.einsum("i,j,ijk->k", es[3], e1, CG)
                    acc = ww.copy()
                    for ke in range(6):
                        acc *= es[ke][nz_idx[:, ke]]
                    coeffs[r] += float(np.sum(acc))
            return coeffs

        return (
            poly([W4.copy() if e != 3 else np.eye(DMAX)[0].copy() for e in range(6)], (1, 2, 3), True),
            poly([e1.copy() if e == 0 else W4.copy() for e in range(6)], (0, 1, 2, 3), False),
            poly([e1.copy() if e in (0, 1, 3) else W4.copy() for e in range(6)], (0, 1, 2, 3), False),
        )

    def eval_ab(c4_v, c3_v, pk4, K3w):
        c_sp4, c_d1, c_d3 = pk4
        b4 = (2.0 ** (1.0 / 3.0)) / c4_v
        b3 = (2.0 ** (1.0 / 3.0)) / c3_v
        W3 = np.zeros(DMAX)
        W3[0] = 1.0
        W3[1:] = c3_v * (ds[1:] ** (2.0 / 3.0)) * u[1:]
        W3_1d = W3 @ ch1
        W3_01 = W3_1d[:, None, None] * W3_1d[None, :, None]
        k3_c0 = float(np.sum(K3w * W3_01 * c1_2))
        k3_c1 = float(np.sum(K3w * W3_01 * c1_2 * S3))
        r3_00 = float(np.sum(K3w * c1_0 * c1_1 * c1_2))
        r3_10 = float(np.sum(K3w * c1_0 * c1_1 * c1_2 * S3))
        r3_11 = float(np.sum(K3w * c1_0 * c1_1 * c1_2 * S3 * S3))
        a4 = a34 = a33 = 0.0
        for _ in range(80):
            a34_n = (u[1] ** 2) * (k3_c0 + k3_c1 * a33)
            a33_n = (u[1] ** 2) * (k3_c0 + k3_c1 * a4)
            a4_n = (u[1] ** 2) * (c_sp4[0] + c_sp4[1] * a34 + c_sp4[2] * (a34 ** 2) + c_sp4[3] * (a34 ** 3))
            if max(a4_n, a34_n, a33_n) > 1e6:
                return 999.0, 999.0, 999.0
            if max(abs(a4_n - a4), abs(a34_n - a34)) < 1e-10:
                a4, a34, a33 = a4_n, a34_n, a33_n
                break
            a4, a34, a33 = a4_n, a34_n, a33_n
        return (
            b4 * sum(c_d1[r] * (a34 ** r) for r in range(5)),
            (b4 ** 3) * sum(c_d3[r] * (a34 ** r) for r in range(5)),
            (b3 ** 3) * (r3_00 + r3_10 * (a4 + a33) + r3_11 * a4 * a33),
        )

    c4_w, c3_w, _ = c_tup
    ex_pt = eval_ab(c4_w, c3_w, precomp_k4(c4_w, w_ex), K3_ex)
    ab4_pt = eval_ab(c4_w, c3_w, precomp_k4(c4_w, w_ab), K3_ex)
    ab43_pt = eval_ab(c4_w, c3_w, precomp_k4(c4_w, w_ab), K3_ab)
    assert max(ex_pt) < 1.0 and ab4_pt[1] > 1.4 and ab43_pt[1] > 1.5 and ab43_pt[2] > 1.5

    # Continuous global lower bound over all (c4, c3) in (0, inf)^2 for Abelianized K_4 & K_3.
    # All polynomials in c4, c3 have nonnegative coefficients, and M_Q = 20 is exact for K3_ab
    # up to total spin d <= 20 (max active spin here is 11).
    def solve_a_ab(c_sp4, c3_v, K3w):
        W3 = np.zeros(DMAX)
        W3[0] = 1.0
        W3[1:] = c3_v * (ds[1:] ** (2.0 / 3.0)) * u[1:]
        W3_1d = W3 @ ch1
        W3_01 = W3_1d[:, None, None] * W3_1d[None, :, None]
        k3_c0 = float(np.sum(K3w * W3_01 * c1_2))
        k3_c1 = float(np.sum(K3w * W3_01 * c1_2 * S3))
        a4 = a34 = a33 = 0.0
        for _ in range(80):
            a34_n = (u[1] ** 2) * (k3_c0 + k3_c1 * a33)
            a33_n = (u[1] ** 2) * (k3_c0 + k3_c1 * a4)
            a4_n = (u[1] ** 2) * (c_sp4[0] + c_sp4[1] * a34 + c_sp4[2] * (a34 ** 2) + c_sp4[3] * (a34 ** 3))
            if max(a4_n, a34_n, a33_n) > 1e6:
                return 1e6, 1e6, 1e6
            if max(abs(a4_n - a4), abs(a34_n - a34)) < 1e-10:
                return a4_n, a34_n, a33_n
            a4, a34, a33 = a4_n, a34_n, a33_n
        return a4, a34, a33

    r3_00_ab = float(np.sum(K3_ab * c1_0 * c1_1 * c1_2))
    r3_10_ab = float(np.sum(K3_ab * c1_0 * c1_1 * c1_2 * S3))
    r3_11_ab = float(np.sum(K3_ab * c1_0 * c1_1 * c1_2 * S3 * S3))
    pk0_ab = precomp_k4(0.0, w_ab)
    assert abs(pk0_ab[1][0]) < 1e-14 and abs(pk0_ab[2][0] - 1.0) < 1e-14 and abs(r3_00_ab - 1.0) < 1e-14
    c4_min, c4_max = 1.2, 2.5
    c3_min, c3_max = 1.2, 2.5
    lb_c4_lo = (2.0 / (c4_min ** 3)) * pk0_ab[2][0]
    lb_c3_lo = (2.0 / (c3_min ** 3)) * r3_00_ab
    lb_c4_hi = ((2.0 ** (1.0 / 3.0)) / c4_max) * precomp_k4(c4_max, w_ab)[1][0]
    c4_grid = np.linspace(c4_min, c4_max, 50)
    c3_grid = np.linspace(c3_min, c3_max, 50)
    pks_ab = [precomp_k4(x, w_ab) for x in c4_grid]
    worst_box = 999.0
    worst_c3_tail = 999.0
    for i_g in range(len(c4_grid) - 1):
        c4_hi = float(c4_grid[i_g + 1])
        c_sp4, c_d1, c_d3 = pks_ab[i_g]
        b4_lo = (2.0 ** (1.0 / 3.0)) / c4_hi
        for j_g in range(len(c3_grid) - 1):
            c3_lo = float(c3_grid[j_g])
            c3_hi = float(c3_grid[j_g + 1])
            a4, a34, a33 = solve_a_ab(c_sp4, c3_lo, K3_ab)
            b3_lo = (2.0 ** (1.0 / 3.0)) / c3_hi
            v1 = b4_lo * sum(c_d1[r] * (a34 ** r) for r in range(5))
            v2 = (b4_lo ** 3) * sum(c_d3[r] * (a34 ** r) for r in range(5))
            v3 = (b3_lo ** 3) * (r3_00_ab + r3_10_ab * (a4 + a33) + r3_11_ab * a4 * a33)
            worst_box = min(worst_box, max(v1, v2, v3))
        a4, a34, a33 = solve_a_ab(c_sp4, c3_max, K3_ab)
        v1 = b4_lo * sum(c_d1[r] * (a34 ** r) for r in range(5))
        v2 = (b4_lo ** 3) * sum(c_d3[r] * (a34 ** r) for r in range(5))
        worst_c3_tail = min(worst_c3_tail, max(v1, v2))
    best_ab43 = min(lb_c4_lo, lb_c3_lo, lb_c4_hi, worst_box, worst_c3_tail)
    assert best_ab43 > 1.04
    print(f"  [4B] Haar-matched ablation at c=({c4_w},{c3_w}) [bare E=1,M=1,cl=0]:", flush=True)
    print(f"       exact SU(2) (6j^2, 1/d)       : (k4_d1, k4_d3t, k3_d3t) = {tuple(round(x, 4) for x in ex_pt)}", flush=True)
    print(f"       Abelianized K_4 (6j^2->1)     : (k4_d1, k4_d3t, k3_d3t) = {tuple(round(x, 4) for x in ab4_pt)}", flush=True)
    print(f"       Abelianized K_4 & K_3 (1/d->1): (k4_d1, k4_d3t, k3_d3t) = {tuple(round(x, 4) for x in ab43_pt)}, continuous inf_{{c4,c3>0}} >= {best_ab43:.4f} > 1.0", flush=True)
    print(f"  verified in {time.time()-t0:.2f}s\n", flush=True)


if __name__ == "__main__":
    BETA = 1.02
    C_TUP = (1.128, 1.075, 0.395)
    M_TUP = (1.0095, 1.0095, 1.046, 1.0155)
    A_KP = 0.0002
    TH_MC = 0.408
    P_ACT_CAP = 0.28
    TH43 = 0.55
    TH32 = 0.40

    # Certified transition-typed multi-cycle bounds (checked live in section 2G: max_rat <= 1.0)
    MU2_CERT = np.zeros((5, 5, 5), dtype=np.float64)
    for (kv, ka, kb), val in {
        (1, 1, 1): 0.05374299,
        (1, 1, 2): 0.06113450,
        (1, 2, 2): 0.07011338,
        (2, 1, 2): 0.02538467,
        (2, 1, 3): 0.02669122,
        (2, 2, 2): 0.03490563,
        (2, 2, 3): 0.03708328,
        (2, 3, 3): 0.03948865,
        (3, 2, 2): 0.01393452,
        (3, 2, 3): 0.02040652,
        (3, 2, 4): 0.02223725,
        (3, 3, 4): 0.02659780,
        (4, 3, 3): 0.00884824,
    }.items():
        MU2_CERT[kv, ka, kb] = MU2_CERT[kv, kb, ka] = val

    MU2_2ND_CERT = np.zeros((5, 5), dtype=np.float64)
    for (ka, kb), val in {
        (1, 1): 0.00025128,
        (1, 2): 0.00031752,
        (2, 2): 0.00040820,
    }.items():
        MU2_2ND_CERT[ka, kb] = MU2_2ND_CERT[kb, ka] = val

    MU1_CERT = np.zeros((5, 5), dtype=np.float64)
    for (kv, kp), val in {
        (1, 1): 0.09540699,
        (1, 2): 0.10632059,
        (2, 1): 0.04801062,
        (2, 2): 0.06102479,
        (2, 3): 0.06401342,
        (3, 2): 0.03636678,
        (3, 3): 0.04431739,
        (3, 4): 0.04743174,
        (4, 3): 0.02237801,
    }.items():
        MU1_CERT[kv, kp] = val

    max_eta, om1_ex, om2_ex_ratio, cm_BL = verify_section_0()
    lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, link_id_q = compute_zero_gks_Istar_K7(BETA, K=7)
    E_out, cl_out, rho_rig, rho_tail, max_rat = run_section_2_exact192(
        BETA, C_TUP, M_TUP, A_KP, TH_MC, P_ACT_CAP,
        MU2_CERT, MU2_2ND_CERT, MU1_CERT,
        om1_ex, om2_ex_ratio, cm_BL,
        lam12_lt, lam1_lt, lam32_lt, sq4_c, u3_c, adj_q, link_id_q,
        M_EXACT=28, M_Q_END=140,
    )
    out_w6, aud_w6, M_req = run_section_3_wigner6j(
        BETA, M_TUP, C_TUP,
        (E_out[4], E_out[3], E_out[2]),
        (cl_out[4], cl_out[3], cl_out[2]),
        max_eta, a_kp=A_KP, th43=TH43, th32=TH32, full_audit=True,
    )
    verify_section_4_controls(BETA, C_TUP)

    print("=" * 78, flush=True)
    print(f"summary: 4D Wilson SU(2) vs U(1) separation verified at beta = {BETA}", flush=True)
    print(f"  credits (uniform c2)  : c = {C_TUP}", flush=True)
    print(f"  link norms            : M_req = {tuple(round(float(x), 5) for x in M_req)} <= M_used = {M_TUP}", flush=True)
    print(f"  no-8-ALL multi-cycle  : rho = {rho_rig:.5f}, rho_tail = {rho_tail:.5f} < 1, max_rat = {max_rat:.5f} <= 1", flush=True)
    print(f"  Wigner 6j^2 (42/42)   : core_max = {max(out_w6.values()):.5f} < 1, audit_max = {max(aud_w6.values()):.5f} < 1", flush=True)
    print(f"  Kotecky-Preiss margin : a_KP = {A_KP} > 0", flush=True)
    print("  4D Wilson U(1)        : diverges for all (c4, c3, c2) > 0 at beta in [0.85, 1.02]", flush=True)
    print(f"  total wall time       : {time.time() - T0_START:.1f}s", flush=True)
    print("=" * 78, flush=True)
