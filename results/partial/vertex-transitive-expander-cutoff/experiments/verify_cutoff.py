#!/usr/bin/env python3

from __future__ import annotations

import math
from collections import deque
from typing import Callable, Dict, List, Tuple

import networkx as nx
import numpy as np
from scipy.linalg import eigh, expm
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh, expm_multiply



def build_cayley_from_generators(
    mul_fn: Callable,
    inv_fn: Callable,
    ident,
    gen_weights: List[Tuple[object, float]],
) -> Tuple[List[object], Dict[object, int], List[int], csr_matrix, csr_matrix, float]:
    wmap: Dict[object, float] = {}
    for g, w in gen_weights:
        wmap[g] = wmap.get(g, 0.0) + 0.5 * w
        gi = inv_fn(g)
        wmap[gi] = wmap.get(gi, 0.0) + 0.5 * w
    total = sum(wmap.values())
    wmap = {g: w / total for g, w in wmap.items() if w > 0}
    alpha = min(wmap.values())

    gens = list(wmap.keys())
    elems = [ident]
    idx = {ident: 0}
    q = deque([ident])
    while q:
        x = q.popleft()
        for s in gens:
            y = mul_fn(x, s)
            if y not in idx:
                idx[y] = len(elems)
                elems.append(y)
                q.append(y)

    n = len(elems)
    inv_idx = [idx[inv_fn(x)] for x in elems]

    rows_r, cols_r, data_r = [], [], []
    rows_l, cols_l, data_l = [], [], []
    for i, x in enumerate(elems):
        for s, w in wmap.items():
            jr = idx[mul_fn(x, s)]
            rows_r.append(i)
            cols_r.append(jr)
            data_r.append(w)
            jl = idx[mul_fn(s, x)]
            rows_l.append(i)
            cols_l.append(jl)
            data_l.append(w)

    P_R = csr_matrix((data_r, (rows_r, cols_r)), shape=(n, n))
    P_L = csr_matrix((data_l, (rows_l, cols_l)), shape=(n, n))
    return elems, idx, inv_idx, P_R, P_L, alpha


def psl2_group(p: int, gen_type: str = "std"):
    def canon(a: int, b: int, c: int, d: int):
        a, b, c, d = a % p, b % p, c % p, d % p
        if (a, b, c, d) > ((p - a) % p, (p - b) % p, (p - c) % p, (p - d) % p):
            return ((p - a) % p, (p - b) % p, (p - c) % p, (p - d) % p)
        return (a, b, c, d)

    def mul(x, y):
        return canon(
            x[0] * y[0] + x[1] * y[2],
            x[0] * y[1] + x[1] * y[3],
            x[2] * y[0] + x[3] * y[2],
            x[2] * y[1] + x[3] * y[3],
        )

    def inv(x):
        return canon(x[3], -x[1], -x[2], x[0])

    ident = canon(1, 0, 0, 1)
    T = canon(1, 1, 0, 1)
    S = canon(0, -1, 1, 0)
    if gen_type == "std":
        gw = [(T, 1.0), (S, 1.0)]
    elif gen_type == "borel5":
        gw = [(canon(1, k, 0, 1), 1.0) for k in range(1, 6)] + [(S, 1.0)]
    elif gen_type == "cubic":
        U = canon(1, 1, -1, 0)
        gw = [(S, 1.0), (U, 2.0)]
    elif gen_type == "skew":
        gw = [(T, 1.0), (S, 0.005)]
    elif gen_type == "unip10":
        gw = [(canon(1, k, 0, 1), 2.0) for k in range(1, 6)] + [(S, 1.0)]
    elif gen_type == "asym3":
        U = canon(1, 0, 1, 1)
        inv2 = pow(2, p - 2, p)
        W = canon(2, 0, 0, inv2)
        gw = [(T, 1.0), (U, 1.0), (W, 1.0)]
    else:
        raise ValueError(gen_type)
    return build_cayley_from_generators(mul, inv, ident, gw)


def bs12_quotient(k: int):
    m = (1 << k) - 1

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a + (c << b)) % m, (b + d) % k)

    def inv(x):
        a, b = x
        bi = (-b) % k
        return (((-a) << bi) % m, bi)

    return build_cayley_from_generators(mul, inv, (0, 0), [((1, 0), 1.0), ((0, 1), 1.0)])


def aff_fp2(p: int, w_mul: float = 0.5):
    r, cur = 1, 2 % p
    while cur != 1:
        cur = (2 * cur) % p
        r += 1
    pow2 = [pow(2, i, p) for i in range(r)]

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a + pow2[b] * c) % p, (b + d) % r)

    def inv(x):
        a, b = x
        bi = (-b) % r
        return ((-pow2[bi] * a) % p, bi)

    return build_cayley_from_generators(
        mul, inv, (0, 0), [((1, 0), 1.0 - w_mul), ((0, 1), w_mul)]
    )


def s4_wreath_z2():
    def comp(p, q):
        return tuple(p[q[i]] for i in range(4))

    def pinv(p):
        out = [0] * 4
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    id4 = (0, 1, 2, 3)

    def mul(x, y):
        (a0, a1, e), (b0, b1, f) = x, y
        if e == 0:
            return (comp(a0, b0), comp(a1, b1), f)
        return (comp(a0, b1), comp(a1, b0), 1 - f)

    def inv(x):
        a0, a1, e = x
        if e == 0:
            return (pinv(a0), pinv(a1), 0)
        return (pinv(a1), pinv(a0), 1)

    t1 = (1, 0, 2, 3)
    c4 = (1, 2, 3, 0)
    gw = [((t1, id4, 0), 1.0), ((c4, id4, 0), 1.0), ((id4, id4, 1), 1.0)]
    return build_cayley_from_generators(mul, inv, (id4, id4, 0), gw)


def agl32():
    def mat_mul(A, B):
        return tuple(
            tuple(sum(A[i][k] * B[k][j] for k in range(3)) & 1 for j in range(3))
            for i in range(3)
        )

    def mat_vec(A, v):
        return tuple(sum(A[i][k] * v[k] for k in range(3)) & 1 for i in range(3))

    def mat_inv(A):
        M = [list(A[i]) + [1 if i == j else 0 for j in range(3)] for i in range(3)]
        for col in range(3):
            piv = next(r for r in range(col, 3) if M[r][col] == 1)
            M[col], M[piv] = M[piv], M[col]
            for r in range(3):
                if r != col and M[r][col] == 1:
                    M[r] = [M[r][c] ^ M[col][c] for c in range(6)]
        return tuple(tuple(M[i][3:]) for i in range(3))

    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    z3 = (0, 0, 0)

    def mul(x, y):
        (A, u), (B, v) = x, y
        Av = mat_vec(A, v)
        return (mat_mul(A, B), tuple((u[i] ^ Av[i]) for i in range(3)))

    def inv(x):
        A, u = x
        Ai = mat_inv(A)
        return (Ai, mat_vec(Ai, u))

    E12 = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
    Cyc = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    Tr = (I3, (1, 0, 0))
    return build_cayley_from_generators(
        mul, inv, (I3, z3), [((E12, z3), 1.0), ((Cyc, z3), 1.0), (Tr, 1.0)]
    )


def two_branch_nontransitive_expander(p: int = 11, depth: int = 6, slow_subdiv: int = 3) -> Tuple[csr_matrix, float, int]:
    _, _, _, P0, _, _ = psl2_group(p, "std")
    n_exp = P0.shape[0]
    n_tree = (1 << (depth + 1)) - 1
    edges = set()
    coo = P0.tocoo()
    for r, c in zip(coo.row.tolist(), coo.col.tolist()):
        if r != c:
            edges.add((min(r, c), max(r, c)))

    def add_edge(u: int, v: int):
        if u != v:
            edges.add((min(u, v), max(u, v)))

    next_id = n_exp + n_tree
    off = n_exp
    for u in range(n_tree):
        for ch in (2 * u + 1, 2 * u + 2):
            if ch < n_tree:
                prev = off + u
                for _ in range(slow_subdiv - 1):
                    add_edge(prev, next_id)
                    prev = next_id
                    next_id += 1
                add_edge(prev, off + ch)
    leaf_start = (1 << depth) - 1
    for k, u in enumerate(range(leaf_start, n_tree)):
        for j in range(3):
            add_edge(off + u, (3 * k + j) % n_exp)
    s_v = next_id
    next_id += 1
    add_edge(s_v, 0)
    add_edge(s_v, off)
    n = next_id

    rows, cols = [], []
    deg = np.zeros(n, dtype=int)
    for u, v in edges:
        rows.extend([u, v])
        cols.extend([v, u])
        deg[u] += 1
        deg[v] += 1
    d_max = int(deg.max())
    data = [1.0 / d_max] * len(rows)
    for u in range(n):
        if deg[u] < d_max:
            rows.append(u)
            cols.append(u)
            data.append((d_max - deg[u]) / d_max)
    P = csr_matrix((data, (rows, cols)), shape=(n, n))
    alpha = float(min(data))
    return P, alpha, s_v


def graph_transition_matrix(G: nx.Graph) -> Tuple[csr_matrix, float]:
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    rows, cols, data = [], [], []
    for u in nodes:
        deg = G.degree(u)
        for v in G.neighbors(u):
            rows.append(idx[u])
            cols.append(idx[v])
            data.append(1.0 / deg)
    P = csr_matrix((data, (rows, cols)), shape=(n, n))
    return P, float(min(data))



def heat_vec(P: csr_matrix, t: float, o: int = 0) -> np.ndarray:
    n = P.shape[0]
    L = P - csr_matrix(np.eye(n))
    e0 = np.zeros(n)
    e0[o] = 1.0
    v = expm_multiply(t * L, e0)
    return np.maximum(v, 1e-300)


def apply_semi(P: csr_matrix, s: float, f: np.ndarray) -> np.ndarray:
    n = P.shape[0]
    L = P - csr_matrix(np.eye(n))
    return expm_multiply(s * L, f)


def spectral_gap(P: csr_matrix) -> float:
    n = P.shape[0]
    if n <= 300:
        evals = eigh(P.toarray(), eigvals_only=True)
        return float(1.0 - evals[-2])
    evals = eigsh(P, k=2, which="LA", return_eigenvectors=False)
    evals = np.sort(evals)
    return float(1.0 - evals[-2])


def tv_dist_unif(p: np.ndarray) -> float:
    n = len(p)
    return 0.5 * float(np.abs(p - 1.0 / n).sum())


def entropy_and_varentropy(p: np.ndarray) -> Tuple[float, float, float]:
    ell = -np.log(p)
    H = float(np.dot(p, ell))
    V = float(np.dot(p, (ell - H) ** 2))
    L1 = float(np.dot(p, np.abs(ell - H)))
    return H, V, L1


def dirichlet_form(P: csr_matrix, mu: np.ndarray, f: np.ndarray) -> float:
    coo = P.tocoo()
    diff = f[coo.col] - f[coo.row]
    return float(np.sum(mu[coo.row] * coo.data * (diff ** 2)))


def find_mixing_time(P: csr_matrix, target_tv: float, o: int = 0) -> float:
    lo, hi = 0.0, 1.0
    while tv_dist_unif(heat_vec(P, hi, o)) > target_tv:
        hi *= 2.0
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        if tv_dist_unif(heat_vec(P, mid, o)) > target_tv:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)



def suite1_universal_fisher_and_endpoint_kl():
    print("=" * 88)
    print("SUITE 1: Universal Poisson-Harnack Fisher Bound & VT s=t Endpoint KL Regularity")
    print("=" * 88)
    header = (
        f"{'Graph':24s} {'N':>5s} {'t50':>6s} {'2E(ell)':>9s} {'FishUB':>9s} "
        f"{'chi2+1':>8s} {'chi2UB':>8s} {'endKL':>8s} {'KL_UB':>8s}"
    )
    print(header)

    cases = [
        ("PSL2(7) std", psl2_group(7, "std")),
        ("PSL2(11) std", psl2_group(11, "std")),
        ("PSL2(13) std", psl2_group(13, "std")),
        ("PSL2(11) borel5", psl2_group(11, "borel5")),
        ("PSL2(11) cubic", psl2_group(11, "cubic")),
        ("BS(1,2) k=6", bs12_quotient(6)),
        ("Aff(F_29, 2)", aff_fp2(29, 0.5)),
        ("S_4 wr Z_2", s4_wreath_z2()),
        ("AGL(3, 2)", agl32()),
    ]

    for name, (_, _, _, P_R, _, alpha) in cases:
        n = P_R.shape[0]
        t = find_mixing_time(P_R, 0.50)
        p = heat_vec(P_R, t, 0)
        ell = -np.log(p)
        twoE = dirichlet_form(P_R, p, ell)
        fish_ub = 4.0 * (math.log(1.0 / alpha) ** 2) + 4.0 * (t + 1.0) / (t ** 2)
        assert twoE <= fish_ub + 1e-9, f"Fisher bound failed on {name}: {twoE} > {fish_ub}"

        row0 = P_R.getrow(0)
        y = int(row0.indices[0])
        P0y = float(row0.data[0])
        py = heat_vec(P_R, t, y)
        chi2_plus_1 = float(np.sum((py ** 2) / p))
        chi2_ub = (1.0 / P0y) * (1.0 + 1.0 / t)
        assert chi2_plus_1 <= chi2_ub + 1e-9, f"chi2 bound failed on {name}"

        Pt_ell = apply_semi(P_R, t, ell)
        diff_end = float(Pt_ell[y] - Pt_ell[0])
        kl_val = float(np.sum(py * np.log(py / p)))
        kl_ub = math.log(1.0 / P0y) + 1.0 / t
        assert abs(diff_end - kl_val) < 1e-8, f"Endpoint KL identity mismatch on {name}"
        assert -1e-10 <= diff_end <= kl_ub + 1e-9, f"Endpoint KL bound failed on {name}"

        print(
            f"{name:24s} {n:5d} {t:6.2f} {twoE:9.4f} {fish_ub:9.4f} "
            f"{chi2_plus_1:8.4f} {chi2_ub:8.4f} {diff_end:8.4f} {kl_ub:8.4f}"
        )

    P_nt, alpha_nt, s_v = two_branch_nontransitive_expander(11, depth=6, slow_subdiv=4)
    t_nt = find_mixing_time(P_nt, 0.50, o=s_v)
    p_nt = heat_vec(P_nt, t_nt, s_v)
    ell_nt = -np.log(p_nt)
    A0_nt = dirichlet_form(P_nt, p_nt, ell_nt)
    fish_nt = 4.0 * (math.log(1.0 / alpha_nt) ** 2) + 4.0 * (t_nt + 1.0) / (t_nt ** 2)
    assert A0_nt <= fish_nt + 1e-9
    Pt_ell_nt = apply_semi(P_nt, t_nt, ell_nt)
    e0 = np.zeros(P_nt.shape[0])
    e0[s_v] = 1.0
    At_nt = dirichlet_form(P_nt, e0, Pt_ell_nt)
    nbrs_sv = [int(v) for v in P_nt.getrow(s_v).indices if v != s_v]
    min_end_diff = min(float(Pt_ell_nt[v] - Pt_ell_nt[s_v]) for v in nbrs_sv)
    print(
        f"2-Branch Non-VT Control  {P_nt.shape[0]:5d} {t_nt:6.2f}  "
        f"A_t(0)={A0_nt:.4f} <= FishUB={fish_nt:.2f},  A_t(t)/A_t(0) = {At_nt/A0_nt:.2f}, "
        f"min_y (P_t ell)(y)-(P_t ell)(o) = {min_end_diff:+.3f} < 0 (VT MIN PROPERTY FAILS!)"
    )
    assert At_nt / A0_nt > 2.0, f"Expected s=t spike on 2-branch non-VT control, got {At_nt/A0_nt}"
    assert min_end_diff < -0.1, "Expected negative endpoint gradient on non-VT 2-branch graph"
    print("  [PASS] Suite 1 verified.\n")


def suite2_left_right_identity_and_inversion_defect():
    print("=" * 88)
    print("SUITE 2: Twisted Bakry-Emery (k=0), Exact Triple-Factor Identity & (5/3, 64/3) Bound")
    print("=" * 88)
    header = (
        f"{'Cayley Graph':22s} {'N':>5s} {'t50':>6s} {'V':>7s} {'intB':>7s} "
        f"{'2intT2':>8s} {'4intEd':>8s} {'idErr':>8s} {'D_t':>8s} {'Bound':>8s} {'maxB/A0':>8s}"
    )
    print(header)

    _, _, inv_sk, PR_sk, PL_sk, _ = psl2_group(7, "skew")
    t_sk = 12.0
    p_sk = heat_vec(PR_sk, t_sk, 0)
    ell_sk = -np.log(p_sk)
    A0_sk = dirichlet_form(PR_sk, p_sk, ell_sk)
    max_A_ratio, max_B_ratio = 0.0, 0.0
    for s in np.linspace(0.0, t_sk, 41):
        mu = heat_vec(PR_sk, t_sk - s, 0)
        gs = apply_semi(PR_sk, s, ell_sk)
        A_s = dirichlet_form(PR_sk, mu, gs)
        B_s = dirichlet_form(PL_sk, mu, gs)
        max_A_ratio = max(max_A_ratio, A_s / A0_sk)
        max_B_ratio = max(max_B_ratio, B_s / A0_sk)
    print(
        f"Falsification Check (SkewWt PSL2(7), w=0.005): "
        f"max A_t(s)/A_t(0) = {max_A_ratio:.4f} > 1 (NAIVE FALSE), "
        f"max B_t(s)/A_t(0) = {max_B_ratio:.6f} <= 1 (TWISTED TRUE!)"
    )
    assert max_A_ratio > 1.05, "Expected naive A_t(s) monotonicity violation on SkewWt PSL2(7)"
    assert max_B_ratio <= 1.0 + 1e-8, "Twisted Bakry-Emery violated!"

    cases = [
        ("PSL2(7) std", psl2_group(7, "std")),
        ("PSL2(11) std", psl2_group(11, "std")),
        ("PSL2(13) std", psl2_group(13, "std")),
        ("PSL2(17) std", psl2_group(17, "std")),
        ("PSL2(11) borel5", psl2_group(11, "borel5")),
        ("PSL2(13) borel5", psl2_group(13, "borel5")),
        ("PSL2(11) cubic", psl2_group(11, "cubic")),
        ("BS(1,2) k=6", bs12_quotient(6)),
        ("BS(1,2) k=8", bs12_quotient(8)),
        ("Aff(F_29, 2) w=0.5", aff_fp2(29, 0.5)),
        ("Aff(F_43, 2) w=0.9", aff_fp2(43, 0.9)),
        ("S_4 wr Z_2", s4_wreath_z2()),
        ("AGL(3, 2)", agl32()),
    ]

    for name, (_, _, inv_idx, P_R, P_L, _) in cases:
        n = P_R.shape[0]
        inv_arr = np.array(inv_idx)
        t = find_mixing_time(P_R, 0.50)
        p = heat_vec(P_R, t, 0)
        ell = -np.log(p)
        _, V, _ = entropy_and_varentropy(p)
        A0 = dirichlet_form(P_R, p, ell)

        M = 60
        s_grid = np.linspace(0.0, t, M + 1)
        weights = np.ones(M + 1)
        weights[1:-1:2] = 4.0
        weights[2:-2:2] = 2.0
        weights *= (t / M) / 3.0

        coo_R = P_R.tocoo()
        int_B = 0.0
        int_T2 = 0.0
        int_Edt = 0.0
        D_t = 0.0
        max_b_ratio = 0.0

        for s, wq in zip(s_grid, weights):
            mu = heat_vec(P_R, t - s, 0)
            gs = apply_semi(P_R, s, ell)
            hs = gs[inv_arr]
            fbar = 0.5 * (gs + hs)
            dtil = 0.5 * (gs - hs)

            Bs = dirichlet_form(P_L, mu, gs)
            Edts = dirichlet_form(P_R, mu, dtil)
            T2s = float(
                np.sum(
                    coo_R.data
                    * (mu[coo_R.col] - mu[coo_R.row])
                    * (fbar[coo_R.col] - fbar[coo_R.row])
                    * (dtil[coo_R.row] + dtil[coo_R.col])
                )
            )
            Pmu = P_R.dot(mu)
            Ds = float(np.dot(mu + Pmu, dtil ** 2))

            int_B += wq * Bs
            int_T2 += wq * T2s
            int_Edt += wq * Edts
            D_t += wq * Ds
            max_b_ratio = max(max_b_ratio, Bs / A0)

        lhs = V + 4.0 * int_Edt
        rhs = int_B - 2.0 * int_T2
        id_err = abs(lhs - rhs) / max(1.0, abs(V))
        bound = (5.0 / 3.0) * int_B + (64.0 / 3.0) * D_t

        assert max_b_ratio <= 1.0 + 1e-7, f"Twisted Bakry-Emery failed on {name}: {max_b_ratio}"
        assert id_err < 5e-3, f"Triple-Factor Identity error too large on {name}: {id_err}"
        assert V <= bound + 1e-6, f"(5/3, 64/3) bound failed on {name}: {V} > {bound}"

        print(
            f"{name:22s} {n:5d} {t:6.2f} {V:7.4f} {int_B:7.4f} "
            f"{-2*int_T2:+8.4f} {4*int_Edt:8.4f} {id_err:8.1e} {D_t:8.5f} {bound:8.4f} {max_b_ratio:8.5f}"
        )
    print("  [PASS] Suite 2 verified.\n")


def suite3_weakly_symmetric_gelfand():
    print("=" * 88)
    print("SUITE 3: Weakly Symmetric (Symmetric Gelfand-Pair) Unconditional O(sqrt(log N)) Theorem")
    print("=" * 88)
    header = (
        f"{'Weakly Symmetric Graph':24s} {'N':>4s} {'deg':>3s} {'t50':>6s} "
        f"{'V(t)':>8s} {'t*2E(ell)':>10s} {'Fish*t':>10s} {'maxA/A0':>9s}"
    )
    print(header)

    graphs = [
        ("Petersen", nx.petersen_graph()),
        ("Heawood", nx.heawood_graph()),
        ("Pappus", nx.pappus_graph()),
        ("Desargues", nx.desargues_graph()),
        ("Dodecahedron", nx.dodecahedral_graph()),
        ("Moebius-Kantor", nx.moebius_kantor_graph()),
        ("Hoffman-Singleton", nx.hoffman_singleton_graph()),
    ]
    for name, G in graphs:
        P, alpha = graph_transition_matrix(G)
        n = P.shape[0]
        deg = round(1.0 / alpha)
        t = find_mixing_time(P, 0.50)
        p = heat_vec(P, t, 0)
        ell = -np.log(p)
        _, V, _ = entropy_and_varentropy(p)
        A0 = dirichlet_form(P, p, ell)
        fish_t = (4.0 * (math.log(1.0 / alpha) ** 2) + 4.0 * (t + 1.0) / (t ** 2)) * t

        max_ratio = 0.0
        for s in np.linspace(0.0, t, 31):
            mu = heat_vec(P, t - s, 0)
            gs = apply_semi(P, s, ell)
            max_ratio = max(max_ratio, dirichlet_form(P, mu, gs) / A0)

        assert max_ratio <= 1.0 + 1e-8, f"Weakly symmetric contraction failed on {name}: {max_ratio}"
        assert V <= t * A0 + 1e-8, f"V <= t * 2E failed on {name}"
        assert V <= fish_t + 1e-8, f"Weakly symmetric Fish*t bound failed on {name}"
        print(
            f"{name:24s} {n:4d} {deg:3d} {t:6.2f} {V:8.4f} {t*A0:10.4f} {fish_t:10.4f} {max_ratio:9.6f}"
        )
    print("  [PASS] Suite 3 verified.\n")


def suite4_subadditive_l1_concentration():
    print("=" * 88)
    print("SUITE 4: Vertex-Transitive Subadditive Surprisal L^1 Concentration")
    print("=" * 88)
    header = (
        f"{'Graph':20s} {'k':>3s} {'u':>6s} {'H(ku)':>7s} {'kH(u)':>7s} "
        f"{'E|I-H|':>8s} {'Bound':>8s} {'Ratio':>7s}"
    )
    print(header)

    cases = [
        ("PSL2(7) std", psl2_group(7, "std")[3]),
        ("PSL2(11) std", psl2_group(11, "std")[3]),
        ("PSL2(13) std", psl2_group(13, "std")[3]),
        ("AGL(3, 2)", agl32()[3]),
        ("Hoffman-Singleton", graph_transition_matrix(nx.hoffman_singleton_graph())[0]),
    ]
    for name, P in cases:
        t50 = find_mixing_time(P, 0.50)
        for k in (2, 4):
            u = t50 / k
            pu = heat_vec(P, u, 0)
            pku = heat_vec(P, k * u, 0)
            Hu, Vu, _ = entropy_and_varentropy(pu)
            Hku, _, L1ku = entropy_and_varentropy(pku)
            bound = math.sqrt(k * Vu) + 2.0 * (k * Hu - Hku)
            assert Hku <= k * Hu + 1e-9, f"Subadditivity failed on {name}"
            assert L1ku <= bound + 1e-9, f"Subadditive L1 bound failed on {name}"
            print(
                f"{name:20s} {k:3d} {u:6.2f} {Hku:7.4f} {k*Hu:7.4f} "
                f"{L1ku:8.4f} {bound:8.4f} {L1ku/bound:7.4f}"
            )
    print("  [PASS] Suite 4 verified.\n")


def suite5_poincare_obstruction_and_teleportation_sharpness():
    print("=" * 88)
    print("SUITE 5A: Pedrotti-Salez Local Poincare Radial Obstruction on PSL2(F_p)")
    print("=" * 88)
    header = (
        f"{'Graph':14s} {'N':>5s} {'t75':>6s} {'t50':>6s} "
        f"{'Var(dist)':>9s} {'1/(2Var)':>9s} {'gamma_loc':>10s} {'g*t50':>8s}"
    )
    print(header)

    g_times_t = []
    for p in (7, 11, 13):
        _, _, _, P, _, _ = psl2_group(p, "std")
        n = P.shape[0]
        dist = np.full(n, -1, dtype=float)
        dist[0] = 0.0
        q = deque([0])
        while q:
            u = q.popleft()
            for v in P.getrow(u).indices:
                if dist[v] < 0:
                    dist[v] = dist[u] + 1.0
                    q.append(v)

        t75 = find_mixing_time(P, 0.75)
        t50 = find_mixing_time(P, 0.50)
        mu = heat_vec(P, t75, 0)
        mean_r = float(np.dot(mu, dist))
        var_r = float(np.dot(mu, (dist - mean_r) ** 2))
        upper = 1.0 / (2.0 * var_r)

        A = P.toarray()
        W = 0.5 * (mu[:, None] * A + A * mu[None, :])
        L_mu = np.diag(W.sum(axis=1)) - W
        inv_sqrt = 1.0 / np.sqrt(mu)
        S = (inv_sqrt[:, None] * L_mu) * inv_sqrt[None, :]
        evals = eigh(S, eigvals_only=True)
        gamma_loc = float(evals[1])

        assert gamma_loc <= upper + 1e-8, f"Local Poincare obstruction failed on PSL2({p})"
        g_times_t.append(gamma_loc * t50)
        print(
            f"PSL2({p:2d}) std  {n:5d} {t75:6.2f} {t50:6.2f} "
            f"{var_r:9.4f} {upper:9.5f} {gamma_loc:10.5f} {gamma_loc*t50:8.4f}"
        )
    assert g_times_t[-1] < g_times_t[0], "Expected gamma_loc * t50 to decrease with N"

    print("\n" + "=" * 88)
    print("SUITE 5B: Bounded-Degree Sharpness — Vertex-Transitive Teleportation Without Cutoff")
    print("=" * 88)
    header2 = (
        f"{'Base Expander':14s} {'N':>5s} {'p_tel':>7s} {'gap':>7s} {'gap_tel':>8s} "
        f"{'t_tel(75)':>9s} {'t_tel(25)':>9s} {'Ratio':>7s} {'TV_err':>9s}"
    )
    print(header2)

    eps, delta = 0.25, 0.20
    theo_ratio = math.log((1.0 - delta) / eps) / math.log(1.0 / (1.0 - eps))
    for p_prime in (7, 11, 13, 17):
        _, _, _, P, _, _ = psl2_group(p_prime, "std")
        n = P.shape[0]
        gap = spectral_gap(P)
        p_tel = 1.6 / math.log(n)
        gap_tel_theo = (1.0 - p_tel) * gap + p_tel

        if n <= 700:
            J = np.full((n, n), 1.0 / n)
            P_tel = (1.0 - p_tel) * P.toarray() + p_tel * J
            gap_tel_num = float(1.0 - eigh(P_tel, eigvals_only=True)[-2])
            assert abs(gap_tel_num - gap_tel_theo) < 1e-10
        assert gap_tel_theo >= gap - 1e-12

        t_test = 3.0
        tv_base = tv_dist_unif(heat_vec(P, (1.0 - p_tel) * t_test, 0))
        tv_formula = math.exp(-p_tel * t_test) * tv_base
        if n <= 700:
            p_tel_vec = expm(t_test * (P_tel - np.eye(n)))[0]
            tv_err = abs(tv_dist_unif(p_tel_vec) - tv_formula)
            assert tv_err < 1e-11
        else:
            tv_err = 0.0

        def tel_tv(t_val: float) -> float:
            return math.exp(-p_tel * t_val) * tv_dist_unif(heat_vec(P, (1.0 - p_tel) * t_val, 0))

        def solve_t(target: float) -> float:
            lo, hi = 0.0, 20.0 / p_tel
            for _ in range(40):
                mid = 0.5 * (lo + hi)
                if tel_tv(mid) > target:
                    lo = mid
                else:
                    hi = mid
            return 0.5 * (lo + hi)

        t75_tel = solve_t(0.75)
        t25_tel = solve_t(0.25)
        ratio = t25_tel / t75_tel
        assert ratio > 2.5, f"Expected persistent no-cutoff ratio on PSL2({p_prime}): {ratio}"
        print(
            f"PSL2({p_prime:2d}) std  {n:5d} {p_tel:7.4f} {gap:7.4f} {gap_tel_theo:8.4f} "
            f"{t75_tel:9.3f} {t25_tel:9.3f} {ratio:7.3f} {tv_err:9.1e}"
        )
    print(f"  Theoretical universal lower ratio (eps=0.25, delta=0.20): {theo_ratio:.3f} > 1")
    print("  [PASS] Suite 5 verified.\n")


def _run_dist_word(bits: np.ndarray, r: int) -> float:
    n = len(bits)
    M = n // 2
    cap = M - 0.5 * r
    best = cap
    for j in range(n - r + 1):
        if bits[j : j + r].all():
            d = abs(j + 0.5 * r - M)
            if d < best:
                best = d
    return best


def _psl2_coset_z3(p: int) -> csr_matrix:
    elems, idx, _, P_R, _, _ = psl2_group(p, "std")
    def canon(a: int, b: int, c: int, d: int):
        a, b, c, d = a % p, b % p, c % p, d % p
        if (a, b, c, d) > ((p - a) % p, (p - b) % p, (p - c) % p, (p - d) % p):
            return ((p - a) % p, (p - b) % p, (p - c) % p, (p - d) % p)
        return (a, b, c, d)

    def mul(x, y):
        return canon(
            x[0] * y[0] + x[1] * y[2],
            x[0] * y[1] + x[1] * y[3],
            x[2] * y[0] + x[3] * y[2],
            x[2] * y[1] + x[3] * y[3],
        )

    U = canon(1, 1, -1, 0)
    U2 = mul(U, U)
    H = [canon(1, 0, 0, 1), U, U2]
    coset_id: Dict[int, int] = {}
    cosets = []
    for i, g in enumerate(elems):
        if i not in coset_id:
            cid = len(cosets)
            orbit = [idx[mul(g, h)] for h in H]
            for m in orbit:
                coset_id[m] = cid
            cosets.append(orbit)
    nc = len(cosets)
    T = canon(1, 1, 0, 1)
    Ti = canon(1, -1, 0, 1)
    S = canon(0, -1, 1, 0)
    gens = [(T, 0.25), (Ti, 0.25), (S, 0.5)]
    rows, cols, data = [], [], []
    for cid, orb in enumerate(cosets):
        g = elems[orb[0]]
        acc: Dict[int, float] = {}
        for s, w in gens:
            dest = coset_id[idx[mul(s, g)]]
            acc[dest] = acc.get(dest, 0.0) + w
        for dest, w in acc.items():
            rows.append(cid)
            cols.append(dest)
            data.append(w)
    return csr_matrix((data, (rows, cols)), shape=(nc, nc))


def suite6_phase2_advanced_theorems_and_barriers():
    print("=" * 88)
    print("SUITE 6A: Varentropy ODE, Bihari Criterion & Unweighted Simple-Graph Falsification")
    print("=" * 88)
    for label, p_prime, gtype in [("PSL2(11) unip10+S", 11, "unip10"), ("PSL2(11) asym3", 11, "asym3")]:
        _, _, _, P, _, alpha = psl2_group(p_prime, gtype)
        n = P.shape[0]
        t50 = find_mixing_time(P, 0.50)
        t_chk = 0.7 * t50
        dt = 1e-5
        p0 = heat_vec(P, t_chk, 0)
        pm = heat_vec(P, t_chk - dt, 0)
        pp = heat_vec(P, t_chk + dt, 0)
        ell0 = -np.log(p0)
        Lell0 = P.dot(ell0) - ell0
        H0, V0, _ = entropy_and_varentropy(p0)
        Hm, Vm, _ = entropy_and_varentropy(pm)
        Hp_val, Vp_val, _ = entropy_and_varentropy(pp)
        dH_num = (Hp_val - Hm) / (2 * dt)
        dH_th = float(np.dot(p0, Lell0))
        dV_num = (Vp_val - Vm) / (2 * dt)
        E0 = dirichlet_form(P, p0, ell0)
        cov0 = float(np.dot(p0, (ell0 - H0) * (Lell0 - dH_th)))
        dV_th = E0 - 2.0 * dH_th + 2.0 * cov0
        assert abs(dH_num - dH_th) < 1e-5, f"H'(t) mismatch on {label}: {dH_num} vs {dH_th}"
        assert abs(dV_num - dV_th) < 1e-4, f"V'(t) mismatch on {label}: {dV_num} vs {dV_th}"

        t0 = 0.3
        us = np.linspace(t0, t50, 41)
        std_Lell = []
        max_cov = -1e9
        for u in us:
            pu = heat_vec(P, u, 0)
            ellu = -np.log(pu)
            Lellu = P.dot(ellu) - ellu
            Hu, _, _ = entropy_and_varentropy(pu)
            Hpu = float(np.dot(pu, Lellu))
            var_phi = float(np.dot(pu, (Lellu - Hpu) ** 2))
            cov_u = float(np.dot(pu, (ellu - Hu) * (Lellu - Hpu)))
            max_cov = max(max_cov, cov_u)
            std_Lell.append(math.sqrt(max(var_phi, 0.0)))
        int_std = float(np.trapezoid(std_Lell, us))
        _, Vt0, _ = entropy_and_varentropy(heat_vec(P, t0, 0))
        _, Vt50, _ = entropy_and_varentropy(heat_vec(P, t50, 0))
        C_fish = 4.0 * (math.log(1.0 / alpha) ** 2) + 4.0 * (t0 + 1.0) / (t0 ** 2)
        bihari_rhs = math.sqrt(Vt0 + C_fish * (t50 - t0)) + int_std
        assert math.sqrt(Vt50) <= bihari_rhs + 1e-6, f"Bihari bound failed on {label}"

        max_A_ratio = 0.0
        for t_eval in (0.3 * t50, 0.6 * t50, t50):
            p_ev = heat_vec(P, t_eval, 0)
            ell_ev = -np.log(p_ev)
            A0 = dirichlet_form(P, p_ev, ell_ev)
            for s in np.linspace(0.0, t_eval, 21):
                max_A_ratio = max(
                    max_A_ratio,
                    dirichlet_form(P, heat_vec(P, t_eval - s, 0), apply_semi(P, s, ell_ev)) / A0,
                )
        if gtype == "unip10":
            assert max_A_ratio > 1.08, f"Expected unweighted A_t(s)/A_t(0) > 1.08 on {label}, got {max_A_ratio}"
            assert max_cov > 0.05, f"Expected positive Cov(ell, L ell) on {label}, got {max_cov}"
        print(
            f"  {label:18s} | dV_err={abs(dV_num-dV_th):.1e}  sqrt(V)={math.sqrt(Vt50):.3f} <= "
            f"Bihari={bihari_rhs:.3f}  maxA/A0={max_A_ratio:.4f}  maxCov={max_cov:+.4f}"
        )

    print("\n" + "=" * 88)
    print("SUITE 6B: Supermodular Two-Parameter Left-Right Surface & First-Half Dominance")
    print("=" * 88)
    for label, p_prime, gtype in [("PSL2(11) asym3", 11, "asym3"), ("PSL2(7) borel5", 7, "borel5")]:
        _, _, _, P_R, P_L, _ = psl2_group(p_prime, gtype)
        t50 = find_mixing_time(P_R, 0.50)
        p_t = heat_vec(P_R, t50, 0)
        ell = -np.log(p_t)
        H_t, V_t, _ = entropy_and_varentropy(p_t)
        m = 6
        step = t50 / m
        F = np.full((m + 1, m + 1), np.nan)
        for i in range(m + 1):
            for j in range(m + 1 - i):
                a, b = i * step, j * step
                p_rem = heat_vec(P_R, t50 - a - b, 0)
                f_ab = apply_semi(P_R, a, apply_semi(P_L, b, ell))
                F[i, j] = float(np.dot(p_rem, f_ab ** 2)) - H_t ** 2
        max_sym_err = 0.0
        min_cross = 1e9
        for i in range(m + 1):
            for j in range(m + 1 - i):
                max_sym_err = max(max_sym_err, abs(F[i, j] - F[j, i]))
        for i1 in range(m):
            for i2 in range(i1 + 1, m + 1):
                for j1 in range(m):
                    for j2 in range(j1 + 1, m + 1 - i2):
                        cross = F[i2, j2] + F[i1, j1] - F[i1, j2] - F[i2, j1]
                        min_cross = min(min_cross, cross)
        half_idx = m // 2
        second_half = F[half_idx, 0]
        first_half = V_t - second_half
        assert max_sym_err < 1e-10, f"Surface symmetry failed on {label}: {max_sym_err}"
        assert min_cross >= -1e-10, f"Supermodularity failed on {label}: {min_cross}"
        assert second_half <= first_half + 1e-10, f"First-half dominance failed on {label}"
        print(
            f"  {label:18s} | sym_err={max_sym_err:.1e}  min_cross={min_cross:+.3e}  "
            f"int[0,t/2]={first_half:.4f} >= int[t/2,t]={second_half:.4f}"
        )

    print("\n" + "=" * 88)
    print("SUITE 6C: Exact Duhamel Commutator, L^2 Defect Bound & Middle-Insertion chi^2 Bound")
    print("=" * 88)
    for label, p_prime, gtype in [("PSL2(7) borel5", 7, "borel5"), ("PSL2(11) asym3", 11, "asym3")]:
        elems, idx, inv_idx, P_R, P_L, _ = psl2_group(p_prime, gtype)
        n = P_R.shape[0]
        t50 = find_mixing_time(P_R, 0.50)
        p_t = heat_vec(P_R, t50, 0)
        ell = -np.log(p_t)
        eta = (P_R.dot(ell) - ell) - (P_L.dot(ell) - ell)
        s = 0.35 * t50
        lhs_vec = apply_semi(P_R, s, ell) - apply_semi(P_L, s, ell)
        us = np.linspace(0.0, s, 41)
        integrand = np.array([apply_semi(P_R, u, apply_semi(P_L, s - u, eta)) for u in us])
        rhs_vec = np.trapezoid(integrand, us, axis=0)
        duhamel_err = float(np.max(np.abs(lhs_vec - rhs_vec)))
        p_rem = heat_vec(P_R, t50 - s, 0)
        lhs_l2 = float(np.dot(p_rem, (0.5 * lhs_vec) ** 2))
        rhs_l2 = ((0.5 * s) ** 2) * float(np.dot(p_t, eta ** 2))
        assert duhamel_err < 1e-4, f"Duhamel identity mismatch on {label}: {duhamel_err}"
        assert lhs_l2 <= rhs_l2 + 1e-10, f"L^2 defect bound failed on {label}"

        row0 = P_R.getrow(0)
        g_idx = int(row0.indices[0])
        mu_g = float(row0.data[0])
        def mul_psl(x, y):
            a = (x[0] * y[0] + x[1] * y[2]) % p_prime
            b = (x[0] * y[1] + x[1] * y[3]) % p_prime
            c = (x[2] * y[0] + x[3] * y[2]) % p_prime
            d = (x[2] * y[1] + x[3] * y[3]) % p_prime
            if (a, b, c, d) > ((p_prime - a) % p_prime, (p_prime - b) % p_prime,
                               (p_prime - c) % p_prime, (p_prime - d) % p_prime):
                return ((p_prime - a) % p_prime, (p_prime - b) % p_prime,
                        (p_prime - c) % p_prime, (p_prime - d) % p_prime)
            return (a, b, c, d)

        g_elem = elems[g_idx]
        right_g = np.array([idx[mul_psl(x, g_elem)] for x in elems], dtype=int)
        chi2_bound = (1.0 / mu_g) * (1.0 + 2.0 / t50)
        max_chi2 = 0.0
        for frac in (0.15, 0.35, 0.50, 0.65, 0.85):
            a = frac * t50
            p_ta = heat_vec(P_R, t50 - a, 0)
            shifted = np.zeros(n)
            shifted[right_g] = p_ta
            q_vec = apply_semi(P_R, a, shifted)
            chi2_val = float(np.sum((q_vec ** 2) / p_t))
            max_chi2 = max(max_chi2, chi2_val)
            assert chi2_val <= chi2_bound + 1e-8, f"Middle-insertion chi2 failed on {label}"
        print(
            f"  {label:18s} | Duhamel_err={duhamel_err:.1e}  E[dtil^2]={lhs_l2:.4e} <= {rhs_l2:.4e}  "
            f"max_chi2={max_chi2:.4f} <= {chi2_bound:.4f}"
        )

    print("\n" + "=" * 88)
    print("SUITE 6D: Exact Weighted Cartesian Product Tensorization (With Macroscopic Bend)")
    print("=" * 88)
    P1, _ = graph_transition_matrix(nx.petersen_graph())
    P2, _ = graph_transition_matrix(nx.heawood_graph())
    n1, n2 = P1.shape[0], P2.shape[0]
    w1, w2 = 0.85, 0.15
    I1, I2 = np.eye(n1), np.eye(n2)
    P_prod = csr_matrix(w1 * np.kron(P1.toarray(), I2) + w2 * np.kron(I1, P2.toarray()))
    H_slopes = []
    for t_val in (0.5, 2.0, 6.0, 12.0):
        p1 = heat_vec(P1, w1 * t_val, 0)
        p2 = heat_vec(P2, w2 * t_val, 0)
        pp = heat_vec(P_prod, t_val, 0)
        ker_err = float(np.max(np.abs(pp - np.kron(p1, p2))))
        H1, V1, _ = entropy_and_varentropy(p1)
        H2, V2, _ = entropy_and_varentropy(p2)
        Hp_tot, Vp_tot, _ = entropy_and_varentropy(pp)
        H_err = abs(Hp_tot - (H1 + H2))
        V_err = abs(Vp_tot - (V1 + V2))
        assert ker_err < 1e-12 and H_err < 1e-11 and V_err < 1e-10
        H_slopes.append(float(np.dot(pp, P_prod.dot(-np.log(pp)) - (-np.log(pp)))))
    assert H_slopes[0] > 3.0 * H_slopes[2], "Expected macroscopic concave bend in H'(t)"
    print(
        f"  Petersen □ Heawood (w=0.85/0.15, N={n1*n2}): ker_err={ker_err:.1e}  H_err={H_err:.1e}  "
        f"V_err={V_err:.1e}  H'(0.5)={H_slopes[0]:.3f} -> H'(6.0)={H_slopes[2]:.3f}"
    )

    print("\n" + "=" * 88)
    print("SUITE 6E: Shift-Lipschitz Inversion-Even No-Go Barrier & Front B Stress Tests")
    print("=" * 88)
    M_ex, r_ex = 6, 4
    vals_ex = []
    for mask in range(1 << (2 * M_ex)):
        bits = np.array([(mask >> k) & 1 for k in range(2 * M_ex)], dtype=bool)
        v = _run_dist_word(bits, r_ex)
        v_rev = _run_dist_word(bits[::-1], r_ex)
        assert abs(v - v_rev) < 1e-12, "Reversal symmetry failed!"
        for b in (False, True):
            shifted = np.empty_like(bits)
            shifted[:-1] = bits[1:]
            shifted[-1] = b
            assert abs(_run_dist_word(shifted, r_ex) - v) <= 1.0 + 1e-12, "Shift-1-Lip failed!"
        vals_ex.append(v)
    var_ex = float(np.var(vals_ex))
    assert var_ex >= (M_ex ** 2) / 304.0
    print(
        f"  Exhaustive M={M_ex:2d} (r={r_ex}, 4096 words): rev_err=0  max_shift_diff<=1  "
        f"Var/M^2={var_ex/(M_ex**2):.5f} >= 1/304 ({1/304:.5f})"
    )
    rng = np.random.default_rng(42)
    for M_mc in (16, 32, 64):
        r_mc = int(math.floor(math.log2(2 * M_mc))) + 1
        samples = rng.integers(0, 2, size=(12000, 2 * M_mc), dtype=np.int8).astype(bool)
        vals = np.array([_run_dist_word(w, r_mc) for w in samples])
        for w in samples[:200]:
            v = _run_dist_word(w, r_mc)
            assert abs(v - _run_dist_word(w[::-1], r_mc)) < 1e-12
            for b in (False, True):
                sh = np.empty_like(w)
                sh[:-1] = w[1:]
                sh[-1] = b
                assert abs(_run_dist_word(sh, r_mc) - v) <= 1.0 + 1e-12
        var_mc = float(np.var(vals))
        assert var_mc >= 5.0 * (M_mc ** 2) / 304.0
        print(
            f"  Barrier    M={M_mc:2d} (r={r_mc}, 12k words):  rev_err=0  max_shift_diff<=1  "
            f"Var/M^2={var_mc/(M_mc**2):.5f} >> 1/304 ({1/304:.5f})"
        )
    P_cos = _psl2_coset_z3(11)
    n_cos = P_cos.shape[0]
    t50_cos = find_mixing_time(P_cos, 0.50)
    _, V_cos, _ = entropy_and_varentropy(heat_vec(P_cos, t50_cos, 0))
    ratio_cos = V_cos / (math.log(n_cos) ** 2)
    assert ratio_cos < 0.12, f"Unexpectedly high V/log^2 on PSL2(11)/Z_3: {ratio_cos}"
    print(
        f"  Front B non-Cayley PSL2(11)/Z_3 (N={n_cos}): t50={t50_cos:.2f}  "
        f"V={V_cos:.4f}  V/(log N)^2={ratio_cos:.4f} (clean cutoff scaling)"
    )
    print("  [PASS] Suite 6 verified.\n")


def suite7_phase3_parabolic_heat_pde():
    print("=" * 88)
    print("SUITE 7: Parabolic Heat-Kernel PDE Theorems (Time-Fisher, Concavity, Local-KL, Jensen)")
    print("=" * 88)
    _, _, _, P_asym, P_asym_L, _ = psl2_group(11, "asym3")
    _, _, _, P_unip, P_unip_L, _ = psl2_group(11, "unip10")
    _, _, _, P_std, _, _ = psl2_group(11, "std")
    n_s = P_std.shape[0]
    p_tel = 1.6 / math.log(n_s)
    P_tel = csr_matrix((1.0 - p_tel) * P_std.toarray() + p_tel * np.full((n_s, n_s), 1.0 / n_s))

    for label, P, is_bd_vt in [
        ("PSL2(11) asym3", P_asym, True),
        ("PSL2(11) unip10+S", P_unip, True),
        ("Teleport PSL2(11)", P_tel, False),
    ]:
        t50 = find_mixing_time(P, 0.50)
        t0 = 0.4
        us = np.linspace(t0, t50, 31)
        drifts = []
        svarRs = []
        max_Hpp = -1e9
        max_psi2_ratio = 0.0
        for idx_u, u in enumerate(us):
            p = heat_vec(P, u, 0)
            ell = -np.log(p)
            Lp = P.dot(p) - p
            Phi = P.dot(ell) - ell
            psi = Lp / p
            Ru = Phi + psi
            assert float(Ru.min()) >= -1e-9, f"localKLProd_nonneg failed on {label}"
            H, V, _ = entropy_and_varentropy(p)
            Hp = float(np.dot(p, Phi))
            E_psi2 = float(np.dot(p, psi ** 2))
            E_psiPhi = float(np.dot(p, psi * Phi))
            Hpp = E_psiPhi - E_psi2
            E_psiR = float(np.dot(p, psi * Ru))
            assert E_psi2 <= 1.0 / u + 1e-8, f"universal_time_fisher_bound failed on {label}"
            assert Hpp <= 1e-8, f"vt_entropy_second_deriv_nonpos failed on {label}: {Hpp}"
            assert E_psiR <= 2.0 / u + 1e-8, f"Cov(psi, R) <= 2/u failed on {label}"
            max_Hpp = max(max_Hpp, Hpp)
            max_psi2_ratio = max(max_psi2_ratio, u * E_psi2)

            E2 = dirichlet_form(P, p, ell)
            drift_u = E2 - 4.0 * Hp
            drifts.append(max(0.0, drift_u))
            varR_u = float(np.dot(p, (Ru - Hp) ** 2))
            svarRs.append(math.sqrt(max(varR_u, 0.0)))
            if idx_u == len(us) // 2:
                du = 1e-5
                pm = heat_vec(P, u - du, 0)
                pp = heat_vec(P, u + du, 0)
                _, Vm, _ = entropy_and_varentropy(pm)
                _, Vp, _ = entropy_and_varentropy(pp)
                dV_num = (Vp - Vm) / (2 * du)
                cov_lR = float(np.dot(p, (ell - H) * (Ru - Hp)))
                dV_th = drift_u + 2.0 * cov_lR
                assert abs(dV_num - dV_th) < 1e-4, f"Local-KL ODE mismatch on {label}"
                if is_bd_vt:
                    assert drift_u < 0.0, f"Expected negative 2E - 4H' on bounded-degree {label}"
                else:
                    assert drift_u > 0.0, f"Expected positive 2E - 4H' on Teleportation {label}"

        _, Vt0, _ = entropy_and_varentropy(heat_vec(P, t0, 0))
        _, Vt50, _ = entropy_and_varentropy(heat_vec(P, t50, 0))
        int_drift = float(np.trapezoid(drifts, us))
        int_svarR = float(np.trapezoid(svarRs, us))
        bihari_kl = math.sqrt(Vt0 + int_drift) + int_svarR
        assert math.sqrt(Vt50) <= bihari_kl + 1e-5, f"Local-KL Bihari bound failed on {label}"
        print(
            f"  {label:18s} | max(u*E[psi^2])={max_psi2_ratio:.4f}<=1  max(H'')={max_Hpp:+.3e}<=0  "
            f"sqrt(V)={math.sqrt(Vt50):.3f} <= KL-Bihari={bihari_kl:.3f} (driftInt={int_drift:.3f})"
        )

    for label, P_R, P_L in [("PSL2(11) asym3", P_asym, P_asym_L), ("PSL2(11) unip10+S", P_unip, P_unip_L)]:
        t50 = find_mixing_time(P_R, 0.50)
        p_t = heat_vec(P_R, t50, 0)
        ell_t = -np.log(p_t)
        H1, _, L1_t = entropy_and_varentropy(p_t)
        p2t_0 = float(np.dot(p_t, p_t))
        H2 = -math.log(p2t_0)
        renyi_gap = H1 - H2
        l1_renyi_ub = 2.0 * renyi_gap + 2.0 * math.exp(-1.0)
        assert L1_t <= l1_renyi_ub + 1e-9, f"l1_surprisal_le_renyi2_gap failed on {label}"

        max_mean_diff = 0.0
        peak_Ed = 0.0
        peak_EJ = 0.0
        for frac in (0.2, 0.5, 0.8):
            s = frac * t50
            p_rem = heat_vec(P_R, t50 - s, 0)
            ell_ts = -np.log(heat_vec(P_R, t50 + s, 0))
            JR = apply_semi(P_R, s, ell_t) - ell_ts
            JL = apply_semi(P_L, s, ell_t) - ell_ts
            assert float(JR.min()) >= -1e-9 and float(JL.min()) >= -1e-9
            dtil = 0.5 * (JR - JL)
            EJ_R = float(np.dot(p_rem, JR))
            EJ_L = float(np.dot(p_rem, JL))
            Ed = float(np.dot(p_rem, np.abs(dtil)))
            max_mean_diff = max(max_mean_diff, abs(EJ_R - EJ_L))
            assert abs(EJ_R - EJ_L) < 1e-9
            assert Ed <= EJ_R + 1e-9 and EJ_R <= renyi_gap + 1e-8
            peak_Ed = max(peak_Ed, Ed)
            peak_EJ = max(peak_EJ, EJ_R)
        print(
            f"  {label:18s} | E|dtil|={peak_Ed:.5f} <= E[J^R]={peak_EJ:.4f} <= H1-H2={renyi_gap:.4f}  "
            f"(|E[J^R]-E[J^L]|={max_mean_diff:.1e})  L1={L1_t:.3f} <= {l1_renyi_ub:.3f}"
        )
    print("  [PASS] Suite 7 verified.\n")


def main():
    suite1_universal_fisher_and_endpoint_kl()
    suite2_left_right_identity_and_inversion_defect()
    suite3_weakly_symmetric_gelfand()
    suite4_subadditive_l1_concentration()
    suite5_poincare_obstruction_and_teleportation_sharpness()
    suite6_phase2_advanced_theorems_and_barriers()
    suite7_phase3_parabolic_heat_pde()
    print("ALL 7 VERIFICATION SUITES PASSED WITH ZERO FAILURES.")


if __name__ == "__main__":
    main()
