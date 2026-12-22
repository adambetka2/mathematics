#!/usr/bin/env python3

from __future__ import annotations

import math
import os
import sys
from collections import deque
from typing import Dict, List, Tuple

import numpy as np
from scipy.sparse import csr_matrix

sys.path.insert(
    0,
    os.path.join(
        os.path.dirname(__file__),
        "..",
        "..",
        "results",
        "vertex-transitive-expander-cutoff",
        "experiments",
    ),
)
import verify_cutoff as vct


def analyze_graph(name: str, P: csr_matrix, is_simple_unweighted: bool = True):
    n = P.shape[0]
    row0 = P.getrow(0)
    deg = len(row0.indices)
    alpha = float(row0.data.min())
    gap = vct.spectral_gap(P)
    t75 = vct.find_mixing_time(P, 0.75)
    t50 = vct.find_mixing_time(P, 0.50)
    t25 = vct.find_mixing_time(P, 0.25)
    ratio = t25 / max(t75, 1e-12)
    p = vct.heat_vec(P, t50, 0)
    H, V, L1 = vct.entropy_and_varentropy(p)
    ell = -np.log(p)
    z = (ell - H) / math.sqrt(max(V, 1e-15))
    skew = float(np.dot(p, z ** 3))
    kurt = float(np.dot(p, z ** 4))
    bc = (skew ** 2 + 1.0) / max(kurt, 1e-12)
    logN = math.log(n)
    print(
        f"{name:30s} {n:5d} {deg:3d} {gap:6.3f} {t75:6.2f} {t50:6.2f} {t25:6.2f} "
        f"{ratio:5.2f} {V/(logN**2):7.4f} {L1/logN:6.3f} {bc:5.3f}"
    )
    return dict(name=name, n=n, deg=deg, gap=gap, t75=t75, t50=t50, t25=t25, ratio=ratio, V=V, bc=bc)


def psl2_borel_heavy(p: int, k_unip: int = 4, include_diag: bool = True):
    def canon(a, b, c, d):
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
    S = canon(0, -1, 1, 0)
    gens = set()
    gens.add(S)
    for k in range(1, min(k_unip + 1, p)):
        g = canon(1, k, 0, 1)
        gens.add(g)
        gens.add(inv(g))
    if include_diag:
        for a in (2, 3):
            if a % p != 0:
                ai = pow(a, p - 2, p)
                g = canon(a, 0, 0, ai)
                if g != ident:
                    gens.add(g)
                    gens.add(inv(g))
    gw = [(g, 1.0) for g in gens]
    return vct.build_cayley_from_generators(mul, inv, ident, gw)


def psl2_coset(p: int, sub_type: str = "unip"):
    def canon(a, b, c, d):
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

    elems, idx, _, _, _, _ = vct.psl2_group(p, "std")
    if sub_type == "unip":
        H = [canon(1, k, 0, 1) for k in range(p)]
    elif sub_type == "torus":
        H = []
        seen = set()
        for a in range(1, p):
            g = canon(a, 0, 0, pow(a, p - 2, p))
            if g not in seen:
                seen.add(g)
                H.append(g)
    else:
        raise ValueError(sub_type)

    coset_id: Dict[int, int] = {}
    cosets = []
    for i, g in enumerate(elems):
        if i not in coset_id:
            cid = len(cosets)
            orb = [idx[mul(g, h)] for h in H]
            for m in orb:
                coset_id[m] = cid
            cosets.append(orb)
    nc = len(cosets)

    S_inv = canon(0, -1, 1, 0)
    T = canon(1, 1, 0, 1)
    U_el = canon(1, 0, 1, 1)
    raw_gens = [T, inv(T), S_inv] if sub_type == "unip" else [T, inv(T), U_el, inv(U_el)]
    rows, cols, data = [], [], []
    for cid, orb in enumerate(cosets):
        g = elems[orb[0]]
        nbrs = set()
        for h in H:
            gh = mul(g, h)
            for s in raw_gens:
                dest = coset_id[idx[mul(gh, s)]]
                if dest != cid:
                    nbrs.add(dest)
        d = len(nbrs)
        for dest in nbrs:
            rows.append(cid)
            cols.append(dest)
            data.append(1.0 / d)
    P = csr_matrix((data, (rows, cols)), shape=(nc, nc))
    diff = np.abs((P - P.T).toarray()).max()
    assert diff < 1e-12, f"Non-symmetric coset graph! diff={diff}"
    return P


def sl3_f3_parabolic_heavy():
    q = 3

    def mul(A, B):
        return tuple(
            tuple((A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]) % q for j in range(3))
            for i in range(3)
        )

    def inv(A):
        c00 = (A[1][1] * A[2][2] - A[1][2] * A[2][1]) % q
        c01 = (A[1][2] * A[2][0] - A[1][0] * A[2][2]) % q
        c02 = (A[1][0] * A[2][1] - A[1][1] * A[2][0]) % q
        c10 = (A[0][2] * A[2][1] - A[0][1] * A[2][2]) % q
        c11 = (A[0][0] * A[2][2] - A[0][2] * A[2][0]) % q
        c12 = (A[0][1] * A[2][0] - A[0][0] * A[2][1]) % q
        c20 = (A[0][1] * A[1][2] - A[0][2] * A[1][1]) % q
        c21 = (A[0][2] * A[1][0] - A[0][0] * A[1][2]) % q
        c22 = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % q
        return ((c00, c10, c20), (c01, c11, c21), (c02, c12, c22))

    I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    E12 = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
    E13 = ((1, 0, 1), (0, 1, 0), (0, 0, 1))
    E23 = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
    E32 = ((1, 0, 0), (0, 1, 0), (0, 1, 1))
    D1 = ((2, 0, 0), (0, 2, 0), (0, 0, 1))
    E21 = ((1, 0, 0), (1, 1, 0), (0, 0, 1))
    gens = set()
    for g in (E12, E13, E23, E32, D1, E21):
        gens.add(g)
        gens.add(inv(g))
    return vct.build_cayley_from_generators(mul, inv, I, [(g, 1.0) for g in gens])


def margulis_fp(p: int, mode: str = "balanced"):
    def mmul(A, B):
        return (
            (A[0] * B[0] + A[1] * B[2]) % p,
            (A[0] * B[1] + A[1] * B[3]) % p,
            (A[2] * B[0] + A[3] * B[2]) % p,
            (A[2] * B[1] + A[3] * B[3]) % p,
        )

    def minv(A):
        return (A[3] % p, (-A[1]) % p, (-A[2]) % p, A[0] % p)

    def mvec(A, v):
        return ((A[0] * v[0] + A[1] * v[1]) % p, (A[2] * v[0] + A[3] * v[1]) % p)

    def mul(x, y):
        (A, u), (B, v) = x, y
        Av = mvec(A, v)
        return (mmul(A, B), ((u[0] + Av[0]) % p, (u[1] + Av[1]) % p))

    def inv(x):
        A, u = x
        Ai = minv(A)
        Aiu = mvec(Ai, u)
        return (Ai, ((-Aiu[0]) % p, (-Aiu[1]) % p))

    I2 = (1, 0, 0, 1)
    z2 = (0, 0)
    T = ((1, 1, 0, 1), z2)
    U = ((1, 0, 1, 1), z2)
    S = ((0, (-1) % p, 1, 0), z2)
    v1 = (I2, (1, 0))
    v2 = (I2, (0, 1))
    v3 = (I2, (1, 1))
    v4 = (I2, (1, 2 % p))
    if mode == "balanced":
        raw = [T, U, v1]
    elif mode == "fiber_heavy":
        raw = [T, S, v1, v2, v3, v4]
    elif mode == "base_heavy":
        T2 = ((1, 2 % p, 0, 1), z2)
        U2 = ((1, 0, 2 % p, 1), z2)
        raw = [T, U, T2, U2, S, v1]
    else:
        raise ValueError(mode)
    gens = set()
    for g in raw:
        gens.add(g)
        gens.add(inv(g))
    return vct.build_cayley_from_generators(mul, inv, (I2, z2), [(g, 1.0) for g in gens])


def sn_subgroup_heavy(n: int):
    def comp(p, q):
        return tuple(p[q[i]] for i in range(n))

    def pinv(p):
        out = [0] * n
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    idn = tuple(range(n))

    def swap(i, j):
        lst = list(range(n))
        lst[i], lst[j] = lst[j], lst[i]
        return tuple(lst)

    def cyc(k):
        lst = list(range(n))
        lst[:k] = lst[1:k] + [lst[0]]
        return tuple(lst)

    raw = [swap(0, 1), swap(1, 2), swap(2, 3), cyc(n - 1), swap(0, n - 1)]
    gens = set()
    for g in raw:
        gens.add(g)
        gens.add(pinv(g))
    return vct.build_cayley_from_generators(comp, pinv, idn, [(g, 1.0) for g in gens])


def main():
    print("=" * 105)
    print("EXP 2: Track B — Aggressive Exotic Vertex-Transitive Expander Counterexample Search")
    print("=" * 105)
    print(
        f"{'Graph':30s} {'N':>5s} {'deg':>3s} {'gap':>6s} {'t75':>6s} {'t50':>6s} {'t25':>6s} "
        f"{'25/75':>5s} {'V/log2':>7s} {'L1/log':>6s} {'bimod':>5s}"
    )

    for p in (7, 11, 13, 17):
        _, _, _, P, _, _ = psl2_borel_heavy(p, k_unip=4, include_diag=True)
        analyze_graph(f"PSL2({p}) Borel-heavy", P)

    for p in (11, 13, 17, 19):
        P_u = psl2_coset(p, "unip")
        analyze_graph(f"PSL2({p})/U (non-Cayley)", P_u)
    for p in (11, 13, 17):
        P_t = psl2_coset(p, "torus")
        analyze_graph(f"PSL2({p})/T (non-Cayley)", P_t)

    _, _, _, P_sl3, _, _ = sl3_f3_parabolic_heavy()
    analyze_graph("SL_3(F_3) parabolic-heavy", P_sl3)

    for p in (3, 5):
        for mode in ("balanced", "fiber_heavy", "base_heavy"):
            _, _, _, P_m, _, _ = margulis_fp(p, mode)
            analyze_graph(f"Margulis F_{p}^2⋊SL2 {mode}", P_m)

    for n in (6, 7):
        _, _, _, P_sn, _, _ = sn_subgroup_heavy(n)
        analyze_graph(f"S_{n} S_{n-1}-heavy", P_sn)


if __name__ == "__main__":
    main()
