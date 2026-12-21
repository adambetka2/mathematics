#!/usr/bin/env python3
"""One-loop coefficient of the optimal Dual-Thomson flux on the flat 4D SU(2) block.

Independent of ymcore and of the code behind
ym/data/curved-hodge-dual-thomson-thermo-limit.txt: only the definition is shared.

Definition.  Fine links U_e in S^3 on an L^4 torus (L = 2 Lc), coarse links V = 1,
    S = sum_p (1 - tr U_p / 2) + lam * sum_ec (1 - tr (V^-1 U U') / 2),   weight exp(-beta S),
and all coarse links of one direction move together: V -> V exp(s e_3).  With
g = beta lam sum_ec Im_3(U U'),  Lgen = beta grad S . grad - Laplacian,  Lgen u = g - E g,
    theta(beta) = <g, u> / Lc^4 = E |grad u|^2 / Lc^4 = 4 + c / beta + O(beta^-2).
|grad u|^2 is the energy of the *best possible* flux, so c is the number that must beat
-44 log 2 / (3 pi^2) = -1.0300 (one-loop asymptotic freedom).

Derivation of c.  Write U_e = exp A_e, u = u0 + u1/beta, u0 = w.A + A M A / 2 + K AAA / 6.
grad S . grad u0 = h order by order gives, with H the Hessian of S at U = 1,
    H w = h1,   H M + M H = h2 - S3(w),   (l_i + l_j + l_k) K_ijk = R_ijk   (eigenbasis of H),
    R = third derivative of  h3 - grad S3 . M A - grad S4 . w - (H A).G2(A) w,
G2(A) = (|A|^2 - A A^T)/3 the second-order inverse metric of S^3, and
grad S . grad u1 = Laplacian u0 gives H v = tr K - (4/3) w.  The mean of |grad u|^2 is then
    c = tr(M C M^T) + R(q, C) + 2 R(q2, P) - (8/3) w.q + sum_e (|w_e|^2 tr C_ee - w_e C_ee w_e)/3,
C = H^-1 on horizontal fields, q = C w, q2 = C^2 w, P = projection on residual gauge
directions.  K drops out because 1/(l_i l_j) = (1/l_j + 2/l_i)/(l_i + 2 l_j).
The vertical-vertical block of M is fixed by gauge invariance of u0, not by the equation.

Constant commuting background V_mu = exp(a e_3) (--toron a, all four directions).  A gauge
transformation turns it into V = 1 with twisted periodicity, so only the two colours that do not
commute with e_3 change, and their momenta shift by 2a.  The motion xi stays along e_3.

Run:  python3 ym/experiments/hodge_one_loop.py [--lam 12] [--L 4 6 8 16]
"""
import argparse
import itertools
import math
import time

import numpy as np

AF = 44 * math.log(2) / (3 * math.pi ** 2)
SITES = list(itertools.product((0, 1), repeat=4))
LINK = {(s, m): 4 * i + m for i, s in enumerate(SITES) for m in range(4)}


def link(x, m):
    """(cell offset, index 0..63) of the link leaving site x in direction m."""
    return tuple(c // 2 for c in x), LINK[tuple(c % 2 for c in x), m]


def shift(x, m):
    return tuple(c + (i == m) for i, c in enumerate(x))


def loops(lam):
    """Per coarse cell: 96 plaquettes, then 4 pinned straight pairs."""
    out = []
    for x in SITES:
        for m in range(4):
            for n in range(m + 1, 4):
                out.append(([link(x, m), link(shift(x, m), n), link(shift(x, n), m), link(x, n)],
                            (1, 1, -1, -1), 1.0, -1))
    o = (0, 0, 0, 0)
    for m in range(4):
        out.append(([link(o, m), link(shift(o, m), m)], (1, 1), lam, m))
    return out


def qmul(a, b):
    return np.concatenate([[a[0] * b[0] - a[1:] @ b[1:]],
                           a[0] * b[1:] + b[0] * a[1:] + np.cross(a[1:], b[1:])])


def taylor(signs):
    """Derivatives at 0, orders 1..4, of the ordered product of exp(s_i A_i)."""
    d = 3 * len(signs)
    e = np.zeros((d, 4))
    for i, s in enumerate(signs):
        for a in range(3):
            e[3 * i + a, 1 + a] = s
    T = {}
    for n in range(1, 5):
        t = np.zeros((4,) + (d,) * n)
        for idx in itertools.product(range(d), repeat=n):
            q = np.array([1.0, 0, 0, 0])
            for i in range(len(signs)):
                g = [x for x in idx if x // 3 == i]
                if not g:
                    continue
                acc = np.zeros(4)
                for perm in itertools.permutations(g):
                    p = np.array([1.0, 0, 0, 0])
                    for y in perm:
                        p = qmul(p, e[y])
                    acc += p
                q = qmul(q, acc / math.factorial(len(g)))
            t[(slice(None),) + idx] = q
        T[n] = t
    return T


def bloch(entries, ks, shape):
    """entries: (offset_i, i, offset_j, j, value) -> matrices sum value e^{ik(o_j - o_i)}."""
    out = np.zeros((len(ks),) + shape, complex)
    acc = {}
    for oi, i, oj, j, v in entries:
        key = tuple(b - a for a, b in zip(oi, oj)), i, j
        acc[key] = acc.get(key, 0.0) + v
    by = {}
    for (o, i, j), v in acc.items():
        if v:
            by.setdefault(o, []).append((i, j, v))
    for o, lst in by.items():
        m = np.zeros(shape)
        for i, j, v in lst:
            m[i, j] += v
        out += np.exp(1j * ks @ np.array(o, float))[:, None, None] * m
    return out


def momenta(Lc, mu):
    """Coarse momenta up to the lattice symmetries that preserve direction mu
    (reflections, permutations of the other three axes), with multiplicities."""
    mult = [1 if (2 * n) % Lc == 0 else 2 for n in range(Lc // 2 + 1)]
    ks, wt = [], []
    for a in range(Lc // 2 + 1):
        for b in itertools.combinations_with_replacement(range(Lc // 2 + 1), 3):
            k = list(b)
            k.insert(mu, a)
            ks.append(k)
            wt.append(math.prod(mult[n] for n in k) * len(set(itertools.permutations(b))))
    return 2 * math.pi / Lc * np.array(ks, float), np.array(wt, float) / Lc ** 4


def coefficient(L, lam, mu=0, full=False, chunk=1500, toron=0.0):
    """c is an average over coarse momenta, so it can be summed in chunks."""
    Lc = L // 2
    if full or toron:
        ks = 2 * math.pi / Lc * np.array(list(itertools.product(range(Lc), repeat=4)), float)
        pr = np.full(len(ks), 1.0 / len(ks))
    else:
        ks, pr = momenta(Lc, mu)
    assert abs(pr.sum() - 1) < 1e-12
    c, lmin = 0.0, np.inf
    for i in range(0, len(ks), chunk):
        w2, dc, lm = _part(np.vstack([np.zeros(4), ks[i:i + chunk]]),
                           np.concatenate([[0.0], pr[i:i + chunk]]), lam, mu, toron)
        c, lmin = c + dc, min(lmin, lm)
    return w2, c, lmin


def _part(ks, pr, lam, mu, toron=0.0):
    """Contribution of momenta ks with weights pr; ks[0] = 0 carries weight 0."""
    LP = loops(lam)
    TT = {s: taylor(s) for s in {l[1] for l in LP}}

    # colour-diagonal Hessian, and w at zero momentum
    ent = []
    h1 = np.zeros(64)
    for lk, sg, wt, m in LP:
        T2 = TT[sg][2][0]
        for i, (oi, a) in enumerate(lk):
            for j, (oj, b) in enumerate(lk):
                ent.append((oi, a, oj, b, -wt * T2[3 * i, 3 * j]))
            if m == mu:
                h1[a] += wt * TT[sg][1][3, 3 * i + 2]
    entH = ent
    ks_n = ks
    H = bloch(ent, ks, (64, 64))

    # residual gauge directions: the 15 sites of a cell that are not coarse corners
    ent = []
    col = {s: i - 1 for i, s in enumerate(SITES)}
    ends = []
    for s in SITES:
        for m in range(4):
            y = shift(s, m)
            tail = (0, 0, 0, 0), s
            head = tuple(c // 2 for c in y), tuple(c % 2 for c in y)
            ends.append((LINK[s, m], tail, head))
            for (o, st), v in ((tail, 1.0), (head, -1.0)):
                if col[st] >= 0:
                    ent.append(((0, 0, 0, 0), LINK[s, m], o, col[st], v))
    entD = ent
    D = bloch(ent, ks, (64, 15))
    Dh = D.conj().swapaxes(1, 2)
    Gm = np.linalg.inv(Dh @ D)
    P = D @ Gm @ Dh
    assert np.abs(H @ D).max() < 1e-11
    big = 100 * (10 + lam)  # lifts residual gauge modes clear of the physical spectrum
    ev, Q = np.linalg.eigh(H + big * P)
    ver = ev > 0.9 * big
    assert (ver.sum(1) == 15).all()
    lmin = np.where(ver, np.inf, ev).min()
    iv = np.where(ver, 0, 1 / np.where(ver, 1, ev))
    Qh = Q.conj().swapaxes(1, 2)
    C = (Q * iv[:, None, :]) @ Qh
    C0 = C[0].real
    w = C0 @ h1
    q = C0 @ w
    q2 = C0 @ q
    assert np.abs(H[0].real @ w - h1).max() < 1e-10

    # charged colours: same matrices at shifted momentum (first row stays k = 0, weight 0)
    C_n, P_n, H_n = C, P, H
    if toron:
        ks = ks + 2 * toron
        ks[0] = 0
        H = bloch(entH, ks, (64, 64))
        D = bloch(entD, ks, (64, 15))
        Dh = D.conj().swapaxes(1, 2)
        Gm = np.linalg.inv(Dh @ D)
        P = D @ Gm @ Dh
        ev, Q = np.linalg.eigh(H + big * P)
        ver = ev > 0.9 * big
        assert (ver.sum(1) == 15).all()
        iv = np.where(ver, 0, 1 / np.where(ver, 1, ev))
        Qh = Q.conj().swapaxes(1, 2)
        C = (Q * iv[:, None, :]) @ Qh

    # S3(x): third derivative with one leg x (colour 3, zero momentum); it maps
    # colour 1 to colour 2 antisymmetrically, so store the (1,2) block.
    def S3(x, src=0, sel=None):
        e3 = []
        for lk, sg, wt, m in LP:
            if sel is not None and m != sel:
                continue
            T3 = TT[sg][3][src]
            for i, (oi, a) in enumerate(lk):
                for j, (oj, b) in enumerate(lk):
                    v = sum(T3[3 * r + 2, 3 * i, 3 * j + 1] * x[c] for r, (_, c) in enumerate(lk))
                    if v:
                        e3.append((oi, a, oj, b, -wt * v))
        return bloch(e3, ks, (64, 64))

    e2 = []
    for lk, sg, wt, m in LP:
        if m == mu:
            T2 = TT[sg][2][3]
            for i, (oi, a) in enumerate(lk):
                for j, (oj, b) in enumerate(lk):
                    e2.append((oi, a, oj, b, wt * T2[3 * i, 3 * j + 1]))
    rhs = Qh @ (bloch(e2, ks, (64, 64)) - S3(w)) @ Q
    lamv = np.where(ver, 0, ev)
    den = lamv[:, :, None] + lamv[:, None, :]
    vv = ver[:, :, None] & ver[:, None, :]
    assert np.abs(rhs[vv]).max() < 1e-10
    X = Q @ np.where(vv, 0, rhs / np.where(vv, 1, den)) @ Qh
    eN = []
    eR = []
    for e, (ot, st), (oh, sh) in ends:
        if col[st] >= 0 and col[sh] >= 0:
            eN.append((ot, col[st], oh, col[sh], w[e]))
            eN.append((oh, col[sh], ot, col[st], -w[e]))
        for o, s in ((ot, st), (oh, sh)):
            if col[s] >= 0:
                eR.append((o, col[s], (0, 0, 0, 0), e, w[e]))
    X = X + D @ Gm @ bloch(eN, ks, (15, 15)) @ Gm @ Dh
    # gauge invariance of u0 at first order in A: a check on every sign above
    inv = Dh @ X + bloch(eR, ks, (15, 64))
    assert np.abs(inv).max() < 1e-9, np.abs(inv).max()

    def corr(Y, ks=ks):
        """position-space two-point function between links of one loop"""
        def f(oi, a, oj, b):
            d = np.array(oi, float) - np.array(oj, float)
            return float((pr * np.exp(1j * ks @ d) * Y[:, a, b]).sum().real)
        return f

    def R(x, Y, Yn):
        f = corr(Y)
        fn = corr(Yn, ks_n)
        HYf = corr(H @ Y)
        r = 0.0
        for lk, sg, wt, m in LP:
            n = len(lk)
            y = np.zeros((3 * n, 3 * n))
            for i, (oi, a) in enumerate(lk):
                for j, (oj, b) in enumerate(lk):
                    v = f(oi, a, oj, b)
                    y[3 * i:3 * i + 3, 3 * j:3 * j + 3] = np.diag([v, v, fn(oi, a, oj, b)])
            xl = np.zeros(3 * n)
            wl = np.zeros(3 * n)
            xl[2::3] = [x[a] for _, a in lk]
            wl[2::3] = [w[a] for _, a in lk]
            r += wt * np.einsum('ijkl,i,j,kl->', TT[sg][4][0], wl, xl, y)
            if m == mu:
                r += wt * np.einsum('ijk,i,jk->', TT[sg][3][3], xl, y)
        # -2 tr(S3(x) Y M) over the two colour blocks
        s3 = S3(x)
        XT = X.conj().swapaxes(1, 2)
        s3T = s3.conj().swapaxes(1, 2)
        r -= 2 * (pr @ (np.einsum('kij,kji->k', s3 @ Y, XT) + np.einsum('kij,kji->k', s3T @ Y, X))).real
        Hx = H_n[0].real @ x
        for e in range(64):
            z = (0, 0, 0, 0)
            Ye, HYe = f(z, e, z, e), HYf(z, e, z, e)
            t = 4 * Ye * Hx[e] * w[e] - 4 * HYe * x[e] * w[e]  # colours 1, 2 only
            r -= t / 3
        return r

    XT = X.conj().swapaxes(1, 2)
    mcm = (pr @ (np.einsum('kij,kji->k', X @ C, XT) + np.einsum('kij,kji->k', XT @ C, X))).real
    Cd = np.einsum('k,kii->i', pr, C).real
    c = mcm + R(q, C, C_n) + 2 * R(q2, P, P_n) - (8 / 3) * pr.sum() * (w @ q) + (2 / 3) * (w ** 2 @ Cd)
    return w @ w, c, lmin


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lam", type=float, nargs="+", default=[12.0])
    ap.add_argument("--L", type=int, nargs="+", default=[2, 4, 6, 8])
    ap.add_argument("--toron", type=float, nargs="+", default=[0.0], help="constant background")
    ap.add_argument("--full", action="store_true", help="sum every momentum, no symmetry")
    a = ap.parse_args()
    print(f"needed: c < {-AF:.6f}")
    for lam in a.lam:
        for L in a.L:
          for tor in a.toron:
            t = time.time()
            t0, c, lm = coefficient(L, lam, full=a.full, toron=tor)
            print(f"lam={lam:7.1f} L={L:3d} a={tor:.2f}  theta0={t0:.8f}  c={c:+.6f}  lmin={lm:.4f}  ({time.time() - t:.1f}s)", flush=True)
