#!/usr/bin/env python3
import argparse
import itertools
import math
import time

import numpy as np

AF = 44 * math.log(2) / (3 * math.pi ** 2)
SITES = list(itertools.product((0, 1), repeat=4))
LINK = {(s, m): 4 * i + m for i, s in enumerate(SITES) for m in range(4)}


def link(x, m):
    return tuple(c // 2 for c in x), LINK[tuple(c % 2 for c in x), m]


def shift(x, m):
    return tuple(c + (i == m) for i, c in enumerate(x))


def loops(lam):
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
    LP = loops(lam)
    TT = {s: taylor(s) for s in {l[1] for l in LP}}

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
    big = 100 * (10 + lam)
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
    inv = Dh @ X + bloch(eR, ks, (15, 64))
    assert np.abs(inv).max() < 1e-9, np.abs(inv).max()

    def corr(Y, ks=ks):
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
        s3 = S3(x)
        XT = X.conj().swapaxes(1, 2)
        s3T = s3.conj().swapaxes(1, 2)
        r -= 2 * (pr @ (np.einsum('kij,kji->k', s3 @ Y, XT) + np.einsum('kij,kji->k', s3T @ Y, X))).real
        Hx = H_n[0].real @ x
        for e in range(64):
            z = (0, 0, 0, 0)
            Ye, HYe = f(z, e, z, e), HYf(z, e, z, e)
            t = 4 * Ye * Hx[e] * w[e] - 4 * HYe * x[e] * w[e]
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
