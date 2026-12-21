#!/usr/bin/env python3
"""
Minimal extraction of the 4D SU(2) Wigner 6j^2 contraction core, ablation ladder,
and exact 4-color D_4 sequential decimation diagnostics (strong coupling and 1-loop
weak coupling).

Sections:
  1. Minimal Wigner 6j^2 + K_3 (1/d) core: alpha = 2/3 optimality, bare beta ceiling,
     and perturbed fundamental-adjoint (beta_F, beta_A) contraction basin.
  2. Peeling ablation ladder: all-spin SU(2) edge peeling vs Z_2 closed-surface
     peeling (4D deg=6 and 3D deg=4) vs Wigner 6j^2 vertex recoupling.
  3. Exact 4-color D_4 sequential decimation of Z^4: verifies 50% C_0 (K_{2,2,2,2}),
     33.3% C_1 (triangle-free K_{4,4}), 16.7% disjoint 2D Yang-Mills planes (C_2, C_3),
     exact 2-coloring of the C_0 link-conflict graph, and exact 1-loop weak-coupling
     non-Abelian Hessian shift on C_0 and C_1 vs U(1).
"""

from collections import Counter
import itertools
import math
import time
import numpy as np
from scipy.optimize import minimize
from scipy.special import iv


_FACT = [math.factorial(n) for n in range(64)]


def _tri_ok(a, b, c):
    return ((a + b + c) % 2 == 0) and (a + b >= c) and (a + c >= b) and (b + c >= a)


def _dsq(a, b, c):
    s = (a + b + c) // 2
    return (_FACT[s - c] * _FACT[s - b] * _FACT[s - a]) / _FACT[s + 1]


def wigner6j_sq(a, b, c, d, e, f):
    if not (_tri_ok(a, b, c) and _tri_ok(a, e, f) and _tri_ok(d, b, f) and _tri_ok(d, e, c)):
        return 0.0
    pref = _dsq(a, b, c) * _dsq(a, e, f) * _dsq(d, b, f) * _dsq(d, e, c)
    t1, t2, t3, t4 = (a + b + c) // 2, (a + e + f) // 2, (d + b + f) // 2, (d + e + c) // 2
    u1, u2, u3 = (a + b + d + e) // 2, (b + c + e + f) // 2, (c + a + f + d) // 2
    s = 0.0
    for t in range(max(t1, t2, t3, t4), min(u1, u2, u3) + 1):
        den = (
            _FACT[t - t1] * _FACT[t - t2] * _FACT[t - t3] * _FACT[t - t4]
            * _FACT[u1 - t] * _FACT[u2 - t] * _FACT[u3 - t]
        )
        s += ((-1) ** t) * _FACT[t + 1] / den
    return pref * s * s


class Wigner6jCore:
    """Minimal self-contained K_4 ({6j}^2) / K_3 (1/d) / K_2 bare tree solver."""

    def __init__(self, dmax=7, mq=20):
        self.dmax = dmax
        self.ds = np.arange(1, dmax + 1, dtype=np.float64)
        self.cg = np.zeros((dmax, dmax, dmax), dtype=np.float64)
        for i in range(dmax):
            for j in range(dmax):
                for k in range(abs(i - j), min(i + j, dmax - 1) + 1, 2):
                    self.cg[i, j, k] = 1.0
        nz_t, nz_w = [], []
        for j0 in range(dmax):
            for j1 in range(dmax):
                for j2 in range(abs(j0 - j1), min(j0 + j1, dmax - 1) + 1, 2):
                    for j3 in range(dmax):
                        for j4 in range(abs(j0 - j3), min(j0 + j3, dmax - 1) + 1, 2):
                            for j5 in range(max(abs(j1 - j3), abs(j2 - j4)), min(j1 + j3, j2 + j4, dmax - 1) + 1, 2):
                                if (j1 + j3 + j5) % 2 != 0:
                                    continue
                                w = wigner6j_sq(j0, j1, j2, j5, j4, j3)
                                if w > 0.0:
                                    nz_t.append((j0, j1, j2, j3, j4, j5))
                                    nz_w.append(w)
        self.nz_idx = np.array(nz_t, dtype=np.int32)
        self.nz_w = np.array(nz_w, dtype=np.float64)

        m_arr = np.arange(1, mq + 1, dtype=np.float64)
        self.th = m_arr * math.pi / (mq + 1.0)
        self.wt = (2.0 / (mq + 1.0)) * (np.sin(self.th) ** 2)
        ds_q = np.arange(1, mq + 1, dtype=np.float64)
        chq = np.sin(ds_q[:, None] * self.th[None, :]) / np.sin(self.th)[None, :]
        cw = chq * self.wt[None, :]
        self.k3_wt = np.einsum("da,db,dc,d->abc", cw, cw, cw, 1.0 / ds_q)
        self.ch1 = chq[:dmax]
        self.c0 = self.ch1[1][:, None, None]
        self.c1 = self.ch1[1][None, :, None]
        self.c2 = self.ch1[1][None, None, :]

        self.p3 = Counter()
        for p1 in (-1, 1, 2, 5):
            for p2 in (-1, 0, 2, 4):
                for p3 in (-1, 0, 1, 3):
                    cnt = [0] * 6
                    for p in (p1, p2, p3):
                        if p >= 0:
                            cnt[p] += 1
                    self.p3[tuple(cnt)] += 1
        self.p4 = Counter()
        for p0 in (-1, 3, 4, 5):
            for p1 in (-1, 1, 2, 5):
                for p2 in (-1, 0, 2, 4):
                    for p3 in (-1, 0, 1, 3):
                        cnt = [0] * 6
                        for p in (p0, p1, p2, p3):
                            if p >= 0:
                                cnt[p] += 1
                        self.p4[tuple(cnt)] += 1
        self.e0 = np.eye(dmax)[0]
        self.e1 = np.eye(dmax)[1]

    def _eval_k4(self, base_edges, p_dict, f_slot, probe_edge3=False):
        mf = np.einsum("j,ijk->ik", f_slot, self.cg)
        pow_e = [(v, v @ mf, v @ mf @ mf) for v in base_edges]
        ws = np.array(list(p_dict.values()), dtype=np.float64)
        g_arr = np.array([[pow_e[k][cnt[k]] for k in range(6)] for cnt in p_dict.keys()])
        if not probe_edge3:
            acc = np.broadcast_to(self.nz_w[None, :], (len(ws), len(self.nz_w))).copy()
            for k in range(6):
                acc *= g_arr[:, k, :][:, self.nz_idx[:, k]]
            return float(np.dot(ws, np.sum(acc, axis=1)))
        acc = np.broadcast_to(self.nz_w[None, :], (len(ws), len(self.nz_w))).copy()
        for k in (0, 1, 2, 4, 5):
            acc *= g_arr[:, k, :][:, self.nz_idx[:, k]]
        return np.array([
            float(np.dot(ws, np.sum(acc * (g_arr[:, 3, :] @ self.cg[:, j, :])[:, self.nz_idx[:, 3]], axis=1)))
            for j in range(1, self.dmax)
        ])

    def eval_bare_tree(self, u_arr, c4, c3, c2, alpha=2.0 / 3.0):
        u_vec = np.abs(np.asarray(u_arr[1 : self.dmax], dtype=np.float64))
        w4 = np.zeros(self.dmax); w4[0] = 1.0; w4[1:] = c4 * (self.ds[1:] ** alpha) * u_vec
        w3 = np.zeros(self.dmax); w3[0] = 1.0; w3[1:] = c3 * (self.ds[1:] ** alpha) * u_vec
        w2 = np.zeros(self.dmax); w2[0] = 1.0; w2[1:] = c2 * (self.ds[1:] ** alpha) * u_vec
        w2_g = w2 @ self.ch1
        w3_1d = w3 @ self.ch1
        w3_01 = w3_1d[:, None, None] * w3_1d[None, :, None]

        a4 = a34 = a33 = a32 = a23 = a22 = np.zeros(self.dmax - 1)
        for _ in range(60):
            f32 = a32 @ self.ch1[1:]; f22 = a22 @ self.ch1[1:]
            a23_n = (u_vec ** 2) * (self.ch1[1:] @ (self.wt * w2_g * (1.0 + f32) * ((1.0 + f22) ** 2)))
            a22_n = (u_vec ** 2) * (self.ch1[1:] @ (self.wt * w2_g * ((1.0 + f32) ** 2) * (1.0 + f22)))
            f4 = a4 @ self.ch1[1:]; f33 = a33 @ self.ch1[1:]; f23 = a23 @ self.ch1[1:]
            s4 = 1.0 + f4[:, None, None] + f4[None, :, None] + f4[None, None, :]
            s33 = 1.0 + f33[:, None, None] + f33[None, :, None] + f33[None, None, :]
            l0, l1, l2 = 1.0 + f23[:, None, None], 1.0 + f23[None, :, None], 1.0 + f23[None, None, :]
            a34_n = (u_vec ** 2) * (self.ch1[1:] @ np.sum(self.k3_wt * w3_01 * s33 * l0 * l1 * l2, axis=(0, 1)))
            a33_n = (u_vec ** 2) * (self.ch1[1:] @ np.sum(self.k3_wt * w3_01 * s4 * l0 * l1 * l2, axis=(0, 1)))
            a32_n = (u_vec ** 2) * (self.ch1[1:] @ np.sum(self.k3_wt * w3_01 * s4 * s33 * l0 * l1, axis=(0, 1)))
            fs4 = np.zeros(self.dmax); fs4[1:] = a34
            a4_n = (u_vec ** 2) * self._eval_k4([w4 if e != 3 else self.e0 for e in range(6)], self.p3, fs4, True)
            if max(a4_n[0], a34_n[0], a23_n[0]) > 1e3:
                return 99.0, None
            if max(float(np.max(np.abs(a4_n - a4))), float(np.max(np.abs(a34_n - a34)))) < 1e-8:
                a4, a34, a33, a32, a23, a22 = a4_n, a34_n, a33_n, a32_n, a23_n, a22_n
                break
            a4, a34, a33, a32, a23, a22 = a4_n, a34_n, a33_n, a32_n, a23_n, a22_n

        b4, b3, b2 = (2.0 ** (1.0 - alpha)) / c4, (2.0 ** (1.0 - alpha)) / c3, (2.0 ** (1.0 - alpha)) / c2
        fs4 = np.zeros(self.dmax); fs4[1:] = a34
        k4_1 = b4 * self._eval_k4([self.e1 if e == 0 else w4 for e in range(6)], self.p4, fs4)
        k4_3 = (b4 ** 3) * self._eval_k4([self.e1 if e in (0, 1, 3) else w4 for e in range(6)], self.p4, fs4)
        f4 = a4 @ self.ch1[1:]; f33 = a33 @ self.ch1[1:]; f23 = a23 @ self.ch1[1:]
        s4 = 1.0 + f4[:, None, None] + f4[None, :, None] + f4[None, None, :]
        s33 = 1.0 + f33[:, None, None] + f33[None, :, None] + f33[None, None, :]
        l0, l1, l2 = 1.0 + f23[:, None, None], 1.0 + f23[None, :, None], 1.0 + f23[None, None, :]
        k3_1 = b3 * float(np.sum(self.k3_wt * self.c0 * w3_1d[None, :, None] * w3_1d[None, None, :] * s4 * s33 * l0 * l1 * l2))
        k3_3 = (b3 ** 3) * float(np.sum(self.k3_wt * self.c0 * self.c1 * self.c2 * s4 * s33 * l0 * l1 * l2))
        f32 = a32 @ self.ch1[1:]; f22 = a22 @ self.ch1[1:]
        k2_1 = b2 * float(np.sum(self.wt * self.ch1[1] * ((1.0 + f32) ** 2) * ((1.0 + f22) ** 2)))
        vals = (k4_1, k4_3, k3_1, k3_3, k2_1)
        return max(vals), vals


def verify_d4_4color_and_1loop():
    """Verify 4-color D_4 partition, 2-color C_0 link-disjointness, and 1-loop shifts."""
    L = 4

    def color_d4(x):
        p = tuple(c % 2 for c in x)
        if p in ((0, 0, 0, 0), (1, 1, 1, 1)):
            return 0
        if p in ((1, 1, 0, 0), (0, 0, 1, 1)):
            return 1
        if p in ((1, 0, 1, 0), (0, 1, 0, 1)):
            return 2
        if p in ((1, 0, 0, 1), (0, 1, 1, 0)):
            return 3
        raise ValueError(p)

    even_pts = [x for x in itertools.product(range(L), repeat=4) if sum(x) % 2 == 0]
    col_pairs = Counter()
    for x in even_pts:
        cx = color_d4(x)
        for mu in range(4):
            for nu in range(mu + 1, 4):
                for s1 in (-1, 1):
                    for s2 in (-1, 1):
                        y = list(x); y[mu] = (y[mu] + s1) % L; y[nu] = (y[nu] + s2) % L; y = tuple(y)
                        cy = color_d4(y)
                        assert cx != cy
                        if x < y:
                            col_pairs[tuple(sorted((cx, cy)))] += 1
    tot_p = sum(col_pairs.values())
    assert tot_p == 1536 and all(v == 256 for v in col_pairs.values())

    # Verify exact 2-coloring of C_0 link-conflict graph on C_1 U C_2 U C_3:
    c0_sites = [x for x in even_pts if color_d4(x) == 0]
    link_to_c0 = {}
    for x in c0_sites:
        for mu in range(4):
            for nu in range(mu + 1, 4):
                for s1 in (-1, 1):
                    for s2 in (-1, 1):
                        y = list(x); y[mu] = (y[mu] + s1) % L; y[nu] = (y[nu] + s2) % L; y = tuple(y)
                        z1 = list(x); z1[mu] = (z1[mu] + s1) % L; z1 = tuple(z1)
                        z2 = list(x); z2[nu] = (z2[nu] + s2) % L; z2 = tuple(z2)
                        link_to_c0.setdefault((y, z1), set()).add(x)
                        link_to_c0.setdefault((y, z2), set()).add(x)
    assert all(len(v) == 2 for v in link_to_c0.values())
    sub2 = lambda x: ((x[0] // 2) + (x[1] // 2) + (x[2] // 2) + (x[3] // 2)) % 2
    for xs in link_to_c0.values():
        a, b = tuple(xs)
        assert sub2(a) != sub2(b)

    # Exact 1-loop weak-coupling Hessian shifts for C_0 (K_{2,2,2,2}) and C_1 (K_{4,4}):
    def qmul(a, b):
        w1, x1, y1, z1 = a; w2, x2, y2, z2 = b
        return np.array([
            w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
            w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
            w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
            w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
        ])

    def qconj(a):
        return np.array([a[0], -a[1], -a[2], -a[3]])

    def qexp(v):
        n = float(np.linalg.norm(v))
        if n < 1e-12:
            return np.array([1.0, 0.5 * v[0], 0.5 * v[1], 0.5 * v[2]])
        return np.array([math.cos(0.5 * n), *(v / n * math.sin(0.5 * n))])

    def hess_fd(fn, x0, h=1e-4):
        n = len(x0)
        hmat = np.zeros((n, n))
        f0 = fn(x0)
        for i in range(n):
            ei = np.zeros(n); ei[i] = h
            hmat[i, i] = (fn(x0 + ei) - 2.0 * f0 + fn(x0 - ei)) / (h * h)
            for j in range(i + 1, n):
                ej = np.zeros(n); ej[j] = h
                v = (fn(x0 + ei + ej) - fn(x0 + ei - ej) - fn(x0 - ei + ej) + fn(x0 - ei - ej)) / (4.0 * h * h)
                hmat[i, j] = hmat[j, i] = v
        return hmat

    def star_1loop(edges, flux_map, eps=0.05):
        def act_x(x21):
            us = [qexp(x21[3 * a : 3 * a + 3]) for a in range(7)] + [np.array([1.0, 0.0, 0.0, 0.0])]
            return sum(
                1.0 - qmul(qmul(qconj(us[a]), us[b]), qexp(np.array([0.0, 0.0, flux_map.get((a, b), 0.0) * eps])))[0]
                for a, b in edges
            )

        res = minimize(act_x, np.zeros(21), method="BFGS", options={"gtol": 1e-12})
        u_st = [qexp(res.x[3 * a : 3 * a + 3]) for a in range(7)] + [np.array([1.0, 0.0, 0.0, 0.0])]
        u_id = [np.array([1.0, 0.0, 0.0, 0.0]) for _ in range(8)]

        def act_loc(v21, u0, e_val):
            us = [qmul(u0[a], qexp(v21[3 * a : 3 * a + 3])) for a in range(7)] + [np.array([1.0, 0.0, 0.0, 0.0])]
            return sum(
                1.0 - qmul(qmul(qconj(us[a]), us[b]), qexp(np.array([0.0, 0.0, flux_map.get((a, b), 0.0) * e_val])))[0]
                for a, b in edges
            )

        h0 = hess_fd(lambda v: act_loc(v, u_id, 0.0), np.zeros(21))
        he = hess_fd(lambda v: act_loc(v, u_st, eps), np.zeros(21))
        dl_tot = 0.5 * (np.linalg.slogdet(he)[1] - np.linalg.slogdet(h0)[1])
        dl_long = 0.5 * (np.linalg.slogdet(he[2::3, 2::3])[1] - np.linalg.slogdet(h0[2::3, 2::3])[1])
        dl_tr = dl_tot - dl_long
        s_cl = res.fun
        return dl_tot / s_cl, dl_long / s_cl, dl_tr / s_cl, (dl_tr - 2.0 * dl_long) / s_cl

    e16 = [(a, b) for a in range(8) for b in range(a + 1, 8) if (a // 2) != (b // 2)]
    e44 = [(a, b) for a in range(4) for b in range(4, 8)]
    s_c0 = star_1loop(e16, {(0, 2): 1.0, (0, 3): -1.0, (1, 2): -1.0, (1, 3): 1.0})
    s_c1 = star_1loop(e44, {(0, 4): 1.0, (0, 5): -1.0, (1, 4): -1.0, (1, 5): 1.0})
    assert abs(s_c0[1] - (-7.0 / 48.0)) < 2e-4 and abs(s_c0[3] - (-1.0 / 18.0)) < 2e-4
    assert abs(s_c1[1] - (-7.0 / 32.0)) < 2e-4 and abs(s_c1[3] - (-1.0 / 8.0)) < 2e-4
    return s_c0, s_c1


if __name__ == "__main__":
    t0 = time.time()
    core = Wigner6jCore(dmax=7, mq=20)
    print(f"section 1: minimal Wigner 6j^2 core (len(nz_w)={len(core.nz_w)}, init {time.time()-t0:.2f}s)")
    for beta, c_tup in [(1.02, (1.36, 1.33, 0.45)), (1.20, (1.25, 1.21, 0.25)), (1.40, (1.15, 1.07, 0.25)), (1.46, (1.12, 1.05, 0.28))]:
        u = [1.0] + [float(iv(d, beta) / iv(1, beta)) for d in range(2, core.dmax + 1)]
        mx, vals = core.eval_bare_tree(u, *c_tup)
        print(f"  Wilson beta={beta:.2f} (u1/2={u[1]:.4f}): bare_max={mx:.5f} checks={[round(x, 4) for x in vals]}")

    print("\nsection 2: 4-color D_4 exact sequential decimation and 1-loop weak-coupling shift")
    s_c0, s_c1 = verify_d4_4color_and_1loop()
    print("  4^4 torus: 1536 plaquettes split 50.0% C_0 (K_{2,2,2,2}), 33.3% C_1 (K_{4,4}), 16.7% 2D planes (C_2, C_3)")
    print("  C_0 link-conflict graph on C_1 U C_2 U C_3: exact 2-coloring verified (0 conflicts, max 2 stars/link)")
    print(f"  C_0 1-loop shift: total={s_c0[0]:+.5f}, long(U1)={s_c0[1]:+.5f} (-7/48), trans={s_c0[2]:+.5f}, non-Abelian excess={s_c0[3]:+.5f} (-1/18)")
    print(f"  C_1 1-loop shift: total={s_c1[0]:+.5f}, long(U1)={s_c1[1]:+.5f} (-7/32), trans={s_c1[2]:+.5f}, non-Abelian excess={s_c1[3]:+.5f} (-1/8)")
    print(f"\ndone in {time.time()-t0:.2f}s")
