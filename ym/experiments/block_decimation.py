#!/usr/bin/env -S uv run python

import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh
from scipy.special import iv

np.set_printoptions(precision=5, suppress=True)



def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qexp(v):
    n = np.linalg.norm(v)
    if n < 1e-12:
        return np.array([1.0 - 0.5*n*n, v[0], v[1], v[2]])
    return np.array([np.cos(n), *(np.sin(n) / n * v)])


def rand_su2(rng):
    x = rng.standard_normal(4)
    return x / np.linalg.norm(x)


def rand_u1(rng):
    th = rng.uniform(0, 2*np.pi)
    return np.array([np.cos(th), 0.0, 0.0, np.sin(th)])


def su2_rot_e3(th):
    return np.array([np.cos(th), 0.0, 0.0, np.sin(th)])



def build_star_geometry(d):
    dirs = [(mu, s) for mu in range(d) for s in (+1, -1)]
    edges = []
    for a in range(2 * d):
        for b in range(a + 1, 2 * d):
            if dirs[a][0] != dirs[b][0]:
                edges.append((a, b))
    return dirs, edges


def optimize_star_su2(d, edges, B_list, n_starts=36, rng=None):
    if rng is None:
        rng = np.random.default_rng(0)
    n_free = 2 * d - 1

    def unpack(x):
        us = np.zeros((2 * d, 4))
        us[0] = np.array([1.0, 0.0, 0.0, 0.0])
        for k in range(n_free):
            v = x[4*k:4*(k+1)]
            n = np.linalg.norm(v)
            us[k + 1] = v / n if n > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
        return us

    def action_and_grad(x):
        us = np.zeros((2 * d, 4))
        norms = np.ones(2 * d)
        raw = np.zeros((2 * d, 4))
        us[0] = np.array([1.0, 0.0, 0.0, 0.0])
        raw[0] = us[0]
        pen = 0.0
        for k in range(n_free):
            v = x[4*k:4*(k+1)]
            raw[k + 1] = v
            n = np.linalg.norm(v)
            norms[k + 1] = n
            us[k + 1] = v / n
            pen += 0.25 * (n*n - 1.0)**2

        S = 0.0
        g_u = np.zeros((2 * d, 4))
        for idx, (a, b) in enumerate(edges):
            B = B_list[idx]
            uB = qmul(us[a], B)
            S += 1.0 - np.dot(uB, us[b])
            g_u[b] -= uB
            g_u[a] -= qmul(us[b], qinv(B))

        grad = np.zeros(4 * n_free)
        for k in range(n_free):
            u = us[k + 1]
            gu = g_u[k + 1]
            gt = (gu - np.dot(gu, u) * u) / norms[k + 1]
            grad[4*k:4*(k+1)] = gt + (norms[k + 1]**2 - 1.0) * raw[k + 1]
        return S + pen, grad

    def exact_action(us):
        S = 0.0
        for idx, (a, b) in enumerate(edges):
            S += 1.0 - np.dot(qmul(us[a], B_list[idx]), us[b])
        return S

    def riemannian_hessian_eigs(us):
        dim = 3 * n_free
        eps = 1e-5

        def eval_xi(xi):
            u2 = us.copy()
            for k in range(n_free):
                u2[k + 1] = qmul(qexp(xi[3*k:3*(k+1)]), us[k + 1])
            return exact_action(u2)

        def grad_xi(xi):
            u2 = us.copy()
            for k in range(n_free):
                u2[k + 1] = qmul(qexp(xi[3*k:3*(k+1)]), us[k + 1])
            M = np.zeros((2 * d, 4))
            for idx, (a, b) in enumerate(edges):
                B = B_list[idx]
                M[b] += qmul(u2[a], B)
                M[a] += qmul(u2[b], qinv(B))
            g = np.zeros(dim)
            for k in range(n_free):
                p = qmul(u2[k + 1], qinv(M[k + 1]))
                g[3*k:3*(k+1)] = p[1:4]
            return g

        H = np.zeros((dim, dim))
        for j in range(dim):
            ej = np.zeros(dim); ej[j] = eps
            H[:, j] = (grad_xi(ej) - grad_xi(-ej)) / (2.0 * eps)
        H = 0.5 * (H + H.T)
        g0 = np.linalg.norm(grad_xi(np.zeros(dim)))
        return eigh(H, eigvals_only=True), g0

    minima = []
    for _ in range(n_starts):
        x0 = rng.standard_normal(4 * n_free)
        for k in range(n_free):
            x0[4*k:4*(k+1)] /= np.linalg.norm(x0[4*k:4*(k+1)])
        res = minimize(action_and_grad, x0, jac=True, method='L-BFGS-B',
                       options={'gtol': 1e-11, 'ftol': 1e-15, 'maxiter': 500})
        us = unpack(res.x)
        S = exact_action(us)
        evs, gnorm = riemannian_hessian_eigs(us)
        if gnorm < 1e-5 and evs[0] > -1e-4:
            is_new = True
            for (S_old, u_old, _) in minima:
                if abs(S - S_old) < 1e-5:
                    dist = np.max(np.linalg.norm(us - u_old, axis=1))
                    if dist < 1e-2:
                        is_new = False
                        break
            if is_new:
                minima.append((S, us, evs))

    minima.sort(key=lambda t: t[0])
    if not minima:
        return [], 0, 0.0, False
    S_min = minima[0][0]
    strictly_higher = [m for m in minima if m[0] > S_min + 1e-4]

    equal_mins = [m for m in minima if m[0] <= S_min + 1e-4]
    max_barrier_equal = 0.0
    if len(equal_mins) > 1:
        u0 = equal_mins[0][1]
        for (_, u1, evs1) in equal_mins[1:]:
            ts = np.linspace(0.0, 1.0, 17)[1:-1]
            peak = 0.0
            for t in ts:
                ub = (1.0 - t) * u0 + t * u1
                for k in range(n_free):
                    v = ub[k + 1]
                    nv = np.linalg.norm(v)
                    ub[k + 1] = v / nv if nv > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
                peak = max(peak, exact_action(ub) - S_min)
            max_barrier_equal = max(max_barrier_equal, peak)

    has_metastable = (len(strictly_higher) > 0)
    return minima, len(strictly_higher), max_barrier_equal, has_metastable


def optimize_star_u1(d, edges, phi_B_list, n_starts=36, rng=None):
    if rng is None:
        rng = np.random.default_rng(0)
    n_free = 2 * d - 1

    def action_and_grad(th):
        full = np.zeros(2 * d)
        full[1:] = th
        S = 0.0
        g = np.zeros(2 * d)
        for idx, (a, b) in enumerate(edges):
            ang = full[a] + phi_B_list[idx] - full[b]
            S += 1.0 - np.cos(ang)
            s = np.sin(ang)
            g[a] += s
            g[b] -= s
        return S, g[1:]

    def hess_eigs(th):
        full = np.zeros(2 * d); full[1:] = th
        H = np.zeros((2 * d, 2 * d))
        for idx, (a, b) in enumerate(edges):
            c = np.cos(full[a] + phi_B_list[idx] - full[b])
            H[a, a] += c; H[b, b] += c; H[a, b] -= c; H[b, a] -= c
        return eigh(H[1:, 1:], eigvals_only=True)

    minima = []
    for _ in range(n_starts):
        th0 = rng.uniform(-np.pi, np.pi, size=n_free)
        res = minimize(action_and_grad, th0, jac=True, method='L-BFGS-B',
                       options={'gtol': 1e-11, 'ftol': 1e-15})
        th = (res.x + np.pi) % (2 * np.pi) - np.pi
        S, g = action_and_grad(th)
        evs = hess_eigs(th)
        if np.linalg.norm(g) < 1e-6 and evs[0] > -1e-5:
            is_new = True
            for (S_old, th_old, _) in minima:
                diff = np.abs(((th - th_old + np.pi) % (2 * np.pi)) - np.pi)
                if np.max(diff) < 1e-2:
                    is_new = False
                    break
            if is_new:
                minima.append((S, th, evs))
    minima.sort(key=lambda t: t[0])
    S_min = minima[0][0]
    strictly_higher = [m for m in minima if m[0] > S_min + 1e-4]
    n_global = sum(1 for m in minima if m[0] <= S_min + 1e-4)
    return minima, len(strictly_higher), n_global


print("=" * 84)
print("PART A: GATE TEST FOR #3 — METASTABILITY OF PINNED 2^d GAUGE BLOCKS: SU(2) vs U(1)")
print("=" * 84)

rng = np.random.default_rng(2026)

for d in [2, 3, 4]:
    dirs, edges = build_star_geometry(d)
    print(f"\n--- Literal {d}D 2^{d} Block Interior Star ({2*d-1} gauge-fixed links, {len(edges)} interior plaquettes) ---")

    u1_meta_count = 0
    u1_disconn_global = 0
    for trial in range(15):
        phi_B = np.full(len(edges), np.pi) if trial == 0 else rng.uniform(-np.pi, np.pi, size=len(edges))
        mins, n_hi, n_glob = optimize_star_u1(d, edges, phi_B, n_starts=32, rng=rng)
        if n_hi > 0:
            u1_meta_count += 1
        if n_glob > 1:
            u1_disconn_global += 1
    print(f"  U(1)  (15 boundaries incl. antipodal): metastable local mins in {u1_meta_count}/15, "
          f"disconnected global mins in {u1_disconn_global}/15")

    su2_meta_count = 0
    su2_meta_examples = []
    su2_max_eq_barrier = 0.0
    for trial in range(15):
        if trial == 0:
            B_list = [np.array([-1.0, 0.0, 0.0, 0.0]) for _ in edges]
            label = "all-antipodal"
        elif trial == 1:
            B_list = [np.array([rng.choice([-1.0, 1.0]), 0.0, 0.0, 0.0]) for _ in edges]
            label = "Z2-random-signs"
        elif trial == 2:
            B_list = [rand_u1(rng) for _ in edges]
            label = "U(1)-embedded"
        else:
            B_list = [rand_su2(rng) for _ in edges]
            label = f"Haar-SU(2)-#{trial}"
        mins, n_hi, eq_bar, has_meta = optimize_star_su2(d, edges, B_list, n_starts=30, rng=rng)
        if has_meta:
            su2_meta_count += 1
            if len(su2_meta_examples) < 3:
                su2_meta_examples.append((label, mins[0][0], mins[1][0], mins[1][2][:3]))
        su2_max_eq_barrier = max(su2_max_eq_barrier, eq_bar)

    print(f"  SU(2) (15 boundaries incl. antipodal/Z2/U1/Haar): metastable local mins in {su2_meta_count}/15, "
          f"max equal-min path barrier = {su2_max_eq_barrier:.4f}")
    for (lbl, s0, s1, evs1) in su2_meta_examples:
        print(f"    [METASTABLE DETECTED in {d}D SU(2)!!] {lbl}: S_min={s0:.5f}, S_meta={s1:.5f} "
              f"(Delta S = {s1-s0:+.5f}), lowest Hessian eigs at meta = {evs1}")


print("\n" + "=" * 84)
print("PART B: GATE TEST FOR #2 — ITO-SEILER-TOMBOULIS 4D SU(2) DECIMATION INTERPOLATION")
print("=" * 84)


def su2_char_ratios(beta, Jmax=40):
    n = np.arange(Jmax + 1)
    from scipy.special import ive
    vals = ive(n + 1, beta)
    return vals / vals[0]


def mk_step_su2(a_in, r, b2=4):
    Q = 160
    th = (np.arange(Q) + 0.5) * np.pi / Q
    dth = np.pi / Q
    n = np.arange(len(a_in))
    s = np.sin(th)
    U = np.sin(np.outer(n + 1, th)) / s[None, :]
    w = (2.0 / np.pi) * (s ** 2) * dth
    F = ((n + 1) * a_in) @ U
    F_max = np.max(F)
    Fr = (np.maximum(F, 1e-300) / F_max) ** r
    c_new = (U @ (Fr * w)) / (n + 1.0)
    a_mid = c_new / c_new[0]
    a_new = np.clip(a_mid, -1.0, 1.0) ** b2
    return a_new


print("\n[2B-1] Exact 4D SU(2) MK RG Flow (b=2, b^2=4) vs Bond-Moving Exponent r in [3.5, 4.5]:")
print("       (Notice: naive 4D MK has r = b^{d-2} = 4.000! Does r > 4.000 have a DECONFINED fixed point?!)")
for r in [3.8, 3.95, 4.0, 4.02, 4.05, 4.10, 4.20]:
    a = su2_char_ratios(6.0, Jmax=50)
    a0 = a[1]
    for step in range(40):
        a = mk_step_su2(a, r=r, b2=4)
    beff = 1.5 / max(1.0 - a[1], 1e-12)
    status = "CONFINING (flows -> 0!)" if a[1] < 0.05 else f"DECONFINED / FROZEN (a1={a[1]:.5f}, beta_eff~{beff:.1f}!!)"
    print(f"  r = {r:.2f} | start beta=6.0 (a1={a0:.5f}) -> after 40 steps: a1 = {a[1]:.6f} | {status}")

print("\n[2B-2] Check beta-shift Delta(beta_eff) per step at large beta=10.0 as a function of r near 4.0:")
for r in [3.98, 4.00, 4.01, 4.02, 4.05]:
    a = su2_char_ratios(10.0, Jmax=60)
    def inv_a1(target):
        b = 1.5 / max(1.0 - target, 1e-9)
        for _ in range(12):
            f = iv(2, b) / iv(1, b) - target
            df = (iv(2, b + 1e-5)/iv(1, b + 1e-5) - iv(2, b - 1e-5)/iv(1, b - 1e-5)) / 2e-5
            b -= f / df
        return b
    b0 = inv_a1(a[1])
    a1 = mk_step_su2(a, r=r, b2=4)
    b1 = inv_a1(a1[1])
    print(f"  r = {r:.2f} | beta_0 = {b0:.4f} -> beta_1 = {b1:.4f} | Delta(beta) = {b1 - b0:+.4f} "
          f"({'ASYMPTOTICALLY FREE' if b1 < b0 else 'DECONFINES (WRONG SIGN!!)'})")

print("\nGATE TESTS COMPLETE.")
