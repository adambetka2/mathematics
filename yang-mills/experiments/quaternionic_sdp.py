#!/usr/bin/env -S uv run python

import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh

np.set_printoptions(precision=6, suppress=True)


def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])


def qinv(a):
    return np.array([a[0], -a[1], -a[2], -a[3]])


def qleft_mat(q):
    a, b, c, d = q
    return np.array([
        [a, -b, -c, -d],
        [b,  a, -d,  c],
        [c,  d,  a, -b],
        [d, -c,  b,  a],
    ])


def qright_mat(q):
    a, b, c, d = q
    return np.array([
        [a, -b, -c, -d],
        [b,  a,  d, -c],
        [c, -d,  a,  b],
        [d,  c, -b,  a],
    ])


def rand_su2(rng):
    x = rng.standard_normal(4)
    return x / np.linalg.norm(x)


def rand_u1(rng):
    th = rng.uniform(0, 2 * np.pi)
    return np.array([np.cos(th), 0.0, 0.0, np.sin(th)])


def build_star_edges(d):
    dirs = [(mu, s) for mu in range(d) for s in (+1, -1)]
    return [(a, b) for a in range(2 * d) for b in range(a + 1, 2 * d) if dirs[a][0] != dirs[b][0]]


def build_cert_matrix(n, edges, B_list, us):
    C = np.zeros((4 * n, 4 * n))
    for idx, (a, b) in enumerate(edges):
        RB = qright_mat(B_list[idx])
        C[4*a:4*(a+1), 4*b:4*(b+1)] -= RB.T
        C[4*b:4*(b+1), 4*a:4*(a+1)] -= RB
    u_flat = us.reshape(-1)
    Cu = C @ u_flat
    M = C.copy()
    for a in range(n):
        ua = us[a]
        lam_a = np.dot(ua, Cu[4*a:4*(a+1)])
        M[4*a:4*(a+1), 4*a:4*(a+1)] -= lam_a * np.eye(4)
    return C, M


def riemannian_hess_from_M(n, M, us):
    P = np.zeros((4 * n, 3 * n))
    e = [np.array([0., 1., 0., 0.]), np.array([0., 0., 1., 0.]), np.array([0., 0., 0., 1.])]
    for a in range(n):
        for j in range(3):
            P[4*a:4*(a+1), 3*a + j] = qmul(e[j], us[a])
    H = P.T @ M @ P
    return 0.5 * (H + H.T)


def find_all_minima_and_cert(n, edges, B_list, n_starts=40, rng=None):
    if rng is None:
        rng = np.random.default_rng(0)
    C = np.zeros((4 * n, 4 * n))
    for idx, (a, b) in enumerate(edges):
        RB = qright_mat(B_list[idx])
        C[4*a:4*(a+1), 4*b:4*(b+1)] -= RB.T
        C[4*b:4*(b+1), 4*a:4*(a+1)] -= RB

    def obj_grad(x):
        V = x.reshape(n, 4)
        norms = np.linalg.norm(V, axis=1, keepdims=True)
        U = V / norms
        u_flat = U.reshape(-1)
        Cu = C @ u_flat
        val = len(edges) + 0.5 * np.dot(u_flat, Cu) + 0.25 * np.sum((norms[:, 0]**2 - 1.0)**2)
        GU = Cu.reshape(n, 4)
        dots = np.sum(GU * U, axis=1, keepdims=True)
        G = (GU - dots * U) / norms + (norms**2 - 1.0) * V
        return val, G.reshape(-1)

    minima = []
    for _ in range(n_starts):
        V0 = rng.standard_normal((n, 4))
        V0 /= np.linalg.norm(V0, axis=1, keepdims=True)
        res = minimize(obj_grad, V0.reshape(-1), jac=True, method='L-BFGS-B',
                       options={'gtol': 1e-11, 'ftol': 1e-15, 'maxiter': 500})
        U = res.x.reshape(n, 4)
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        q0 = qinv(U[0])
        U = np.array([qmul(q0, u) for u in U])
        u_flat = U.reshape(-1)
        S = len(edges) + 0.5 * np.dot(u_flat, C @ u_flat)
        _, M = build_cert_matrix(n, edges, B_list, U)
        Cu = C @ u_flat
        GU = Cu.reshape(n, 4)
        grad_tan = GU - np.sum(GU * U, axis=1, keepdims=True) * U
        if np.linalg.norm(grad_tan) > 1e-5:
            continue
        H = riemannian_hess_from_M(n, M, U)
        h_eigs = eigh(H, eigvals_only=True)
        if h_eigs[0] < -1e-4:
            continue
        m_eigs = eigh(M, eigvals_only=True)
        is_new = True
        for (S_old, U_old, _, _) in minima:
            if abs(S - S_old) < 1e-5 and np.max(np.linalg.norm(U - U_old, axis=1)) < 1e-2:
                is_new = False
                break
        if is_new:
            minima.append((S, U, h_eigs, m_eigs))
    minima.sort(key=lambda t: t[0])
    return minima


rng = np.random.default_rng(999)

print("=" * 84)
print("TEST 1: CHECKING QUATERNIONIC CERTIFICATE M(u) >= 0 ON 2D (n=4), 3D (n=6), 4D (n=8) STARS")
print("=" * 84)

for d in [2, 3, 4]:
    edges = build_star_edges(d)
    n = 2 * d
    n_spurious = 0
    n_neg_M = 0
    worst_M = 0.0
    multi_global_details = []
    for trial in range(50):
        if trial == 0:
            B_list = [np.array([-1., 0., 0., 0.]) for _ in edges]
            lbl = "all-antipodal"
        elif trial < 10:
            B_list = [np.array([rng.choice([-1., 1.]), 0., 0., 0.]) for _ in edges]
            lbl = f"Z2-{trial}"
        elif trial < 20:
            B_list = [rand_u1(rng) for _ in edges]
            lbl = f"U(1)-{trial}"
        else:
            B_list = [rand_su2(rng) for _ in edges]
            lbl = f"Haar-{trial}"
        mins = find_all_minima_and_cert(n, edges, B_list, n_starts=24, rng=rng)
        if not mins:
            continue
        S0 = mins[0][0]
        if any(m[0] > S0 + 1e-4 for m in mins):
            n_spurious += 1
            print(f"  [SPURIOUS MIN FOUND! d={d}, {lbl}] S0={S0:.6f}, S1={mins[-1][0]:.6f}, "
                  f"min_eig(M)={mins[-1][3][0]:+.6f}, min_eig(H)={mins[-1][2][0]:+.6f}")
        for (S, U, he, me) in mins:
            if me[0] < -1e-4:
                n_neg_M += 1
                worst_M = min(worst_M, me[0])
        if len(mins) > 1 and all(m[0] <= S0 + 1e-4 for m in mins) and len(multi_global_details) < 3:
            n_zero_H = int(np.sum(np.abs(mins[0][2]) < 1e-3)) - 3
            n_zero_M = int(np.sum(np.abs(mins[0][3]) < 1e-3))
            multi_global_details.append((lbl, len(mins), n_zero_H, n_zero_M, mins[0][3][:8]))
    print(f"d={d} (n={n}, |E|={len(edges)}, 50 adversarial trials): "
          f"spurious_mins={n_spurious}/50, neg_cert_M={n_neg_M}, worst_eig(M)={worst_M:+.2e}")
    for (lbl, cnt, zh, zm, me8) in multi_global_details:
        print(f"    Equal-action manifold example ({lbl}): {cnt} sampled pts, non-gauge zero modes in H = {zh}, "
              f"dim ker(M) = {zm}, lowest 8 eigs(M) = {me8}")


print("\n" + "=" * 84)
print("TEST 2: AGGRESSIVE COUNTEREXAMPLE SEARCH ON GENERAL GRAPHS (K_5, K_6, C_5, C_6, C_8, 3-regular)")
print("=" * 84)

def build_cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]

def build_complete(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]

for name, n, edges in [
    ("Cycle C_5 (N=5 pinned bridge!)", 5, build_cycle(5)),
    ("Cycle C_6 (N=6 pinned bridge!)", 6, build_cycle(6)),
    ("Cycle C_8 (N=8 pinned bridge!)", 8, build_cycle(8)),
    ("Complete K_5", 5, build_complete(5)),
    ("Complete K_6", 6, build_complete(6)),
    ("Complete K_8", 8, build_complete(8)),
]:
    n_spur = 0
    n_neg_M = 0
    for trial in range(40):
        if trial < 15:
            B_list = [rand_u1(rng) for _ in edges]
        else:
            B_list = [rand_su2(rng) for _ in edges]
        mins = find_all_minima_and_cert(n, edges, B_list, n_starts=24, rng=rng)
        if not mins:
            continue
        S0 = mins[0][0]
        if any(m[0] > S0 + 1e-4 for m in mins):
            n_spur += 1
        if any(m[3][0] < -1e-4 for m in mins):
            n_neg_M += 1
    print(f"  {name:34s} (40 trials): spurious_mins = {n_spur}/40, neg_cert_M = {n_neg_M}/40")


print("\n" + "=" * 84)
print("TEST 3: TRY TO CONSTRUCT A COUNTEREXAMPLE ON AN ARBITRARY 4D 2x2x2x2 SUBLATTICE (NON-BILINEAR PLAQUETTES!)")
print("=" * 84)

def test_cubic_2vertex_block(d=4, n_trials=25):
    x_dirs = [(0, -1)] + [(mu, s) for mu in range(1, d) for s in (+1, -1)]
    y_dirs = [(0, +1)] + [(mu, s) for mu in range(1, d) for s in (+1, -1)]
    n = len(x_dirs) + len(y_dirs)
    edges = []
    for i in range(len(x_dirs)):
        for j in range(i + 1, len(x_dirs)):
            if x_dirs[i][0] != x_dirs[j][0]:
                edges.append((i, j))
    off = len(x_dirs)
    for i in range(len(y_dirs)):
        for j in range(i + 1, len(y_dirs)):
            if y_dirs[i][0] != y_dirs[j][0]:
                edges.append((off + i, off + j))
    for k in range(1, len(x_dirs)):
        edges.append((k, off + k))
    n_spur, n_neg_M = 0, 0
    for trial in range(n_trials):
        B_list = [rand_u1(rng) if trial < 8 else rand_su2(rng) for _ in edges]
        mins = find_all_minima_and_cert(n, edges, B_list, n_starts=20, rng=rng)
        if not mins:
            continue
        S0 = mins[0][0]
        if any(m[0] > S0 + 1e-4 for m in mins):
            n_spur += 1
        if any(m[3][0] < -1e-4 for m in mins):
            n_neg_M += 1
    print(f"  4D 2-vertex interior block (n={n} links, |E|={len(edges)} plaquettes, {n_trials} trials): "
          f"spurious_mins = {n_spur}/{n_trials}, neg_cert_M = {n_neg_M}/{n_trials}")


test_cubic_2vertex_block(d=4, n_trials=20)


def test_periodic_torus_3d_2x2x2(n_trials=10):
    L = 2
    sites = [(x, y, z) for x in range(L) for y in range(L) for z in range(L)]
    s_idx = {s: i for i, s in enumerate(sites)}
    def l_idx(s, mu):
        return s_idx[s] * 3 + mu
    def step(s, mu):
        lst = list(s); lst[mu] = (lst[mu] + 1) % L; return tuple(lst)
    plaqs = []
    for s in sites:
        for mu in range(3):
            for nu in range(mu + 1, 3):
                e1 = l_idx(s, mu)
                e2 = l_idx(step(s, mu), nu)
                e3 = l_idx(step(s, nu), mu)
                e4 = l_idx(s, nu)
                plaqs.append((e1, e2, e3, e4))

    n_links = 24
    for mode in ["untwisted", "Z2-single-twist", "random-Z2-frustrated"]:
        twists = [1.0] * len(plaqs)
        if mode == "Z2-single-twist":
            twists[0] = -1.0
        elif mode == "random-Z2-frustrated":
            twists = [float(rng.choice([-1.0, 1.0])) for _ in plaqs]

        def obj_grad_q(x):
            V = x.reshape(n_links, 4)
            norms = np.linalg.norm(V, axis=1, keepdims=True)
            U = V / norms
            S = 0.0
            GU = np.zeros_like(U)
            for p_i, (e1, e2, e3, e4) in enumerate(plaqs):
                u1, u2, u3, u4 = U[e1], U[e2], U[e3], U[e4]
                a = qmul(u1, u2)
                b = qmul(u4, u3)
                tw = twists[p_i]
                S += 1.0 - tw * np.dot(a, b)
                GU[e1] -= tw * qmul(b, qinv(u2))
                GU[e2] -= tw * qmul(qinv(u1), b)
                GU[e4] -= tw * qmul(a, qinv(u3))
                GU[e3] -= tw * qmul(qinv(u4), a)
            S += 0.25 * np.sum((norms[:, 0]**2 - 1.0)**2)
            dots = np.sum(GU * U, axis=1, keepdims=True)
            G = (GU - dots * U) / norms + (norms**2 - 1.0) * V
            return S, G.reshape(-1)

        vals = []
        for _ in range(25):
            V0 = rng.standard_normal((n_links, 4))
            V0 /= np.linalg.norm(V0, axis=1, keepdims=True)
            res = minimize(obj_grad_q, V0.reshape(-1), jac=True, method='L-BFGS-B',
                           options={'gtol': 1e-9, 'ftol': 1e-14, 'maxiter': 400})
            U = res.x.reshape(n_links, 4); U /= np.linalg.norm(U, axis=1, keepdims=True)
            S, G = obj_grad_q(U.reshape(-1))
            if np.linalg.norm(G) < 1e-4:
                vals.append(round(S, 4))
        uniq = sorted(set(vals))
        print(f"  3D 2^3 periodic torus (QUARTIC, {mode:20s}): distinct stationary action levels = {uniq[:6]}")


test_periodic_torus_3d_2x2x2()
print("\nDEEP PROBE COMPLETE.")
