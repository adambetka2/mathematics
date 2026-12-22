#!/usr/bin/env -S uv run python

import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh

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


def build_star_edges(d):
    dirs = [(mu, s) for mu in range(d) for s in (+1, -1)]
    return [(a, b) for a in range(2 * d) for b in range(a + 1, 2 * d) if dirs[a][0] != dirs[b][0]]


def test_4d_star_200(n_trials=200):
    rng = np.random.default_rng(7777)
    d = 4
    n = 8
    edges = build_star_edges(d)
    neg_M_cnt = 0
    spur_cnt = 0
    worst_M = 0.0
    worst_H_at_neg_M = None

    e_im = [np.array([0., 1., 0., 0.]), np.array([0., 0., 1., 0.]), np.array([0., 0., 0., 1.])]

    for trial in range(n_trials):
        B_list = [rand_su2(rng) for _ in edges]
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

        mins = []
        for _ in range(10):
            V0 = rng.standard_normal((n, 4))
            V0 /= np.linalg.norm(V0, axis=1, keepdims=True)
            res = minimize(obj_grad, V0.reshape(-1), jac=True, method='L-BFGS-B',
                           options={'gtol': 1e-11, 'ftol': 1e-15, 'maxiter': 400})
            U = res.x.reshape(n, 4)
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            u_flat = U.reshape(-1)
            Cu = C @ u_flat
            GU = Cu.reshape(n, 4)
            grad_tan = GU - np.sum(GU * U, axis=1, keepdims=True) * U
            if np.linalg.norm(grad_tan) > 1e-5:
                continue
            M = C.copy()
            for a in range(n):
                lam_a = np.dot(U[a], Cu[4*a:4*(a+1)])
                M[4*a:4*(a+1), 4*a:4*(a+1)] -= lam_a * np.eye(4)
            P = np.zeros((4 * n, 3 * n))
            for a in range(n):
                for j in range(3):
                    P[4*a:4*(a+1), 3*a + j] = qmul(e_im[j], U[a])
            H = P.T @ M @ P
            H = 0.5 * (H + H.T)
            he = eigh(H, eigvals_only=True)
            if he[0] < -1e-4:
                continue
            me = eigh(M, eigvals_only=True)
            S = len(edges) + 0.5 * np.dot(u_flat, Cu)
            mins.append((S, me[0], he[3]))
        if not mins:
            continue
        mins.sort(key=lambda t: t[0])
        if any(m[0] > mins[0][0] + 1e-4 for m in mins):
            spur_cnt += 1
        if any(m[1] < -1e-4 for m in mins):
            neg_M_cnt += 1
            m_bad = min(mins, key=lambda t: t[1])
            if m_bad[1] < worst_M:
                worst_M = m_bad[1]
                worst_H_at_neg_M = m_bad[2]
    print(f"[TEST 1] Literal 4D 8-link site-star K_{{2,2,2,2}} over {n_trials} Haar SU(2) boundaries:")
    print(f"  spurious local mins = {spur_cnt}/{n_trials}, neg_cert_M = {neg_M_cnt}/{n_trials}, "
          f"worst min_eig(M) = {worst_M:+.5f}, H_4 at worst = {worst_H_at_neg_M}")


def u1_pinned3_gap(beta, phi_g, M=24):
    th = np.linspace(0, 2 * np.pi, M, endpoint=False)
    dth = 2 * np.pi / M
    T1, T2 = np.meshgrid(th, th, indexing='ij')
    log_pi = beta * (np.cos(T1) + np.cos(T2 - T1) + np.cos(phi_g - T2))
    log_pi -= np.max(log_pi)
    N = M * M
    H = np.zeros((N, N))
    inv_h2 = 1.0 / (dth ** 2)
    def idx(i, j): return (i % M) * M + (j % M)
    for i in range(M):
        for j in range(M):
            x = idx(i, j)
            diag = 0.0
            for ni, nj in [(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)]:
                y = idx(ni, nj)
                diag += inv_h2 * np.exp(0.5 * (log_pi[ni % M, nj % M] - log_pi[i, j]))
                H[x, y] -= inv_h2
            H[x, x] = diag
    return eigh(H, eigvals_only=True, subset_by_index=[0, 2])[1]



def exact_pinnedN_hessian_spectrum(N, th_g):
    a = th_g / N
    c = np.cos(a)
    s = np.sin(a)
    us = [np.array([np.cos(k*a), 0., 0., np.sin(k*a)]) for k in range(N + 1)]
    def qexp(v):
        n = np.linalg.norm(v)
        return np.array([1.0 - 0.5*n*n, v[0], v[1], v[2]]) if n < 1e-12 else np.array([np.cos(n), *(np.sin(n)/n * v)])
    def act(xi):
        u2 = [us[0]] + [qmul(qexp(xi[3*k:3*(k+1)]), us[k+1]) for k in range(N - 1)] + [us[N]]
        return sum(1.0 - np.dot(u2[k], u2[k+1]) for k in range(N))
    dim = 3 * (N - 1)
    eps = 1e-5
    H = np.zeros((dim, dim))
    f0 = act(np.zeros(dim))
    for i in range(dim):
        ei = np.zeros(dim); ei[i] = eps
        H[i, i] = (act(ei) - 2*f0 + act(-ei)) / (eps**2)
        for j in range(i + 1, dim):
            ej = np.zeros(dim); ej[j] = eps
            v = (act(ei + ej) - act(ei - ej) - act(-ei + ej) + act(-ei - ej)) / (4 * eps**2)
            H[i, j] = H[j, i] = v
    evs = eigh(H, eigvals_only=True)
    pred_long = [2.0 * np.cos(a) * (1.0 - np.cos(m * np.pi / N)) for m in range(1, N)]
    pred_tran = [2.0 * (np.cos(a) - np.cos(m * np.pi / N)) for m in range(1, N)]
    pred = sorted(pred_long + pred_tran + pred_tran)
    err = np.max(np.abs(evs - np.array(pred)))
    return evs, pred, err


print("=" * 84)
test_4d_star_200(200)

print("\n" + "=" * 84)
print("[TEST 2] EXACT CLOSED-FORM SPECTRUM OF N-LINK PINNED SU(2) BRIDGE HESSIAN!")
print("         Formula: longitudinal (mult 1) = 2 cos(th/N) (1 - cos(m*pi/N))")
print("                  transverse   (mult 2) = 2 (cos(th/N) - cos(m*pi/N))   for m = 1..N-1!!")
print("         LOOK AT THAT FORMULA: for th > pi (long geodesic!), m=1 gives 2*(cos(th/N) - cos(pi/N)) < 0 (INDEX >= 2)!")
print("=" * 84)
for N in [3, 4, 6, 8]:
    for th_frac in [0.0, 0.5, 0.9, 1.0, 1.2]:
        th_g = th_frac * np.pi
        evs, pred, err = exact_pinnedN_hessian_spectrum(N, th_g)
        print(f"  N={N}, th_g={th_frac:4.2f}*pi | min_eig={evs[0]:+8.5f}, 2nd={evs[1]:+8.5f}, 3rd={evs[2]:+8.5f} | exact-formula err = {err:.2e}")

print("\n[TEST 3] U(1) vs SU(2) N=3 Bridge Gap at Intermediate Angles (beta = 10.0):")
for th_frac in [0.0, 0.5, 0.75, 0.9, 0.95, 1.0]:
    g_u1 = u1_pinned3_gap(10.0, th_frac * np.pi, M=24)
    evs, _, _ = exact_pinnedN_hessian_spectrum(3, th_frac * np.pi)
    print(f"  th_g={th_frac:4.2f}*pi | U(1) exact gap(beta=10) = {g_u1:9.5f} | SU(2) beta*min_Hess = {10.0*evs[0]:8.4f} (at pi -> S^2 floor 4/3=1.3333!)")
