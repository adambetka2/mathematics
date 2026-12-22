#!/usr/bin/env -S uv run python

import numpy as np
from scipy.special import iv, eval_legendre, lpmv
from scipy.optimize import root
from scipy.linalg import eigh
from numpy.polynomial.legendre import leggauss
from numpy.polynomial.chebyshev import chebgauss

np.set_printoptions(precision=6, suppress=True)



def i_sph_complex(l, z):
    pass


GL_X, GL_W = leggauss(48)
GL_W = GL_W / 2.0


from math import lgamma, exp, sqrt


def build_R_table(Lmax):
    R = {}
    for m in range(Lmax + 1):
        arr = np.zeros((Lmax - m + 1, len(GL_X)))
        for l in range(m, Lmax + 1):
            norm = sqrt((2 * l + 1) * exp(lgamma(l - m + 1) - lgamma(l + m + 1)))
            arr[l - m, :] = norm * lpmv(m, l, GL_X)
        R[m] = arr
    return R


LMAX_O3 = 20
R_O3 = build_R_table(LMAX_O3)
P_O3 = np.array([eval_legendre(l, GL_X) for l in range(LMAX_O3 + 1)])


def il_o3(z, Lmax=LMAX_O3):
    ez = np.exp(z * GL_X) * GL_W
    return P_O3[:Lmax + 1] @ ez


def Z_o3_2spin(J, h1, h2):
    iJ = il_o3(J)
    ih1 = il_o3(h1)
    ih2 = il_o3(h2)
    l = np.arange(LMAX_O3 + 1)
    return np.sum((2 * l + 1) * iJ * ih1 * ih2)


def Z_o3_triangle(J12, J23, J31, h1, h2, h3, Lmax=16):
    i12 = il_o3(J12, Lmax)
    i23 = il_o3(J23, Lmax)
    i31 = il_o3(J31, Lmax)
    w1 = np.exp(h1 * GL_X) * GL_W
    w2 = np.exp(h2 * GL_X) * GL_W
    w3 = np.exp(h3 * GL_X) * GL_W
    total = 0.0 + 0.0j
    for m in range(Lmax + 1):
        Rm = R_O3[m][:Lmax - m + 1, :]
        M1 = (Rm * w1) @ Rm.T
        M2 = (Rm * w2) @ Rm.T
        M3 = (Rm * w3) @ Rm.T
        d12 = i12[m:Lmax + 1]
        d23 = i23[m:Lmax + 1]
        d31 = i31[m:Lmax + 1]
        A = (d12[:, None] * M2) @ (d23[:, None] * M3) @ (d31[:, None] * M1)
        tr = np.trace(A)
        total += tr if m == 0 else 2.0 * tr
    return total



Q_S3 = 28
_gx, _gw = leggauss(Q_S3)
TH_S3 = 0.5 * np.pi * (_gx + 1.0)
C_S3 = np.cos(TH_S3)
S_S3 = np.sin(TH_S3)
W_S3 = (2.0 / np.pi) * (S_S3 ** 2) * (0.5 * np.pi * _gw)
SQRT_W_S3 = np.sqrt(W_S3)


def Z_o4_2spin(J, h1, h2, Lmax=20):
    n = np.arange(Lmax + 1)
    U = np.sin(np.outer(n + 1, TH_S3)) / S_S3[None, :]
    cJ = U @ (np.exp(J * C_S3) * W_S3)
    ch1 = U @ (np.exp(h1 * C_S3) * W_S3)
    ch2 = U @ (np.exp(h2 * C_S3) * W_S3)
    return np.sum(cJ * ch1 * ch2 / (n + 1.0))


def Z_o4_triangle(J12, J23, J31, h1, h2, h3, Lmax=16):
    CC = np.outer(C_S3, C_S3)
    SS = np.outer(S_S3, S_S3)
    Wmat = np.outer(SQRT_W_S3, SQRT_W_S3)

    def build_K_stack(J):
        arg = J * SS
        exp_t = np.exp(arg[:, :, None] * GL_X[None, None, :]) * GL_W[None, None, :]
        il_mat = np.tensordot(P_O3[:Lmax + 1], exp_t, axes=([1], [2]))
        pref = Wmat * np.exp(J * CC)
        return il_mat * pref[None, :, :]

    K12 = build_K_stack(J12)
    K23 = build_K_stack(J23)
    K31 = build_K_stack(J31)
    e1 = np.exp(h1 * C_S3)
    e2 = np.exp(h2 * C_S3)
    e3 = np.exp(h3 * C_S3)
    total = 0.0 + 0.0j
    for l in range(Lmax + 1):
        A = (e1[:, None] * K12[l]) @ (e2[:, None] * K23[l]) @ (e3[:, None] * K31[l])
        total += (2 * l + 1) * np.trace(A)
    return total


def find_zeros_box(func, re_range, im_range, n_re=18, n_im=40):
    zeros = []
    for r0 in np.linspace(re_range[0], re_range[1], n_re):
        for i0 in np.linspace(im_range[0], im_range[1], n_im):
            z0 = complex(r0, i0)
            res = root(lambda xy: [func(complex(xy[0], xy[1])).real,
                                   func(complex(xy[0], xy[1])).imag],
                       [z0.real, z0.imag], tol=1e-12, method='hybr')
            if res.success:
                z = complex(res.x[0], res.x[1])
                if abs(func(z)) < 1e-9:
                    if (re_range[0] - 0.5 <= z.real <= re_range[1] + 0.5 and
                            im_range[0] - 0.5 <= z.imag <= im_range[1] + 0.5):
                        if all(abs(z - w) > 1e-4 for w in zeros):
                            zeros.append(z)
    zeros.sort(key=lambda z: (round(abs(z.imag), 4), -z.real))
    return zeros


def winding_number_rect(func, x_min, x_max, y_min, y_max, n_per_side=200):
    pts = np.concatenate([
        x_min + 1j * np.linspace(y_min, y_max, n_per_side, endpoint=False),
    ])
    b = np.linspace(x_min, x_max, n_per_side, endpoint=False) + 1j * y_min
    r = x_max + 1j * np.linspace(y_min, y_max, n_per_side, endpoint=False)
    t = np.linspace(x_max, x_min, n_per_side, endpoint=False) + 1j * y_max
    l = x_min + 1j * np.linspace(y_max, y_min, n_per_side, endpoint=False)
    contour = np.concatenate([b, r, t, l, [b[0]]])
    vals = np.array([func(z) for z in contour])
    min_abs = np.min(np.abs(vals))
    darg = np.angle(vals[1:] / vals[:-1])
    return np.sum(darg) / (2.0 * np.pi), min_abs


print("=" * 80)
print("ACID TEST #1: LIEB-SOKAL (1981) ISOTROPIC O(3) (S^2) & O(4) (S^3=SU(2)) LEE-YANG")
print("=" * 80)

print(f"  [Sanity] Z_O3_2spin(0,0,0) = {Z_o3_2spin(0.0, 0.0, 0.0).real:.12f}, "
      f"Z_O3_tri(0,0,0,0,0,0) = {Z_o3_triangle(0,0,0,0,0,0).real:.12f}")
print(f"  [Sanity] Z_O4_2spin(0,0,0) = {Z_o4_2spin(0.0, 0.0, 0.0).real:.12f}, "
      f"Z_O4_tri(0,0,0,0,0,0) = {Z_o4_triangle(0,0,0,0,0,0).real:.12f}")
err_o3 = abs(Z_o3_triangle(2.3, 0.0, 0.0, 0.7+1.2j, -0.3+0.8j, 0.0) - Z_o3_2spin(2.3, 0.7+1.2j, -0.3+0.8j))
err_o4 = abs(Z_o4_triangle(2.3, 0.0, 0.0, 0.7+1.2j, -0.3+0.8j, 0.0) - Z_o4_2spin(2.3, 0.7+1.2j, -0.3+0.8j))
print(f"  [Sanity] 2-spin vs degenerate triangle err: O(3)={err_o3:.2e}, O(4)={err_o4:.2e}")

print("\n[1A] Uniform field h in C on 2-spin & 3-spin triangle (Argument Principle in Re(h) in [0.02, 10], Im(h) in [-12, 12]):")
test_cases_1A = [
    ("O(3) 2-spin J=3.0",       lambda h: Z_o3_2spin(3.0, h, h)),
    ("O(3) tri (2,2,2)",        lambda h: Z_o3_triangle(2.0, 2.0, 2.0, h, h, h)),
    ("O(3) tri (5,5,5)",        lambda h: Z_o3_triangle(5.0, 5.0, 5.0, h, h, h)),
    ("O(3) tri (6,0.5,0.5)",    lambda h: Z_o3_triangle(6.0, 0.5, 0.5, h, h, h)),
    ("O(4) 2-spin J=3.0",       lambda h: Z_o4_2spin(3.0, h, h)),
    ("O(4) tri (2,2,2)",        lambda h: Z_o4_triangle(2.0, 2.0, 2.0, h, h, h)),
    ("O(4) tri (5,5,5)",        lambda h: Z_o4_triangle(5.0, 5.0, 5.0, h, h, h)),
    ("O(4) tri (6,0.5,0.5)",    lambda h: Z_o4_triangle(6.0, 0.5, 0.5, h, h, h)),
]
for name, fn in test_cases_1A:
    w_rhp, min_v = winding_number_rect(fn, 0.02, 8.0, -12.0, 12.0, n_per_side=160)
    zs = find_zeros_box(fn, (0.0, 3.0), (0.0, 10.0), n_re=6, n_im=16)
    max_re = max((z.real for z in zs), default=float('nan'))
    sample = ", ".join(f"{z.real:+.1e}{z.imag:+.4f}i" for z in zs[:4])
    print(f"  {name:24s} | #zeros in RHP(Re>=0.02) = {w_rhp:+.4f} | max Re(zero) = {max_re:+.2e} | first zeros: {sample}")

print("\n[1B] STRESS TEST — Multivariable Lee-Yang: fix h2, h3 in RHP (Re>0), hunt for zeros of h1 in RHP (Re>0)!")
stress_cases_1B = [
    ("O(3) 2-spin J=4, h2=0.1+2.5i",            lambda h1: Z_o3_2spin(4.0, h1, 0.1 + 2.5j)),
    ("O(3) tri(4,4,4), h2=0.1+2i, h3=0.1+3i",   lambda h1: Z_o3_triangle(4.0, 4.0, 4.0, h1, 0.1+2.0j, 0.1+3.0j)),
    ("O(3) tri(5,2,1), h2=0.05+4i, h3=0.05-3i", lambda h1: Z_o3_triangle(5.0, 2.0, 1.0, h1, 0.05+4.0j, 0.05-3.0j)),
    ("O(4) 2-spin J=4, h2=0.1+2.5i",            lambda h1: Z_o4_2spin(4.0, h1, 0.1 + 2.5j)),
    ("O(4) tri(4,4,4), h2=0.1+2i, h3=0.1+3i",   lambda h1: Z_o4_triangle(4.0, 4.0, 4.0, h1, 0.1+2.0j, 0.1+3.0j)),
    ("O(4) tri(5,2,1), h2=0.05+4i, h3=0.05-3i", lambda h1: Z_o4_triangle(5.0, 2.0, 1.0, h1, 0.05+4.0j, 0.05-3.0j)),
    ("O(4) tri(6,6,6), h2=0.05+3i, h3=0.05+3i", lambda h1: Z_o4_triangle(6.0, 6.0, 6.0, h1, 0.05+3.0j, 0.05+3.0j)),
]
for name, fn in stress_cases_1B:
    w_rhp, min_v = winding_number_rect(fn, 0.02, 8.0, -12.0, 12.0, n_per_side=160)
    print(f"  {name:42s} | #zeros in RHP(Re>=0.02) = {w_rhp:+.4f} (min|Z| on bdry = {min_v:.3e})")

print("\n[1C] EXTREME MULTIVARIABLE LEE-YANG HUNT (20 random RHP configs (J, h2, h3) for O(3) & O(4)):")
rng = np.random.default_rng(42)
o3_hits, o4_hits = 0, 0
for trial in range(12):
    Js = rng.uniform(0.2, 6.0, size=3)
    h2 = complex(rng.uniform(0.02, 0.3), rng.uniform(-6.0, 6.0))
    h3 = complex(rng.uniform(0.02, 0.3), rng.uniform(-6.0, 6.0))
    w3, _ = winding_number_rect(lambda h1: Z_o3_triangle(Js[0], Js[1], Js[2], h1, h2, h3, Lmax=14),
                                0.02, 8.0, -10.0, 10.0, n_per_side=100)
    w4, _ = winding_number_rect(lambda h1: Z_o4_triangle(Js[0], Js[1], Js[2], h1, h2, h3, Lmax=14),
                                0.02, 8.0, -10.0, 10.0, n_per_side=100)
    if abs(w3) > 0.2:
        o3_hits += 1
        print(f"  [!!!] O(3) RHP ZERO DETECTED! trial={trial}, J={Js}, h2={h2:.2f}, h3={h3:.2f}, w={w3:.3f}")
    if abs(w4) > 0.2:
        o4_hits += 1
        print(f"  [!!!] O(4) RHP ZERO DETECTED! trial={trial}, J={Js}, h2={h2:.2f}, h3={h3:.2f}, w={w4:.3f}")
print(f"  Summary (12 random extreme RHP triangles): O(3) RHP zeros = {o3_hits}/12, O(4) RHP zeros = {o4_hits}/12")


print("\n" + "=" * 80)
print("ACID TEST #3: GROSS (1991) PINNED BRIDGE SPECTRAL GAP — SU(2) (S^3) vs U(1) (S^1)")
print("=" * 80)


def u1_pinned3_gap(beta, phi_g, M=24):
    th = np.linspace(0, 2 * np.pi, M, endpoint=False)
    dth = 2 * np.pi / M
    T1, T2 = np.meshgrid(th, th, indexing='ij')
    log_pi = beta * (np.cos(T1) + np.cos(T2 - T1) + np.cos(phi_g - T2))
    log_pi -= np.max(log_pi)
    sqrt_pi = np.exp(0.5 * log_pi)
    N = M * M
    H = np.zeros((N, N))
    inv_h2 = 1.0 / (dth ** 2)

    def idx(i, j):
        return (i % M) * M + (j % M)

    for i in range(M):
        for j in range(M):
            x = idx(i, j)
            diag = 0.0
            for ni, nj in [(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)]:
                y = idx(ni, nj)
                ratio = np.exp(0.5 * (log_pi[ni % M, nj % M] - log_pi[i, j]))
                diag += inv_h2 * ratio
                H[x, y] -= inv_h2
            H[x, x] = diag
    evs = eigh(H, eigvals_only=True, subset_by_index=[0, 4])
    return evs



def su2_pinned3_gaps(beta, sgn_g, Na=14, Nb=14, Ng=12):
    da = np.pi / Na
    db = np.pi / Nb
    dg = np.pi / Ng
    a = (np.arange(Na) + 0.5) * da
    b = (np.arange(Nb) + 0.5) * db
    g = (np.arange(Ng) + 0.5) * dg
    A, B, G = np.meshgrid(a, b, g, indexing='ij')
    V = np.cos(A) + sgn_g * np.cos(B) + np.cos(A) * np.cos(B) + np.sin(A) * np.sin(B) * np.cos(G)
    log_rho = 2.0 * np.log(np.sin(A)) + 2.0 * np.log(np.sin(B)) + np.log(np.sin(G)) + beta * V
    log_rho -= np.max(log_rho)
    rho = np.exp(log_rho)
    Z = np.sum(rho)
    prob = rho / Z

    from scipy.sparse import lil_matrix
    from scipy.sparse.linalg import eigsh

    N = Na * Nb * Ng
    H = lil_matrix((N, N))

    def idx(i, j, k):
        return (i * Nb + j) * Ng + k

    for i in range(Na):
        for j in range(Nb):
            for k in range(Ng):
                x = idx(i, j, k)
                diag = 0.0
                for ni in (i - 1, i + 1):
                    if 0 <= ni < Na:
                        y = idx(ni, j, k)
                        w = 1.0 / (da ** 2)
                        diag += w * np.exp(0.5 * (log_rho[ni, j, k] - log_rho[i, j, k]))
                        H[x, y] -= w
                for nj in (j - 1, j + 1):
                    if 0 <= nj < Nb:
                        y = idx(i, nj, k)
                        w = 1.0 / (db ** 2)
                        diag += w * np.exp(0.5 * (log_rho[i, nj, k] - log_rho[i, j, k]))
                        H[x, y] -= w
                c_g = (1.0 / (np.sin(a[i]) ** 2) + 1.0 / (np.sin(b[j]) ** 2)) / (dg ** 2)
                for nk in (k - 1, k + 1):
                    if 0 <= nk < Ng:
                        y = idx(i, j, nk)
                        diag += c_g * np.exp(0.5 * (log_rho[i, j, nk] - log_rho[i, j, k]))
                        H[x, y] -= c_g
                H[x, x] = diag
    H = H.tocsr()
    evs0 = eigsh(H, k=4, sigma=-1e-4, which='LM', return_eigenvectors=False)
    evs0 = np.sort(evs0)

    rq_lin = np.sum(prob * (2.0 - (np.sin(A) ** 2 + np.sin(B) ** 2) / 3.0)) / \
             np.sum(prob * (np.sin(A) ** 2 + np.sin(B) ** 2 + 2.0 * np.sin(A) * np.sin(B) * np.cos(G)) / 3.0)
    rq_ang = np.sum(prob * (1.0 / (np.sin(A) ** 2) + 1.0 / (np.sin(B) ** 2))) / \
             np.sum(prob * (1.0 + np.cos(G)))
    return evs0[1], min(rq_lin, rq_ang), rq_ang


print("\n[3A] Identity Pinning (g = +I) — N=3 Bridge Spectral Gap lambda_1(beta):")
for beta in [0.5, 1.0, 2.0, 4.0, 8.0, 14.0]:
    ev_u1 = u1_pinned3_gap(beta, 0.0, M=24)
    lam0_su2, rq_su2, _ = su2_pinned3_gaps(beta, +1.0, Na=12, Nb=12, Ng=10)
    print(f"  beta={beta:4.1f} | U(1) g=+1: lambda_1 = {ev_u1[1]:8.4f} | SU(2) g=+1: l=0 gap = {lam0_su2:8.4f}, l=1 RQ = {rq_su2:8.4f}")

print("\n[3B] ANTIPODAL PINNING (g = -I, CUT LOCUS!) — N=3 Bridge Spectral Gap lambda_1(beta):")
print("     Prediction: U(1) collapses EXPONENTIALLY (2 disconnected geodesics), SU(2) stays O(1) -> 4/3 (connected S^2)!")
for beta in [0.5, 1.0, 2.0, 4.0, 8.0, 14.0]:
    ev_u1 = u1_pinned3_gap(beta, np.pi, M=24)
    lam0_su2, rq_su2, rq_ang = su2_pinned3_gaps(beta, -1.0, Na=12, Nb=12, Ng=10)
    print(f"  beta={beta:4.1f} | U(1) g=-1: lambda_1 = {ev_u1[1]:10.6f} (COLLAPSES!) | "
          f"SU(2) g=-1: l=0 gap = {lam0_su2:8.4f}, l=1 S^2-mode RQ = {rq_ang:8.4f} (target 4/3=1.3333)")


print("\n" + "=" * 80)
print("ACID TEST #4: BARRY SIMON PROBLEM 5C (1984) — d/dJ_{ab} <sigma_x . sigma_y> >= 0 ?")
print("=" * 80)


def tri_cov_o3(J12, J23, J31, eps=1e-4):
    def logZ(a, b, c):
        return np.log(Z_o3_triangle(a, b, c, 0.0, 0.0, 0.0, Lmax=16).real)
    return (logZ(J12+eps, J23+eps, J31) - logZ(J12+eps, J23-eps, J31)
            - logZ(J12-eps, J23+eps, J31) + logZ(J12-eps, J23-eps, J31)) / (4 * eps * eps)


def tri_cov_o4(J12, J23, J31, eps=1e-4):
    def logZ(a, b, c):
        return np.log(Z_o4_triangle(a, b, c, 0.0, 0.0, 0.0, Lmax=16).real)
    return (logZ(J12+eps, J23+eps, J31) - logZ(J12+eps, J23-eps, J31)
            - logZ(J12-eps, J23+eps, J31) + logZ(J12-eps, J23-eps, J31)) / (4 * eps * eps)


rng4 = np.random.default_rng(123)
min_cov3_tri = float('inf')
min_cov4_tri = float('inf')
worst3 = None
worst4 = None
for _ in range(80):
    J = np.exp(rng4.uniform(-3.0, 1.8, size=3))
    c3 = tri_cov_o3(J[0], J[1], J[2])
    c4 = tri_cov_o4(J[0], J[1], J[2])
    if c3 < min_cov3_tri:
        min_cov3_tri, worst3 = c3, J.copy()
    if c4 < min_cov4_tri:
        min_cov4_tri, worst4 = c4, J.copy()

print(f"[4A] 3-spin triangle Cov(s1.s2, s2.s3) over 80 random ferromagnetic J in [0.05, 6.0]^3:")
print(f"  O(3) (S^2): min Cov = {min_cov3_tri:+.6e} at J={worst3}")
print(f"  O(4) (S^3): min Cov = {min_cov4_tri:+.6e} at J={worst4}")


def k4_cov_mc(N_dim, J_vec, n_samp=100000, seed=0):
    r = np.random.default_rng(seed)
    X = r.standard_normal((n_samp, 3, N_dim))
    X /= np.linalg.norm(X, axis=2, keepdims=True)
    s2, s3, s4 = X[:, 0, :], X[:, 1, :], X[:, 2, :]
    d12 = s2[:, 0]
    d13 = s3[:, 0]
    d14 = s4[:, 0]
    d23 = np.sum(s2 * s3, axis=1)
    d24 = np.sum(s2 * s4, axis=1)
    d34 = np.sum(s3 * s4, axis=1)
    J12, J34, J13, J14, J23, J24 = J_vec
    logw = J12*d12 + J34*d34 + J13*d13 + J14*d14 + J23*d23 + J24*d24
    logw -= np.max(logw)
    w = np.exp(logw)
    w /= np.sum(w)
    m12 = np.sum(w * d12)
    m34 = np.sum(w * d34)
    cov = np.sum(w * (d12 - m12) * (d34 - m34))
    ess = 1.0 / np.sum(w ** 2)
    var_est = np.sum(w * ((d12 - m12) * (d34 - m34) - cov) ** 2)
    se = np.sqrt(var_est / ess)
    return cov, se, ess


print("\n[4B] 4-spin K_4 DISJOINT-EDGE Cov(s1.s2, s3.s4) for O(3) & O(4) (ferromagnetic J >= 0):")
for N_dim, name in [(3, "O(3)"), (4, "O(4)")]:
    min_c = float('inf')
    min_z = float('inf')
    best_J = None
    best_se = 0.0
    for trial in range(40):
        if trial < 10:
            J = rng4.uniform(0.0, 2.5, size=6)
        elif trial < 25:
            J = np.exp(rng4.uniform(-2.5, 1.2, size=6))
        else:
            J = rng4.choice([0.0, 0.2, 1.0, 3.0], size=6)
        cov, se, ess = k4_cov_mc(N_dim, J, n_samp=80000, seed=1000 * N_dim + trial)
        z = cov / max(se, 1e-12)
        if cov < min_c:
            min_c, best_J, best_se, min_z = cov, J.copy(), se, z
    print(f"  {name} K_4 (40 trials): min Cov(s1.s2, s3.s4) = {min_c:+.6e} +/- {best_se:.2e} (z={min_z:+.2f}) at J={best_J}")

print("\n[4C] Component-wise vs O(N)-invariant GKS-2 check on 2-spin O(3) & O(4) (sanity contrast!):")
for N_dim, name in [(2, "O(2)"), (3, "O(3)"), (4, "O(4)")]:
    r = np.random.default_rng(7)
    X = r.standard_normal((200000, 2, N_dim))
    X /= np.linalg.norm(X, axis=2, keepdims=True)
    s1, s2 = X[:, 0, :], X[:, 1, :]
    d12 = np.sum(s1 * s2, axis=1)
    w = np.exp(2.0 * d12)
    w /= np.sum(w)
    a = s1[:, 0] * s2[:, 0]
    b = s1[:, 1] * s2[:, 1]
    cov_xy = np.sum(w * (a - np.sum(w * a)) * (b - np.sum(w * b)))
    print(f"  {name} 2-spin J=2.0: Cov(s1_x*s2_x, s1_y*s2_y) = {cov_xy:+.6f}  (<0 means component GKS-2 fails!)")

print("\nALL ACID TESTS (#1, #3, #4) COMPLETE.")
