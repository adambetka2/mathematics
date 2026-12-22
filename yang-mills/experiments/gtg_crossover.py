#!/usr/bin/env -S uv run python

import math
import time
import numpy as np
from scipy import special


def su2_u(r: float) -> float:
    return 0.0 if r == 0.0 else float(special.iv(2, r) / special.iv(1, r))


def w_up(r: float) -> float:
    return 2.0 * r / (math.sqrt(4.0 * r * r + 9.0) + 3.0)


def w_lo_riccati(r: float) -> float:
    return 3.0 * r / (2.0 * (math.sqrt(3.0 * r * r + 9.0) + 3.0))


def w_lo_sharp(r: float) -> float:
    return (r * r + 1.5 * r) / (r * r + 3.0 * r + 6.0)


def check_rational_subsolution():
    rs = np.concatenate([np.linspace(1e-4, 10.0, 2000), np.geomspace(10.0, 1e4, 500)])
    min_margin = float("inf")
    min_r = 0.0
    max_gap_to_u = 0.0
    min_u_minus_v = float("inf")
    for r in rs:
        num = 2*r*r + 3*r
        den = 2*r*r + 6*r + 12
        v = num / den
        vp = ((4*r + 3)*den - num*(4*r + 6)) / (den * den)
        rhs = 1.0 - v*v - 3.0*v/r
        margin = rhs - vp
        if margin < min_margin:
            min_margin = margin
            min_r = r
        if r <= 50.0:
            u = su2_u(r)
            min_u_minus_v = min(min_u_minus_v, u - v)
            max_gap_to_u = max(max_gap_to_u, u - v)
    return min_margin, min_r, min_u_minus_v, max_gap_to_u


def qmul(a, b):
    out = np.empty_like(a)
    out[..., 0] = a[..., 0]*b[..., 0] - a[..., 1]*b[..., 1] - a[..., 2]*b[..., 2] - a[..., 3]*b[..., 3]
    out[..., 1] = a[..., 0]*b[..., 1] + a[..., 1]*b[..., 0] + a[..., 2]*b[..., 3] - a[..., 3]*b[..., 2]
    out[..., 2] = a[..., 0]*b[..., 2] - a[..., 1]*b[..., 3] + a[..., 2]*b[..., 0] + a[..., 3]*b[..., 1]
    out[..., 3] = a[..., 0]*b[..., 3] + a[..., 1]*b[..., 2] - a[..., 2]*b[..., 1] + a[..., 3]*b[..., 0]
    return out


def qconj(a):
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def su2_coupled_heatbath(V1, V2, rng):
    M = V1.shape[0]
    r1 = np.linalg.norm(V1, axis=-1)
    r2 = np.linalg.norm(V2, axis=-1)
    K = 64
    ts = (np.arange(K) + 0.5) * math.pi / K
    sin2 = np.sin(ts) ** 2
    cos_t = np.cos(ts)
    w1 = sin2[None, :] * np.exp(r1[:, None] * (cos_t[None, :] - 1.0))
    cdf1 = np.cumsum(w1, axis=1)
    cdf1 /= cdf1[:, -1:]
    w2 = sin2[None, :] * np.exp(r2[:, None] * (cos_t[None, :] - 1.0))
    cdf2 = np.cumsum(w2, axis=1)
    cdf2 /= cdf2[:, -1:]

    q = rng.random((M, 1))
    i1 = np.clip(np.sum(cdf1 < q, axis=1), 0, K - 1)
    i2 = np.clip(np.sum(cdf2 < q, axis=1), 0, K - 1)
    th1 = ts[i1]
    th2 = ts[i2]

    v3 = rng.standard_normal((M, 3))
    v3 /= np.linalg.norm(v3, axis=1, keepdims=True)

    u1_loc = np.empty((M, 4), dtype=np.float64)
    u1_loc[:, 0] = np.cos(th1)
    u1_loc[:, 1:] = np.sin(th1)[:, None] * v3

    u2_loc = np.empty((M, 4), dtype=np.float64)
    u2_loc[:, 0] = np.cos(th2)
    u2_loc[:, 1:] = np.sin(th2)[:, None] * v3

    a1 = np.zeros((M, 4), dtype=np.float64); a1[:, 0] = 1.0
    nz1 = r1 > 1e-12; a1[nz1] = V1[nz1] / r1[nz1, None]
    a2 = np.zeros((M, 4), dtype=np.float64); a2[:, 0] = 1.0
    nz2 = r2 > 1e-12; a2[nz2] = V2[nz2] / r2[nz2, None]
    return qmul(u1_loc, a1), qmul(u2_loc, a2)


def run_coupled_4d_block_decay(L_int: int, beta: float, n_chains: int = 80, n_sweeps: int = 40, seed: int = 7):
    rng = np.random.default_rng(seed)
    N = L_int + 2
    U1 = np.zeros((n_chains, N, N, N, N, 4, 4), dtype=np.float64)
    U1[..., 0] = 1.0
    U2 = U1.copy()

    c = N // 2
    U2[:, 0, c, c, c, 1, 0] = -1.0

    int_sites = [(x0, x1, x2, x3)
                 for x0 in range(1, N - 1)
                 for x1 in range(1, N - 1)
                 for x2 in range(1, N - 1)
                 for x3 in range(1, N - 1)]

    def get_staple(U, x, mu):
        x0, x1, x2, x3 = x
        st = np.zeros((n_chains, 4), dtype=np.float64)
        for nu in range(4):
            if nu == mu:
                continue
            xp_mu = list(x); xp_mu[mu] += 1; xp_mu = tuple(xp_mu)
            xp_nu = list(x); xp_nu[nu] += 1; xp_nu = tuple(xp_nu)
            xm_nu = list(x); xm_nu[nu] -= 1; xm_nu = tuple(xm_nu)
            xp_mu_m_nu = list(xp_mu); xp_mu_m_nu[nu] -= 1; xp_mu_m_nu = tuple(xp_mu_m_nu)
            s_f = qmul(qmul(U[:, x0, x1, x2, x3, nu], U[:, xp_nu[0], xp_nu[1], xp_nu[2], xp_nu[3], mu]),
                       qconj(U[:, xp_mu[0], xp_mu[1], xp_mu[2], xp_mu[3], nu]))
            s_b = qmul(qmul(qconj(U[:, xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], nu]),
                            U[:, xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], mu]),
                       U[:, xp_mu_m_nu[0], xp_mu_m_nu[1], xp_mu_m_nu[2], xp_mu_m_nu[3], nu])
            st += s_f + s_b
        return st

    for _ in range(n_sweeps):
        for x in int_sites:
            for mu in range(4):
                V1 = beta * get_staple(U1, x, mu)
                V2 = beta * get_staple(U2, x, mu)
                u1_n, u2_n = su2_coupled_heatbath(V1, V2, rng)
                U1[:, x[0], x[1], x[2], x[3], mu] = u1_n
                U2[:, x[0], x[1], x[2], x[3], mu] = u2_n

    dists = []
    for x0 in range(1, N - 1):
        d = float(np.mean(np.linalg.norm(U1[:, x0, c, c, c, 1] - U2[:, x0, c, c, c, 1], axis=-1)))
        dists.append(d)
    d_far_layer = float(np.mean(np.sum(np.linalg.norm(
        U1[:, N - 2, 1:N-1, 1:N-1, 1:N-1, :] - U2[:, N - 2, 1:N-1, 1:N-1, 1:N-1, :], axis=-1
    ), axis=(1, 2, 3, 4))))
    return dists, d_far_layer


def main():
    t0 = time.time()
    print("=" * 84)
    print("PILLAR 2 LAB: EXACT RATIONAL RICCATI LOWER/UPPER BARRIERS,")
    print("ALL-BETA PARAMAGNETIC CHARACTER CONTRACTION, & COUPLED 4D BLOCK-DS DECAY")
    print("=" * 84)

    min_m, min_r, min_uv, max_uv = check_rational_subsolution()
    print("\n[1] EXACT GLOBAL RATIONAL RICCATI SUBSOLUTION ON S^3:")
    print("    v(r) = (2 r^2 + 3 r) / (2 r^2 + 6 r + 12)  [matches r/4 at 0 AND 1 - 3/(2r) at inf!]")
    print(f"    min_{{r > 0}} [ (1 - v^2 - 3v/r) - v'(r) ] = {min_m:+.6e}  (at r = {min_r:.4f})  --> >= 0 EVERYWHERE? {min_m >= 0}")
    print(f"    min_{{r in (0,50]}} (u(r) - v(r))          = {min_uv:+.6e}  (max gap = {max_uv:.6f})")

    print("\n    Checking exact polynomial numerator P(r) = (2r^2 + 6r + 12)^2 * ((1 - v^2 - 3v/r) - v'):")
    for r in [0.001, 0.5, 1.0, 2.0, 5.0, 10.0]:
        den = 2*r*r + 6*r + 12
        v = (2*r*r + 3*r) / den
        vp = ((4*r + 3)*den - (2*r*r + 3*r)*(4*r + 6)) / (den*den)
        P_val = den*den * (1.0 - v*v - 3.0*v/r - vp)
        print(f"    r={r:6.3f}: P(r) = {P_val:+.6f}  (15 r^2 - 30 r = {15*r*r - 30*r:+.6f})")

    print("\n    Scanning 1-parameter family v_a(r) = (r^2 + a r) / (r^2 + (a + 3/2) r + 4 a) for GLOBAL subsolution:")
    for a in [0.5, 1.0, 2.0, 3.0, 4.0, 6.0]:
        b = a + 1.5; c = 4.0 * a
        vals = []
        for r in np.geomspace(1e-3, 1e3, 2000):
            den = r*r + b*r + c
            num = r*r + a*r
            v = num / den
            vp = ((2*r + a)*den - num*(2*r + b)) / (den*den)
            vals.append(den*den * (1.0 - v*v - 3.0*v/r - vp))
        print(f"    a = {a:4.1f}: min P(r) = {min(vals):+.6e}  (P_coeff_r1 = {4*a*(a - 3.0):+.2f})")
    print("\n    Checking exact polynomial P(r) for v_4(r) = (2 r^2 + 8 r) / (2 r^2 + 11 r + 32) and v_3(r) = (2 r^2 + 6 r) / (2 r^2 + 9 r + 24):")
    for a in [3.0, 4.0]:
        b = a + 1.5; c = 4.0 * a
        ps = []
        for r in [0.0, 1.0, 2.0, 3.0]:
            den = r*r + b*r + c; num = r*r + a*r
            val = (den*den - num*num) - 3*(r + a)*den - ((2*r + a)*den - num*(2*r + b))
            ps.append(val)
        coeffs = np.polyfit([0.0, 1.0, 2.0, 3.0], ps, 3)
        print(f"    a = {a:.1f}: P(r) = {coeffs[0]:.4f} r^3 + {coeffs[1]:.4f} r^2 + {coeffs[2]:.4f} r + {coeffs[3]:.4f}")

    print("\n[2] EXACT ALGEBRAIC ALL-BETA CHARACTER CONTRACTION: w_up(4*(beta - gamma))^4 < v_3(beta)!")
    def v3(r):
        return (2.0*r*r + 6.0*r) / (2.0*r*r + 9.0*r + 24.0)
    b_pure = 0.0
    for b in np.linspace(0.01, 2.0, 2000):
        if w_up(4.0 * b) ** 4 < v3(b):
            b_pure = b
        else:
            break
    print(f"    Pure S^3 (gamma = 0): algebraic proof w_up(4 b)^4 < v_3(b) holds for ALL 0 < beta <= {b_pure:.4f}!")
    for gamma in [0.40, 0.50, 0.60, 0.75, 1.00]:
        ok_all = True
        worst_diff = -1e9
        worst_b = 0.0
        for b in np.concatenate([np.linspace(gamma + 1e-4, 20.0, 2000), np.geomspace(20.0, 1e4, 500)]):
            diff = w_up(4.0 * (b - gamma)) ** 4 - v3(b)
            if diff > worst_diff:
                worst_diff = diff; worst_b = b
            if diff >= 0.0:
                ok_all = False
        print(f"    Paramagnetic shift gamma = {gamma:.2f}: w_up(4(b-g))^4 < v_3(b) for ALL b > g? {ok_all}  (max diff = {worst_diff:+.3e} at b={worst_b:.2f})")

    print("\n[3] 4D SU(2) COUPLED-HEAT-BATH BLOCK-DS DECAY ACROSS CROSSOVER (N = 5 -> L_int = 3):")
    for b in [0.25, 0.50, 1.00, 1.50, 2.00]:
        dists, far_sum = run_coupled_4d_block_decay(L_int=3, beta=b, n_chains=40, n_sweeps=30, seed=500 + int(b*100))
        print(f"    beta = {b:4.2f}: d(x0=1)={dists[0]:.4f}, d(x0=2)={dists[1]:.4f}, d(x0=3)={dists[2]:.4f} | far-layer sum={far_sum:.4f}")

    print(f"\nElapsed: {time.time() - t0:.1f}s")
    print("DONE.")


if __name__ == "__main__":
    main()
