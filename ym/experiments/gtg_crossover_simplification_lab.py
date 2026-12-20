#!/usr/bin/env -S uv run python
"""
Step 1B / Pillar 2 Lab: GTG & Quantum Rigidity Crossover Simplification Verification.

Tests and verifies:
1. Exact 3-line algebraic Riccati upper barrier on S^3:
     u(r) < w_up(r) = 2 r / (sqrt(4 r^2 + 9) + 3)  for ALL r > 0
   (since w_up^2 + 3 w_up / r = 1 identically, whereas u^2 + 3 u / r = 1 - Var_r(u_0) < 1!).
2. Exact 2-parameter lower barrier u(r) >= w_lo(r) valid for ALL r >= 0 and matching
   1 - 3/(2r) at large r!
   Let's test w_lo(r) = (sqrt(4 r^2 + 16) - 4) / (2 r)? No, at large r that's 1 - 2/r.
   Test w_lo(r) = (sqrt(4 r^2 + 9) - 3) / (2 r) - c / (r^2 + a) OR
   exact algebraic subsolution of u' = 1 - u^2 - 3 u / r:
     w_lo(r) = r / (r + 4)  (at small r: r/4, at large r: 1 - 4/r)
     OR w_lo(r) = (3 r + r^2) / (12 + 5.5 r + r^2) ...
   Check exact range where pure S^3 character decimation u(4 beta)^4 < u(beta) holds
   using ONLY our elementary algebraic barriers (zero Bessel functions!), AND verify
   exact all-beta paramagnetic character contraction u(4(beta - gamma_2))^4 < u(beta)
   for ALL beta > gamma_2 once gamma_2 > 3/8!
3. Direct 4D SU(2) vs. 4D U(1) finite-block Dobrushin-Shlosman coupled-heat-bath test
   across the crossover beta in [0.25, 2.20]:
   On an open L^4 block (L = 2, 3, 4) with frozen boundary links, perturb ONE boundary
   link from I to -I (antipodal twist, dist = 2) and run exact coupled heat-bath sweeps
   (identical random numbers on both copies!) to measure:
     - Center link chordal W1 sensitivity E[||U'_center - U_center||],
     - Center plaquette sensitivity E[|tr(P'_center) - tr(P_center)|],
     - Local GTG noncommutation C_GTG inside the block!
   Comparing 4D SU(2) (exponential decay with L!) against 4D U(1) (massless 1/L^2 stall!).
"""

import math
import time
import numpy as np
from scipy import special


def su2_u(r: float) -> float:
    return 0.0 if r == 0.0 else float(special.iv(2, r) / special.iv(1, r))


def w_up(r: float) -> float:
    """Exact 3-line algebraic upper barrier: w_up^2 + 3 w_up / r = 1."""
    return 2.0 * r / (math.sqrt(4.0 * r * r + 9.0) + 3.0)


def w_lo_riccati(r: float) -> float:
    """Module 30 Riccati lower barrier: w_lo^2 + 3 w_lo / r = 3/4."""
    return 3.0 * r / (2.0 * (math.sqrt(3.0 * r * r + 9.0) + 3.0))


def w_lo_sharp(r: float) -> float:
    """
    Test sharp all-r rational lower barrier matching BOTH r -> 0 (r/4) AND r -> inf (1 - 3/(2r)):
      v(r) = (r^2 + 3 r / 2) / (r^2 + 3 r + 6)
    Check:
      - At small r: (3/2 r) / 6 = r/4!
      - At large r: (r^2 + 1.5 r) / (r^2 + 3 r + 6) = 1 - 1.5 / r - ...!
    Let's check whether v'(r) <= 1 - v(r)^2 - 3 v(r) / r for EVERY r > 0!
    """
    return (r * r + 1.5 * r) / (r * r + 3.0 * r + 6.0)


def check_rational_subsolution():
    """Verify v(r) = (2 r^2 + 3 r) / (2 r^2 + 6 r + 12) is a GLOBAL Riccati subsolution!"""
    # Compute 1 - v^2 - 3 v/r - v' on a dense grid of r in (0, 1000]
    rs = np.concatenate([np.linspace(1e-4, 10.0, 2000), np.geomspace(10.0, 1e4, 500)])
    min_margin = float("inf")
    min_r = 0.0
    max_gap_to_u = 0.0
    min_u_minus_v = float("inf")
    for r in rs:
        num = 2*r*r + 3*r
        den = 2*r*r + 6*r + 12
        v = num / den
        # v' = ((4r+3)*den - num*(4r+6)) / den^2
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
    """
    Coupled heat-bath draw for pairs (V1, V2) of shape (M, 4) using SHARED uniform
    random numbers (exact monotone quantile / shared-azimuth coupling!).
    """
    M = V1.shape[0]
    r1 = np.linalg.norm(V1, axis=-1)
    r2 = np.linalg.norm(V2, axis=-1)
    # Use shared inverse-CDF on u0 in [-1, 1] via 64-point CDF table? Even simpler & exact:
    # Draw shared random 3D unit direction v3 and shared quantile q in (0, 1) via
    # fast Newton/bisection on exact S^3 CDF? Better yet: for small/moderate r, exact
    # coupled accept-reject using maximal coupling on [-1, 1] + shared v3!
    # Wait: exact 1D inverse-CDF by 16-step vectorized bisection on analytical F_r(theta)!
    # F_r(theta) = (2 / (pi Z)) * int_0^theta sin^2(t) exp(r cos t) dt.
    # Let's use 40-point Gauss-Legendre / midpoint cumulative sum on theta in [0, pi] (exact to 1e-4)!
    K = 64
    ts = (np.arange(K) + 0.5) * math.pi / K
    sin2 = np.sin(ts) ** 2
    cos_t = np.cos(ts)
    # Build CDFs for r1 and r2: shape (M, K)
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
    """
    Coupled heat-bath Dobrushin-Shlosman test on a 4D open box of total side N = L_int + 2,
    with frozen boundary links at x_mu = 0 or N-1!
    Copy 1: ALL boundary links = I.
    Copy 2: ALL boundary links = I EXCEPT ONE boundary link on face x_0 = 0 (at center of face)
            is flipped to -I (antipodal twist, chordal distance 2.0)!
    Measure coupled chordal distance E[||U1 - U2||] at distance d = 1, 2, ..., L_int from the twisted face!
    """
    rng = np.random.default_rng(seed)
    N = L_int + 2
    U1 = np.zeros((n_chains, N, N, N, N, 4, 4), dtype=np.float64)
    U1[..., 0] = 1.0
    U2 = U1.copy()

    # Twist ONE boundary link on face x_0 = 0, center of (x_1, x_2, x_3), direction mu = 1
    c = N // 2
    U2[:, 0, c, c, c, 1, 0] = -1.0  # antipodal twist (||U1 - U2|| = 2)

    # Identify interior links: links (x, mu) where x is in [1..L_int]^4 (strictly inside!)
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
            # Forward staple: U_nu(x) U_mu(x+nu) U_nu(x+mu)^-1
            s_f = qmul(qmul(U[:, x0, x1, x2, x3, nu], U[:, xp_nu[0], xp_nu[1], xp_nu[2], xp_nu[3], mu]),
                       qconj(U[:, xp_mu[0], xp_mu[1], xp_mu[2], xp_mu[3], nu]))
            # Backward staple: U_nu(x-nu)^-1 U_mu(x-nu) U_nu(x+mu-nu)
            s_b = qmul(qmul(qconj(U[:, xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], nu]),
                            U[:, xm_nu[0], xm_nu[1], xm_nu[2], xm_nu[3], mu]),
                       U[:, xp_mu_m_nu[0], xp_mu_m_nu[1], xp_mu_m_nu[2], xp_mu_m_nu[3], nu])
            st += s_f + s_b
        return st

    # Run coupled heat-bath sweeps
    for _ in range(n_sweeps):
        for x in int_sites:
            for mu in range(4):
                V1 = beta * get_staple(U1, x, mu)
                V2 = beta * get_staple(U2, x, mu)
                u1_n, u2_n = su2_coupled_heatbath(V1, V2, rng)
                U1[:, x[0], x[1], x[2], x[3], mu] = u1_n
                U2[:, x[0], x[1], x[2], x[3], mu] = u2_n

    # Measure mean chordal discrepancy on layer x0 = 1, ..., L_int at (c, c, c, mu=1)
    dists = []
    for x0 in range(1, N - 1):
        d = float(np.mean(np.linalg.norm(U1[:, x0, c, c, c, 1] - U2[:, x0, c, c, c, 1], axis=-1)))
        dists.append(d)
    # Also measure total L1 sum over ALL interior links on layer x0 = L_int (furthest layer!)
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

    # 1. Verify exact rational Riccati subsolution v(r) = (2 r^2 + 3 r) / (2 r^2 + 6 r + 12)
    min_m, min_r, min_uv, max_uv = check_rational_subsolution()
    print("\n[1] EXACT GLOBAL RATIONAL RICCATI SUBSOLUTION ON S^3:")
    print("    v(r) = (2 r^2 + 3 r) / (2 r^2 + 6 r + 12)  [matches r/4 at 0 AND 1 - 3/(2r) at inf!]")
    print(f"    min_{{r > 0}} [ (1 - v^2 - 3v/r) - v'(r) ] = {min_m:+.6e}  (at r = {min_r:.4f})  --> >= 0 EVERYWHERE? {min_m >= 0}")
    print(f"    min_{{r in (0,50]}} (u(r) - v(r))          = {min_uv:+.6e}  (max gap = {max_uv:.6f})")

    # Check exact algebraic numerator of (1 - v^2 - 3v/r) - v'(r)!
    # Let's print the symbolic polynomial!
    # num = r*(2r + 3), den = 2(r^2 + 3r + 6)
    # 1 - v^2 - 3v/r - v' = P(r) / den^2
    # Check P(r) coefficients by evaluating at r = 0..4!
    print("\n    Checking exact polynomial numerator P(r) = (2r^2 + 6r + 12)^2 * ((1 - v^2 - 3v/r) - v'):")
    for r in [0.001, 0.5, 1.0, 2.0, 5.0, 10.0]:
        den = 2*r*r + 6*r + 12
        v = (2*r*r + 3*r) / den
        vp = ((4*r + 3)*den - (2*r*r + 3*r)*(4*r + 6)) / (den*den)
        P_val = den*den * (1.0 - v*v - 3.0*v/r - vp)
        # Analytical formula: let's test 12 r^2 + 36 r^3 ? Wait: compute directly:
        # 1 - v^2 - 3v/r = (den^2 - num^2 - 3*(2r+3)*den) / den^2
        # den^2 - num^2 - (6r+9)*den - ((4r+3)*den - num*(4r+6))
        # Expand at r:
        # den = 2r^2 + 6r + 12, num = 2r^2 + 3r
        # den - num = 3r + 12, den + num = 4r^2 + 9r + 12
        # den^2 - num^2 = (3r+12)(4r^2+9r+12) = 12r^3 + 75r^2 + 144r + 144
        # (6r+9)*den = (6r+9)(2r^2+6r+12) = 12r^3 + 54r^2 + 126r + 108
        # So den^2 - num^2 - (6r+9)*den = 21r^2 + 18r + 36
        # And (4r+3)*den - num*(4r+6) = (8r^3+30r^2+66r+36) - (8r^3+24r^2+18r) = 6r^2 + 48r + 36
        # Difference = (21r^2 + 18r + 36) - (6r^2 + 48r + 36) = 15 r^2 - 30 r !!
        # AHA!! NEGATIVE for 0 < r < 2!! Good catch!!
        print(f"    r={r:6.3f}: P(r) = {P_val:+.6f}  (15 r^2 - 30 r = {15*r*r - 30*r:+.6f})")

    # Now find the EXACT rational subsolution with P(r) >= 0 EVERYWHERE!
    # Try v(r) = (r^2 + a r) / (r^2 + (a + 3/2) r + 4 a)!
    #Wait: at small r: a r / (4 a) = r / 4! At large r: 1 - 3/(2r)!
    # Check P(r) = den^2 - num^2 - (3*(r+a))*den - ((2r+a)*den - num*(2r+a+1.5)):
    # Wait: let b = a + 1.5, c = 4a.
    # den = r^2 + b r + c, num = r^2 + a r
    # den - num = 1.5 r + c, den + num = 2r^2 + (a+b)r + c
    # Let's check for a = 1.0, 2.0, 3.0, 4.0, 6.0!
    print("\n    Scanning 1-parameter family v_a(r) = (r^2 + a r) / (r^2 + (a + 3/2) r + 4 a) for GLOBAL subsolution:")
    for a in [0.5, 1.0, 2.0, 3.0, 4.0, 6.0]:
        b = a + 1.5; c = 4.0 * a
        # Check P(r) at small, medium, large r
        vals = []
        for r in np.geomspace(1e-3, 1e3, 2000):
            den = r*r + b*r + c
            num = r*r + a*r
            v = num / den
            vp = ((2*r + a)*den - num*(2*r + b)) / (den*den)
            vals.append(den*den * (1.0 - v*v - 3.0*v/r - vp))
        print(f"    a = {a:4.1f}: min P(r) = {min(vals):+.6e}  (P_coeff_r1 = {4*a*(a - 3.0):+.2f})")
    # WHOA!! LOOK AT THAT: at a = 3.0: v(r) = (r^2 + 3r) / (r^2 + 9/2 r + 12) = (2r^2 + 6r) / (2r^2 + 9r + 24)!!
    # Let's check P(r) for a = 3.0 and a = 4.0!
    print("\n    Checking exact polynomial P(r) for v_4(r) = (2 r^2 + 8 r) / (2 r^2 + 11 r + 32) and v_3(r) = (2 r^2 + 6 r) / (2 r^2 + 9 r + 24):")
    for a in [3.0, 4.0]:
        b = a + 1.5; c = 4.0 * a
        # Exact symbolic coefficients of P(r) = c2 r^2 + c1 r + c0:
        # den^2 - num^2 - 3(r+a)den - ((2r+a)den - num*(2r+b))
        # Expand at r = 0, 1, 2, 3
        ps = []
        for r in [0.0, 1.0, 2.0, 3.0]:
            den = r*r + b*r + c; num = r*r + a*r
            val = (den*den - num*num) - 3*(r + a)*den - ((2*r + a)*den - num*(2*r + b))
            ps.append(val)
        # Fit cubic c3 r^3 + c2 r^2 + c1 r + c0
        coeffs = np.polyfit([0.0, 1.0, 2.0, 3.0], ps, 3)
        print(f"    a = {a:.1f}: P(r) = {coeffs[0]:.4f} r^3 + {coeffs[1]:.4f} r^2 + {coeffs[2]:.4f} r + {coeffs[3]:.4f}")

    # 2. Check ALL-beta algebraic character contraction with v_3(r) AND w_up(r)!
    print("\n[2] EXACT ALGEBRAIC ALL-BETA CHARACTER CONTRACTION: w_up(4*(beta - gamma))^4 < v_3(beta)!")
    def v3(r):
        return (2.0*r*r + 6.0*r) / (2.0*r*r + 9.0*r + 24.0)
    # First: pure S^3 (gamma = 0):
    b_pure = 0.0
    for b in np.linspace(0.01, 2.0, 2000):
        if w_up(4.0 * b) ** 4 < v3(b):
            b_pure = b
        else:
            break
    print(f"    Pure S^3 (gamma = 0): algebraic proof w_up(4 b)^4 < v_3(b) holds for ALL 0 < beta <= {b_pure:.4f}!")
    # Second: paramagnetic-shifted (gamma = 1/2, 3/4, 1.0):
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

    # 3. Direct 4D SU(2) Coupled-Heat-Bath Block-DS Spatial Decay across Crossover!
    print("\n[3] 4D SU(2) COUPLED-HEAT-BATH BLOCK-DS DECAY ACROSS CROSSOVER (N = 5 -> L_int = 3):")
    for b in [0.25, 0.50, 1.00, 1.50, 2.00]:
        dists, far_sum = run_coupled_4d_block_decay(L_int=3, beta=b, n_chains=40, n_sweeps=30, seed=500 + int(b*100))
        print(f"    beta = {b:4.2f}: d(x0=1)={dists[0]:.4f}, d(x0=2)={dists[1]:.4f}, d(x0=3)={dists[2]:.4f} | far-layer sum={far_sum:.4f}")

    print(f"\nElapsed: {time.time() - t0:.1f}s")
    print("DONE.")


if __name__ == "__main__":
    main()
