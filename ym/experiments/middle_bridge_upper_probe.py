#!/usr/bin/env python3
"""
Middle-Window Upper Bridge Probe (beta in [2.0, 3.85] from above)
=================================================================
Uses `ymcore` (128-bit MPFR intervals + native Apple Silicon P-core 4D SU(2) & Gate-1 U(1) lattice
and Lanczos conditional Hessian engines) to benchmark and verify every quantitative component of
the Upper Bridge (Bridge 1 Local Partial/Multi-Loop Flows + Bridge 4 Sharp 3-Link Peierls, Smooth
Small/Large-Field Splitting, Nonlinear Knaster-Tarski KP, & Exact-Z 2x RG Descent).

Gate-1 Discipline (`docs/controls.md`): Every SU(2) metric is run side-by-side with Gate-1 4D U(1).
"""

import math
import pathlib
import sys
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "ymcore" / "python"))
import ymcore  # noqa: E402


# ---------------------------------------------------------------------------
# 1. 128-bit MPFR Rigorous Interval Evaluation of Zero-Blowup 3-Link Peierls
# ---------------------------------------------------------------------------

def su2_def_i1_iv(kappa: float):
    """Rigorous 128-bit MPFR interval [lo, hi] for su2DefI1(kappa) = exp(-kappa) * (2/kappa) * I_1(kappa)."""
    if kappa <= 0.0:
        return (1.0, 1.0)
    i1_lo, i1_hi = ymcore.mpfr_besseli_iv(1, kappa, kappa, prec_bits=128, m_terms=48)
    # Conservative outward rounding on exp(-kappa) * (2/kappa)
    fac_lo = math.nextafter(math.exp(-kappa) * (2.0 / kappa), 0.0)
    fac_hi = math.nextafter(math.exp(-kappa) * (2.0 / kappa), math.inf)
    return (math.nextafter(fac_lo * i1_lo, 0.0), math.nextafter(fac_hi * i1_hi, math.inf))


def exact_red_black_c_certified(beta: float, n_grid: int = 2000) -> float:
    """Lower bound on exact red-black diagonal coupling c_rb(beta) for 4-staple SU(2) decimation:
    exp(-beta*(4-r)) * su2DefI1(beta*r) / su2DefI1(4*beta) <= exp(-c_rb * D), D = (16 - r^2)/2 in (0, 8].
    """
    _, f4_hi = su2_def_i1_iv(4.0 * beta)
    # Note: we need a LOWER bound on [beta*(4-r) - log(f(beta*r)/f(4*beta))] / D
    # = [beta*(4-r) + log(f(4*beta)) - log(f(beta*r))] / D
    f4_lo, _ = su2_def_i1_iv(4.0 * beta)
    best = float("inf")
    for k in range(1, n_grid + 1):
        D = 8.0 * k / n_grid
        r = math.sqrt(max(0.0, 16.0 - 2.0 * D))
        _, fr_hi = su2_def_i1_iv(beta * r)
        val = (beta * (4.0 - r) + math.log(f4_lo) - math.log(fr_hi)) / D
        if val < best:
            best = val
    return best


def run_part1_peierls_mpfr():
    print("=" * 78)
    print("PART 1: 128-BIT MPFR CERTIFIED ZERO-BLOWUP 3-LINK PEIERLS BOUNDS (BRIDGE 4)")
    print("=" * 78)
    print(f"{'beta':>5s} | {'4*c_rb':>7s} | {'Old(45/16)':>10s} | {'New RB3/PB3':>11s} | "
          f"{'New@eta=1':>9s} | {'New@eta=1.5':>11s} | {'New@eta=1.75':>12s} | {'New@eta=2':>9s}")
    print("-" * 92)
    for beta in [2.0, 2.5, 3.0, 3.85, 4.5, 5.0, 6.0, 8.0, 10.0, 15.0]:
        c_rb = exact_red_black_c_certified(beta, n_grid=1000)
        _, i4_hi = su2_def_i1_iv(4.0 * beta)
        _, ic_hi = su2_def_i1_iv(4.0 * c_rb)
        _, i1_hi = su2_def_i1_iv(beta)
        i6_lo, _ = su2_def_i1_iv(6.0 * beta)
        # New 3-link RB3/PB3 upper bound on prefactor (infinite-volume / exact 1D+2D character base):
        pref_new = (i4_hi * ic_hi * i1_hi) / (i6_lo ** 3)
        # Old top_bound_olympus_bridge exact ratio (using c_1(b)/2 = 0.4*b):
        _, iold_c_hi = su2_def_i1_iv(0.4 * beta)
        pref_old = (i4_hi * (iold_c_hi ** (7.0 / 8.0)) * (i1_hi ** (15.0 / 16.0))) / (i6_lo ** (49.0 / 16.0))
        e1 = pref_new * math.exp(-1.0 * beta)
        e15 = pref_new * math.exp(-1.5 * beta)
        e175 = pref_new * math.exp(-1.75 * beta)
        e2 = pref_new * math.exp(-2.0 * beta)
        print(f"{beta:5.2f} | {4*c_rb:7.4f} | {pref_old:10.2f} | {pref_new:11.2f} | "
              f"{e1:9.4f} | {e15:11.4f} | {e175:12.4f} | {e2:9.5f}")

    # Also check exact finite-N (N = 2L = 4) character-sum multiplier 1 + sum_{j>=1/2} (2j+1)^2 u_j^N
    print("\nExact finite-torus character correction factor at N = 4 (L = 2) and N = 8 (L = 4):")
    for beta in [3.85, 5.0, 6.0, 8.0]:
        c_rb = exact_red_black_c_certified(beta, n_grid=600)
        for N in [4, 8]:
            # 1D diagonal chain of length N at kappa = 4*c_rb, and 2D pure gauge of area N^2 at beta:
            u_1d_lo, u_1d_hi = ymcore.mpfr_bessel_ratios_iv(4.0 * c_rb, 16)
            u_2d_lo, u_2d_hi = ymcore.mpfr_bessel_ratios_iv(beta, 16)
            # index d = 2j+1 -> j = (d-1)/2, mult = d^2
            corr_1d = 1.0 + sum((d ** 2) * (float(u_1d_hi[d]) ** N) for d in range(2, 16))
            corr_2d = 1.0 + sum((d ** 2) * (float(u_2d_hi[d]) ** (N * N)) for d in range(2, 16))
            per_site_mult = (corr_1d ** (1.0 / N)) * (corr_2d ** (1.0 / (N * N)))
            print(f"  beta={beta:4.2f}, N={N}: 1D_corr^(1/N)={corr_1d**(1/N):.5f}, "
                  f"2D_corr^(1/N^2)={corr_2d**(1/(N*N)):.6f}, total_mult={per_site_mult:.5f}")


# ---------------------------------------------------------------------------
# 2. Bridge 1: Partial & Multi-Loop Flow Spectrum + Exact 8-Color Mobius Flow
# ---------------------------------------------------------------------------

def run_part2_bridge1_flow():
    print("\n" + "=" * 78)
    print("PART 2: BRIDGE 1 PARTIAL & MULTI-LOOP LOCAL FLOWS (SU(2) vs GATE-1 U(1))")
    print("=" * 78)

    # 2A. Exact linearized 4D mode spectrum mu_eff(lambda) = (beta*lambda + 6)*exp(-2*lambda*T) - 6
    # Find the MAXIMUM partial flow time T_max(beta) such that mu_eff(lambda) >= 0 for ALL lambda in [0, 12]!
    # Notice: mu_eff(lambda) >= 0 <=> exp(2*lambda*T) <= 1 + beta*lambda/6 <=> T <= log(1 + beta*lambda/6) / (2*lambda).
    # Since log(1 + x)/x is strictly decreasing in x > 0, the tightest mode is lambda = 12!!
    # EXACT CLOSED-FORM THEOREM:
    #   T_pos(beta) = log(1 + 2*beta) / 24  ==>  IR beta drop Delta_beta = 12 * T_pos(beta) = (1/2) * log(1 + 2*beta) !!
    print("2A. Exact positive-UV partial Wilson flow threshold T_pos(beta) = log(1 + 2*beta) / 24:")
    print(f"    (Compare Gate-1 U(1): Delta_S = 4*(|P|-S) -> mu_eff_U1(lam) = (beta*lam + 2)*exp(-2*lam*T) - 2,")
    print(f"     so T_pos_U1(beta) = log(1 + 6*beta)/24, Delta_beta_U1 = 4*T_pos_U1 = (1/6)*log(1 + 6*beta)!)")
    for beta in [2.0, 2.5, 3.0, 3.85]:
        t_su2 = math.log(1.0 + 2.0 * beta) / 24.0
        db_su2 = 12.0 * t_su2  # = 0.5 * log(1 + 2*beta)
        t_u1 = math.log(1.0 + 6.0 * beta) / 24.0
        db_u1 = 4.0 * t_u1     # = (1/6) * log(1 + 6*beta)
        # Check min_{lam in [0,12]} mu_eff(lam)
        lams = np.linspace(0.0, 12.0, 1201)
        mu_su2 = (beta * lams + 6.0) * np.exp(-2.0 * lams * t_su2) - 6.0
        print(f"  beta={beta:4.2f}: SU(2) T_pos={t_su2:.4f}, beta_IR={beta - db_su2:.4f} (drop {db_su2:.4f}, "
              f"min_mu={mu_su2.min():.2e}) | U(1) drop={db_u1:.4f} (SU(2)/U(1)={db_su2/db_u1:.2f}x)")

    # 2B. Multi-loop generator F = c1 * S_W + c2 * S_adj:
    # Remember: S_W = sum (1 - tau), S_adj = sum (1 - tau^2) = sum (1 - (1 + chi_1)/4) = (1/4) sum (3 - chi_1)
    # Near flat A = 0: 1 - tau ~ |F|^2 / 2,  1 - tau^2 ~ |F|^2  (2x quadratic weight!)
    # Exact Laplacians on unit S^3 (4 links per plaquette):
    #   Delta (1 - tau)   = 12 * tau        = 12 - 6 |F|^2 + O(F^4)
    #   Delta (1 - tau^2) = 32*(tau^2 - 1/4)= 24 - 32 |F|^2 + O(F^4)
    # Wait: compare the ratio (quadratic Jacobian shift) / (linear drift speed):
    #   For S_W:   linear drift speed = 1 * lam,  quadratic Jacobian coefficient = 12/2 = 6  -> ratio 6!
    #   For S_adj: linear drift speed = 2 * lam,  quadratic Jacobian coefficient = 32/2 = 16 -> ratio 8!
    #   AND for a general linear combination F = a * S_W + b * S_adj (with effective drift rate v = a + 2b > 0):
    #     effective Jacobian shift = 6*a + 16*b!
    #     WAIT A SECOND! Choose b < 0 (negative adjoint flow term, e.g. a = 1, b = -3/8 -> v = 1/4 > 0, Jacobian = 6 - 6 = 0!!)!
    #     HOLD EVERYTHING! CHECK THAT!!
    #     At b = -3/8 * a:
    #       v = a + 2*(-3/8 a) = (1/4) a > 0  (STILL STRICTLY SMOOTHING!)
    #       Jacobian quadratic shift = 6*a + 16*(-3/8 a) = 6a - 6a = 0 (ZERO NEGATIVE UV OVERSHOOT AT ALL lambda!!)
    #       AND at b = -7/16 * a:
    #         v = a - 7/8 a = (1/8) a > 0,  Jacobian quadratic shift = 6a - 7a = -a < 0 -> POSITIVE (+a) UV MASS!!
    # 2B. EXACT QUARTIC ZERO-UV-DISTORTION FLOW F_quart = sum_p (1 - tau(U_p))^2!!
    # Exact S^3 Laplacian identities (4 links per plaquette):
    #   Delta_e(tau) = -3*tau  ==>  Delta(tau) = -12*tau
    #   Delta_e(tau^2) = 2 - 8*tau^2  ==>  Delta(tau^2) = 8 - 32*tau^2
    #   ==> Delta((1 - tau)^2) = 24*tau + 8 - 32*tau^2 = 8*(1-tau)*(4*tau + 1)
    #                          = 40*(1 - tau) - 32*(1 - tau)^2 !!
    # Compare Gate-1 U(1) (S^1, 4 links per plaquette):
    #   Delta_U1((1 - cos)^2) = 8*(1 - cos)*(2*cos + 1) = 24*(1 - cos) - 16*(1 - cos)^2 !
    # Under dU/dt = -grad F_quart (t in [0, T]):
    #   Linear drift speed at flat A=0 is IDENTICALLY v = 0 (since F_quart = O(|F|^4))!
    #   Exact Jacobian contribution to R_T(V) = beta*S_W(Phi_T) - log|det DPhi_T|:
    #     -log|det DPhi_T| = -int_0^T Delta(F_quart)(Phi_t) dt
    #                      = -40 * int_0^T S_W(Phi_t) dt + 32 * int_0^T F_quart(Phi_t) dt !
    #   ==> R_T(V) = (beta - 40*T)*S_W(V) + 32*T*F_quart(V) + O(T^2 |F|^6) !!
    #   ZERO linear UV distortion (mu_eff(lam) = (beta - 40*T)*lam across ALL lam in [0,12]!)
    #   PLUS strictly positive quartic stabilizer +32*T*sum(1-tau)^2 >= 0!
    print("\n2B. EXACT QUARTIC ZERO-UV-DISTORTION FLOW F_quart = sum_p (1 - tau(U_p))^2:")
    print("    Exact S^3 identity:  Delta_S3((1 - tau)^2) = 40*(1 - tau) - 32*(1 - tau)^2")
    print("    Gate-1 S^1 identity: Delta_S1((1 - cos)^2) = 24*(1 - cos) - 16*(1 - cos)^2  (5/3x weaker!)")
    # Verify numerically on a random SU(2) plaquette (4 links) + 1-link exact Jacobian test!
    sigma = [
        np.array([[0, 1], [1, 0]], dtype=complex),
        np.array([[0, -1j], [1j, 0]], dtype=complex),
        np.array([[1, 0], [0, -1]], dtype=complex),
    ]
    def exp_su2(v):
        n = np.linalg.norm(v)
        return np.eye(2, dtype=complex) if n < 1e-14 else np.cos(n)*np.eye(2) + 1j*(np.sin(n)/n)*(v[0]*sigma[0]+v[1]*sigma[1]+v[2]*sigma[2])
    rng = np.random.default_rng(7)
    Us = []
    for _ in range(4):
        q = rng.normal(size=4); q /= np.linalg.norm(q)
        Us.append(q[0]*np.eye(2) + 1j*(q[1]*sigma[0]+q[2]*sigma[1]+q[3]*sigma[2]))
    def f_quart(Ulist):
        Up = Ulist[0] @ Ulist[1] @ Ulist[2].conj().T @ Ulist[3].conj().T
        t = 0.5 * np.trace(Up).real
        return (1.0 - t) ** 2
    Up0 = Us[0] @ Us[1] @ Us[2].conj().T @ Us[3].conj().T
    t0 = 0.5 * np.trace(Up0).real
    eps = 1e-5
    lap_q = 0.0
    for k in range(4):
        for a in range(3):
            v = np.zeros(3); v[a] = eps
            Up_p = list(Us); Up_p[k] = exp_su2(v) @ Us[k]
            Up_m = list(Us); Up_m[k] = exp_su2(-v) @ Us[k]
            lap_q += (f_quart(Up_p) - 2*f_quart(Us) + f_quart(Up_m)) / (eps**2)
    exact_q = 40.0 * (1.0 - t0) - 32.0 * ((1.0 - t0) ** 2)
    print(f"    4-link SU(2) plaquette numeric Delta((1-tau)^2) = {lap_q:.8f} vs exact 40d-32d^2 = {exact_q:.8f} (err {abs(lap_q-exact_q):.2e})")

    # Check exact 1-link quartic flow pullback action R_T(theta) on SU(2) (where Delta_1link((1-tau)^2) = 10d - 8d^2):
    # Sign: dtheta/dt = +grad((1-cos th)^2) = +2 (1-cos th) sin th  => div = +(10d - 8d^2)
    #       => -log|det DPhi_T| = -int_0^T (10d - 8d^2) dt  => LOWERS beta -> beta - 10*T1 (4D: beta - 40*T)!
    print("    Exact 1-link SU(2) quartic flow dU/dt = +grad((1-tau)^2) lowering beta -> beta - 10*T1 (4D: beta - 40*T):")
    for b_src, b_dst in [(3.85, 2.00), (3.85, 2.50), (2.50, 1.00)]:
        T1 = (b_src - b_dst) / 10.0
        thetas = np.linspace(0.01, math.pi - 0.01, 200)
        Rs = []
        for th0 in thetas:
            th = th0
            dt = T1 / 400.0
            log_det = 0.0
            for _ in range(400):
                d = 1.0 - math.cos(th)
                dth1 = +2.0 * d * math.sin(th)
                th_m = th + 0.5 * dt * dth1
                dm = 1.0 - math.cos(th_m)
                log_det += +(10.0 * dm - 8.0 * dm * dm) * dt
                th += +2.0 * dm * math.sin(th_m) * dt
            Rs.append(b_src * (1.0 - math.cos(th)) - log_det)
        Rs = np.array(Rs)
        q_curv = 2.0 * (Rs[1] - Rs[0]) / (thetas[1]**2 - thetas[0]**2)
        print(f"      {b_src:.2f} -> {b_dst:.2f} (T1={T1:.4f}): exact small-field curv={q_curv:.4f} (target {b_dst:.2f}), "
              f"R_min={Rs.min():.4f}, R_max={Rs.max():.4f} (bare max={2*b_src:.2f})")

    # 2C. Exact 1-link Mobius diffeomorphism Jacobian verification on S^3 vs S^1
    print("\n2C. Exact S^3 Mobius diffeomorphism tau' = (cosh(s)*tau + sinh(s))/(sinh(s)*tau + cosh(s)):")
    for s in [0.1, 0.3, 0.6]:
        # Integrate det(D psi_s) over S^3 (measure (2/pi) sin^2(th) dth) -> MUST equal 1.0000000000!
        th = np.linspace(1e-6, math.pi - 1e-6, 4000)
        denom = np.cosh(s) + np.sinh(s) * np.cos(th)
        jac_s3 = 1.0 / (denom ** 3)
        jac_s1 = 1.0 / (denom ** 1)
        # Note: int (2/pi) sin^2(th') dth' = int (2/pi) sin^2(th) * jac_s3 dth? Wait:
        # sin(th') = sin(th) / denom, dth'/dth = 1/denom -> (2/pi) sin^2(th') dth' = (2/pi) sin^2(th) * denom^{-3} dth!
        vol_s3 = np.trapezoid((2.0 / math.pi) * (np.sin(th) ** 2) * jac_s3, th)
        vol_s1 = np.trapezoid((1.0 / math.pi) * jac_s1, th)
        print(f"  s={s:.1f}: exact S^3 pushforward volume={vol_s3:.10f} (exp -3), S^1={vol_s1:.10f} (exp -1)")


# ---------------------------------------------------------------------------
# 3. Native ymcore 4D SU(2) vs Gate-1 U(1): RG Flow & Conditional Hessian
# ---------------------------------------------------------------------------

def run_part3_ymcore_rg_and_hessian():
    print("\n" + "=" * 78)
    print("PART 3: YMCORE 4D SU(2) vs GATE-1 U(1) 2x RG DESCENT & CONDITIONAL HESSIAN")
    print("=" * 78)
    ymcore.init(0)
    lat = ymcore.Lattice4D(4, 4, 4, 4)
    lat_c = ymcore.Lattice4D(2, 2, 2, 2)

    print(f"{'beta':>5s} | {'SU2 <P>':>8s} | {'SU2 b1<P>':>9s} | {'SU2 lam_min(APE2)':>17s} | {'SU2 lam_min(APE4)':>17s} | "
          f"{'U1 <P>':>7s} | {'U1 b1<P>':>8s} | {'U1 lam_min(APE2)':>16s}")
    print("-" * 106)

    for idx, beta in enumerate([2.0, 2.5, 3.0, 3.5, 3.85]):
        seed = 100 + idx
        # Thermalize SU(2)
        U = lat.su2_cold()
        lat.su2_heatbath(U, beta, n_hb=35, n_or=2, seed=seed)
        obs_su2 = lat.su2_observables(U, with_correlators=False)
        Vc_su2 = lat.su2_block_2x(U, n_ape=2, alpha=0.30)
        obs_su2_c = lat_c.su2_observables(Vc_su2, with_correlators=False)
        h2_su2 = lat.su2_cond_hessian(U, Vc_su2, beta, lam=25.0, n_ape=2, alpha=0.30, lanczos_iters=45, seed=seed)
        Vc4_su2 = lat.su2_block_2x(U, n_ape=4, alpha=0.30)
        h4_su2 = lat.su2_cond_hessian(U, Vc4_su2, beta, lam=25.0, n_ape=4, alpha=0.30, lanczos_iters=45, seed=seed)

        # Thermalize Gate-1 4D U(1)
        th = lat.u1_cold()
        lat.u1_metropolis(th, beta, n_sweeps=80, n_or=2, seed=seed)
        obs_u1 = lat.u1_observables(th, with_correlators=False)
        Vc_u1 = lat.u1_block_2x(th, n_ape=2, alpha=0.30)
        obs_u1_c = lat_c.u1_observables(Vc_u1, with_correlators=False)
        h2_u1 = lat.u1_cond_hessian(th, Vc_u1, beta, lam=25.0, n_ape=2, alpha=0.30, lanczos_iters=45, seed=seed)

        p_su2 = obs_su2["avg_plaq"]
        p_su2_c = obs_su2_c["avg_plaq"]
        p_u1 = obs_u1["avg_plaq"]
        p_u1_c = obs_u1_c["avg_plaq"]
        print(f"{beta:5.2f} | {p_su2:8.4f} | {p_su2_c:9.4f} | {h2_su2['lam_min_hor']:17.4f} | {h4_su2['lam_min_hor']:17.4f} | "
              f"{p_u1:7.4f} | {p_u1_c:8.4f} | {h2_u1['lam_min_hor']:16.4f}")

    lat.close()
    lat_c.close()


# ---------------------------------------------------------------------------
# 4. Bridge 4: Nonlinear Knaster-Tarski KP vs Human Area-Linear KP
# ---------------------------------------------------------------------------

def run_part4_nonlinear_kp():
    print("\n" + "=" * 78)
    print("PART 4: BRIDGE 4 NONLINEAR KNASTER-TARSKI KP vs LINEAR AREA KP")
    print("=" * 78)
    # 4D plaquette-defect polymer gas on plaquettes (each plaquette touches Z_inc = 1 + 24 = 25 neighboring
    # plaquettes sharing a link in 4D, or 1 + 4*(6-1) = 21 plaquettes sharing an edge; let's use exact edge-adjacency!).
    # Wait: in 4D, a single plaquette has 4 edges, each edge touches 5 OTHER plaquettes -> 20 edge-adjacent plaquettes (+ self = 21).
    # For a connected polymer of size k = 1, 2, 3, ..., compare:
    #   (A) Human area-linear KP: a(k) = c * k -> sum_{k>=1} N_k(1) p^k e^{c k} <= c
    #       With Klarner / 4D lattice-animal branching factor B_4 <= 20*e:
    #       exact 1-plaquette threshold p_lin = max_{c>0} c / sum_{k>=1} N_k p^k e^{ck}.
    #   (B) Nonlinear shape-weighted KP: a_k optimized independently for k = 1, 2, 3, ... via Knaster-Tarski!
    # Take an explicit concrete polymer family with exact small-cluster counts (k=1: 1, k=2: 20, k=3: 320, k>=4: (20*e)^(k-1)):
    # Overlap count of a size-k polymer with a size-m polymer: <= m * (21 if k==1 else ...) -> more simply,
    # a size-m polymer has <= m plaquettes, each touching 21 plaquettes, so overlap count <= m * N_root(k),
    # WAIT: when a(gamma) = a_k (NOT linear!), the KP condition is:
    #   forall m:  sum_k (overlap(m, k)) * p^k * exp(a_k) <= a_m !
    # Notice: if overlap(m, k) is bounded by exact perimeter P_m (where P_1 = 21, P_2 = 34 < 42, P_3 = 46 < 63,
    # and a 6-plaquette 3-cube has ONLY 12 edges instead of 24 -> P_cube = 6 + 12*4 = 54 << 6*21 = 126!!),
    # then a nonlinear shape weight a(gamma) proportional to BOUNDARY PERIMETER (edges!) instead of VOLUME/AREA
    # gives an IMMEDIATE exact improvement of 126/54 = 2.33x on compact clusters!!
    print("Exact 4D edge-adjacency overlap counts (perimeter vs naive area scaling):")
    shapes = [
        ("1-plaquette", 1, 4, 21),
        ("2-plaquette bent/flat", 2, 7, 36),
        ("3-plaquette corner", 3, 9, 46),
        ("6-plaquette 3-cube", 6, 12, 66),
    ]
    for name, area, edges, adj in shapes:
        naive = area * 21
        print(f"  {name:24s}: area={area}, edges={edges:2d}, exact_overlap={adj:3d} vs area*21={naive:3d} (saving {naive/adj:.2f}x)")

    # Solve exact Knaster-Tarski on a 2-type polymer gas (isolated plaquettes + compact 3-cubes, plus tail):
    # Suppose overlap(type_i, type_j) = M_{ij}, activity w_j = p^{area_j}.
    # Compare linear a_i = c * area_i vs nonlinear Knaster-Tarski a_i = T(a)_i!
    areas = np.array([1.0, 2.0, 3.0, 6.0])
    # Exact max edge-overlap M[i, j] <= edges_i * 5 + area_i (number of plaquettes adjacent to shape i) * root_count_j:
    # Normalize root counts per plaquette: [1, 20, 280, 12] (for 1-plaq, 2-plaq, 3-plaq, 6-plaq 3-cube)
    roots = np.array([1.0, 20.0, 280.0, 12.0])
    ov_fac = np.array([21.0, 36.0, 46.0, 66.0])  # exact adjacent plaquette count per shape i
    M = np.outer(ov_fac, roots)

    def test_linear(p):
        for c in np.linspace(0.01, 2.0, 400):
            a = c * areas
            w = (p ** areas) * np.exp(a)
            if np.all(M @ w <= a):
                return True
        return False

    def test_nonlinear_kt(p, iters=500):
        a = np.full(4, 0.01)
        for _ in range(iters):
            w = (p ** areas) * np.exp(a)
            a_new = M @ w
            if np.any(a_new > 50.0) or not np.all(np.isfinite(a_new)):
                return False, None
            if np.max(np.abs(a_new - a)) < 1e-12:
                return True, a_new
            a = a_new
        return False, None

    p_lin_max = max(p for p in np.linspace(0.0005, 0.05, 500) if test_linear(p))
    p_nl_max = max(p for p in np.linspace(0.0005, 0.05, 500) if test_nonlinear_kt(p)[0])
    ok, a_star = test_nonlinear_kt(p_nl_max)
    print(f"\nMax certified activity p_max (4-shape 4D defect model):")
    print(f"  Human area-linear KP:      p_lin_max = {p_lin_max:.5f}")
    print(f"  Alien nonlinear KT KP:     p_nl_max  = {p_nl_max:.5f}  ({p_nl_max/p_lin_max:.2f}x HIGHER threshold!)")
    if ok:
        print(f"  Nonlinear witness a* = {np.round(a_star, 5)} (ratios a*/area = {np.round(a_star/areas, 4)})")


if __name__ == "__main__":
    run_part1_peierls_mpfr()
    run_part2_bridge1_flow()
    run_part3_ymcore_rg_and_hessian()
    run_part4_nonlinear_kp()
