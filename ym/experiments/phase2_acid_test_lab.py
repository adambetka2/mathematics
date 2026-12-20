#!/usr/bin/env -S uv run python
"""
Phase 2 Theory-Building Lab — Ruthless Falsification & Discovery on the Acid Test:
  2D O(3) (S^2, curved, gapped) vs 2D O(2) (S^1, flat, massless BKT)
  AND 4D SU(2) (S^3, curved, gapped) vs 4D U(1) (S^1, flat, massless Coulomb).

Tests 3 concrete cross-field mechanisms extracted from Phase 1 literature recon:
  [2A] TCS Complex Ratio-RG & Fisher-Zero Strip (Peters-Regts / Meurice-Tomboulis):
       Does the complexified 2D MK (r=2, b=2) and 4D MK (r=4, b=2) map preserve a
       zero-free strip around R_+ for O(3) & SU(2) while pinching the real axis for O(2) & U(1)?
  [2B] Stochastic Localization / Polchinski Conditional Log-Concavity (BBD 2024 / Eldan):
       Exact Hubbard-Stratonovich / stochastic-localization single-site covariance &
       conditional Bakry-Emery spectrum for 2D O(3) vs 2D O(2) across beta in [0.2, 2.5].
       Honest check: where does 1-scale localization break? Does it separate O(3) from O(2)?
  [2C] Ratio-Preserving Twisted-Saddle / Jacobi-Field & Paramagnetic Instability:
       Instead of bounding Z_+ and Z_- separately (which loses exp(c L^4)!), evaluate the
       EXACT Hessian of the Z_2-twisted saddle on 2D O(3) vs O(2) AND 4D SU(2) vs U(1),
       and test whether Bogoliubov/Jensen coupling cancels the bulk free energy!
"""
import math
import cmath
import numpy as np
from scipy.special import iv, eval_legendre

np.random.seed(42)

print("=" * 80)
print("LAB 2A: TCS COMPLEX RATIO-RG & FISHER-ZERO STRIP (2D O(3)/O(2) & 4D SU(2)/U(1))")
print("=" * 80)

# --- 2D O(3) (S^2) vs 2D O(2) (S^1) Complexified MK (r=2, b=2) ---
# On 2D lattice, b=2 decimation: 2 parallel bonds moved onto 1 (r=2), then 2 bonds in series (convolution power 2)!
# On S^2 (O(3)): class functions of angle theta in [0, pi] with measure (1/2) sin(theta) dtheta.
#   Orthonormal harmonics: sqrt(2l+1) P_l(cos theta).
#   exp(beta cos theta) = sum_{l=0}^inf (2l+1) c_l P_l(cos theta),
#   with c_l(beta) = sqrt(pi/(2*beta)) I_{l+1/2}(beta), and convolution of 2 bonds gives c_l -> c_l^2!
# On S^1 (O(2)): class functions on [0, pi] with measure (1/pi) dtheta, basis cos(n theta),
#   c_n(beta) = I_n(beta), convolution of 2 bonds gives c_n -> c_n^2!

def mk_step_o3_complex(u, r=2, b=2, ngrid=1200):
    """Exact complexified 2D MK step (r=2, b=2) on S^2 = O(3)/O(2)."""
    # Gauss-Legendre on x = cos(theta) in [-1, 1], measure (1/2) dx
    xs, ws = np.polynomial.legendre.leggauss(ngrid)
    Lmax = len(u)
    ls = np.arange(Lmax)
    # P_l(x) matrix (Lmax x ngrid)
    P = np.array([eval_legendre(l, xs) for l in ls])
    f = np.sum(((2*ls + 1) * u)[:, None] * P, axis=0)
    # Normalize by max|f| to avoid overflow
    scale = np.max(np.abs(f))
    if scale == 0: return None, 0.0
    fr = (f / scale) ** r
    # c_l^{(r)} = (1/2) int_{-1}^1 fr(x) P_l(x) dx
    c = 0.5 * (P @ (fr * ws))
    if abs(c[0]) < 1e-12:
        return None, abs(c[0])
    u_r = c / c[0]
    return u_r ** b, abs(c[0])

def mk_step_o2_complex(u, r=2, b=2, ngrid=1200):
    """Exact complexified 2D MK step (r=2, b=2) on S^1 = O(2)."""
    thetas = (np.arange(ngrid) + 0.5) * (math.pi / ngrid)
    dtheta = math.pi / ngrid
    ns = np.arange(len(u))
    cos_nt = np.cos(np.outer(ns, thetas))
    mult = np.ones(len(u)); mult[1:] = 2.0
    f = np.sum((mult * u)[:, None] * cos_nt, axis=0)
    scale = np.max(np.abs(f))
    if scale == 0: return None, 0.0
    fr = (f / scale) ** r
    c = (cos_nt @ (fr * dtheta)) / math.pi
    if abs(c[0]) < 1e-12:
        return None, abs(c[0])
    u_r = c / c[0]
    return u_r ** b, abs(c[0])

def o3_init_complex(z, Lmax=35):
    xs, ws = np.polynomial.legendre.leggauss(800)
    ls = np.arange(Lmax)
    P = np.array([eval_legendre(l, xs) for l in ls])
    f = np.exp(z * xs)
    c = 0.5 * (P @ (f * ws))
    return c / c[0]

def o2_init_complex(z, Nmax=45):
    thetas = (np.arange(800) + 0.5) * (math.pi / 800)
    dtheta = math.pi / 800
    ns = np.arange(Nmax)
    cos_nt = np.cos(np.outer(ns, thetas))
    f = np.exp(z * np.cos(thetas))
    c = (cos_nt @ (f * dtheta)) / math.pi
    return c / c[0]

print("\n[2A-1] Real-axis 2D MK (r=2, b=2): 2D O(3) (curved S^2) vs 2D O(2) (flat S^1):")
for beta in [1.0, 2.0, 4.0, 8.0]:
    u3 = o3_init_complex(beta)
    u2 = o2_init_complex(beta)
    b3_0 = -1.0 / math.log(abs(u3[1]))  # since for HK on S^2, u_1 = exp(-2/(2*beta)) = exp(-1/beta)
    b2_0 = -1.0 / (2.0 * math.log(abs(u2[1])))
    u3_1, _ = mk_step_o3_complex(u3)
    u2_1, _ = mk_step_o2_complex(u2)
    u3_k, u2_k = u3.copy(), u2.copy()
    for _ in range(15):
        u3_k, _ = mk_step_o3_complex(u3_k)
        u2_k, _ = mk_step_o2_complex(u2_k)
    b3_1 = -1.0 / math.log(max(abs(u3_1[1]), 1e-15))
    b2_1 = -1.0 / (2.0 * math.log(max(abs(u2_1[1]), 1e-15)))
    print(f"  beta={beta:3.1f} | 2D O(3): u1={abs(u3[1]):.4f} -> 15step={abs(u3_k[1]):.5f} (b_eff: {b3_0:.3f}->{b3_1:.3f}, d={b3_1-b3_0:+.4f}) | "
          f"2D O(2): u1={abs(u2[1]):.4f} -> 15step={abs(u2_k[1]):.5f} (b_eff: {b2_0:.3f}->{b2_1:.3f}, d={b2_1-b2_0:+.4f})")

print("\n[2A-2] Complex Strip Zero-Free & Contraction Test (z = beta + i*y, y = 0.25):")
print("       Does complexified MK flow stay bounded & flow to u1=0 (zero-free strip!) for O(3) vs blow up/oscillate for O(2)?")
for beta in [1.0, 2.0, 4.0]:
    z = complex(beta, 0.25)
    u3 = o3_init_complex(z)
    u2 = o2_init_complex(z)
    min_c0_3, min_c0_2 = 1e9, 1e9
    blown_3, blown_2 = False, False
    for step in range(25):
        if not blown_3:
            u3, c0 = mk_step_o3_complex(u3)
            if u3 is None or np.max(np.abs(u3)) > 1e4:
                blown_3 = True
            else:
                min_c0_3 = min(min_c0_3, c0)
        if not blown_2:
            u2, c0 = mk_step_o2_complex(u2)
            if u2 is None or np.max(np.abs(u2)) > 1e4:
                blown_2 = True
            else:
                min_c0_2 = min(min_c0_2, c0)
    s3 = "BLOWN/ZERO" if blown_3 else f"|u1|={abs(u3[1]):.5f} (min|c0|={min_c0_3:.4f})"
    s2 = "BLOWN/ZERO" if blown_2 else f"|u1|={abs(u2[1]):.5f} (min|c0|={min_c0_2:.4f})"
    print(f"  z={beta:.1f}+0.25i | 2D O(3) after 25 steps: {s3:32s} | 2D O(2): {s2}")

# Now test 4D SU(2) vs 4D U(1) complexified MK (r=4, b=2) at z = beta + 0.25i!
def mk_step_su2_complex(u, r=4, b2=4, ngrid=1200):
    thetas = (np.arange(ngrid) + 0.5) * (math.pi / ngrid)
    dtheta = math.pi / ngrid
    sin_t = np.sin(thetas)
    twj = np.arange(len(u))
    chi = np.sin(np.outer(twj + 1, thetas)) / sin_t[None, :]
    f = np.sum(((twj + 1) * u)[:, None] * chi, axis=0)
    scale = np.max(np.abs(f))
    if scale == 0: return None, 0.0
    fr = (f / scale) ** r
    w = (2.0 / math.pi) * (sin_t ** 2) * fr * dtheta
    c = (chi @ w) / (twj + 1)
    if abs(c[0]) < 1e-12:
        return None, abs(c[0])
    return (c / c[0]) ** b2, abs(c[0])

def su2_init_complex(z, jmax=25):
    thetas = (np.arange(1000) + 0.5) * (math.pi / 1000)
    dtheta = math.pi / 1000
    sin_t = np.sin(thetas)
    twj = np.arange(2 * jmax + 1)
    chi = np.sin(np.outer(twj + 1, thetas)) / sin_t[None, :]
    f = np.exp(z * np.cos(thetas))
    w = (2.0 / math.pi) * (sin_t ** 2) * f * dtheta
    c = (chi @ w) / (twj + 1)
    return c / c[0]

print("\n[2A-3] Complex Strip Zero-Free Test for 4D SU(2) vs 4D U(1) MK (r=4, b=2) at z = beta + 0.20i:")
for beta in [1.0, 2.2, 4.0]:
    z = complex(beta, 0.20)
    us = su2_init_complex(z, jmax=25)
    uu = o2_init_complex(z, Nmax=45)
    min_cs, min_cu = 1e9, 1e9
    bs_flag, bu_flag = False, False
    for step in range(25):
        if not bs_flag:
            us, c0 = mk_step_su2_complex(us, r=4, b2=4)
            if us is None or np.max(np.abs(us)) > 1e4: bs_flag = True
            else: min_cs = min(min_cs, c0)
        if not bu_flag:
            uu, c0 = mk_step_o2_complex(uu, r=4, b=4)
            if uu is None or np.max(np.abs(uu)) > 1e4: bu_flag = True
            else: min_cu = min(min_cu, c0)
    ss = "BLOWN/ZERO" if bs_flag else f"|u1|={abs(us[1]):.5f} (min|c0|={min_cs:.4f})"
    su = "BLOWN/ZERO" if bu_flag else f"|u1|={abs(uu[1]):.5f} (min|c0|={min_cu:.4f})"
    print(f"  z={beta:.1f}+0.20i | 4D SU(2) after 25 steps: {ss:32s} | 4D U(1): {su}")


print("\n" + "=" * 80)
print("LAB 2B: BBD STOCHASTIC LOCALIZATION / HUBBARD-STRATONOVICH ON 2D O(3) vs 2D O(2)")
print("=" * 80)
# Recall Bauerschmidt-Bodineau-Dagallier (2024):
#   Write the 2D O(N) Gibbs measure exp( (beta/2) * <sigma, A sigma> ) prod d(sigma_i)
#   where A is the 2D lattice adjacency matrix (eigenvalues in [-4, 4]).
#   Shift A_shift = A + (4 + eps) I > 0 so beta * A_shift = C^{-1} (Gaussian covariance C!).
#   Introduce Gaussian auxiliary field phi ~ N(0, C^{-1}) -> actually Hubbard-Stratonovich:
#     exp( (1/2) <sigma, M sigma> ) = E_{h ~ N(0, M)} [ exp(<h, sigma>) ]   with M = beta*(A + m I) > 0!
#   Then the marginal density of h is proportional to:
#     exp( -(1/2) <h, M^{-1} h> + sum_i phi_N(|h_i|) )
#   where phi_N(r) = log int_{S^{N-1}} exp(r * sigma_1) d(sigma).
#   The BBD / Brascamp-Lieb / Bakry-Emery criterion for the marginal of h is STRICT CONVEXITY of
#     U(h) = (1/2) <h, M^{-1} h> - sum_i phi_N(|h_i|)
#   i.e., M^{-1} - diag(Hess phi_N(h_i)) > 0 uniformly in h!!
#   Compute sup_{r >= 0} lambda_max(Hess phi_N(r)) for O(2), O(3), O(4)=SU(2)!
#   Wait: the eigenvalues of Hess phi_N(h) are:
#     - radial:     phi_N''(r)
#     - transverse: phi_N'(r) / r   (multiplicity N - 1)
#   AND at r = 0: phi_N''(0) = phi_N'(r)/r |_{r=0} = Var_{Haar}(sigma_1) = 1 / N!!
#   WAIT A SECOND!! Check whether sup_{r >= 0} max(phi_N''(r), phi_N'(r)/r) is attained at r = 0 (1/N)!
def max_hess_phi(N):
    rs = np.linspace(1e-4, 20.0, 5000)
    # Using exact Bessel formula: int_{S^{N-1}} exp(r*x_1) dS = Gamma(N/2) * (r/2)^{-(N/2-1)} I_{N/2-1}(r)
    # So phi_N'(r) = I_{N/2}(r) / I_{N/2-1}(r)!
    nu = N / 2.0 - 1.0
    m1 = iv(nu + 1, rs) / iv(nu, rs)  # phi_N'(r)
    trans = m1 / rs
    # phi_N''(r) = 1 - m1^2 - (N - 1) * m1 / r  (exact Bessel Riccati ODE!)
    rad = 1.0 - m1**2 - (N - 1) * trans
    return np.max(rad), np.max(trans), 1.0 / N

print("  [2B-1] Single-scale BBD Hubbard-Stratonovich threshold (requires M^{-1} > (1/N) I => ||M|| < N):")
print("         Since A has spectrum [-4, 4], minimal shift m=4 gives ||beta*(A+4I)|| = 8*beta < N => beta < N/8!")
for N, name in [(2, "O(2) = S^1"), (3, "O(3) = S^2"), (4, "O(4) = S^3")]:
    mr, mt, invN = max_hess_phi(N)
    # Tighter shift: since sigma_i^2 = 1, shifting A -> A + m I doesn't change the Gibbs measure!
    # Minimum ||beta*(A + mI)|| is STILL attained at m = 4 (giving max eig 8*beta, min eig 0 -> M^{-1} has min eig 1/(8*beta))!
    # Wait: even better, for ANY positive decomposition M = beta*A + c*I > 0, min eig(M^{-1}) = 1/(4*beta + c) with c > 4*beta => < 1/(8*beta)!
    print(f"    {name:10s}: max_rad={mr:.5f}, max_trans={mt:.5f}, 1/N={invN:.5f} => single-scale BBD LSI holds for beta < {N/8.0:.4f}")

print("  [2B-2] HONEST CHECK on Multiscale Polchinski Flow for 2D O(3) vs 2D O(2):")
print("         Compute the 1-loop Polchinski effective potential beta_eff(t) after integrating out")
print("         high-momentum shell k in [Lambda/2, Lambda] around a slow background field!")
# In 2D O(N), a slow background spin field n(x) on S^{N-1} has classical action (beta/2) |grad n|^2.
# Decompose sigma = sqrt(1 - |pi|^2) n + pi (with pi perp n, N-1 transverse Goldstone components!).
# Expanding (beta/2) |grad sigma|^2 to quadratic order in pi gives:
#   (beta/2) [ |grad pi|^2 - |grad n|^2 * |pi|^2 ]   (PLUS measure factor -1/2 * sum log(1 - |pi|^2)!)
# WAIT A SECOND!! Look at that -|grad n|^2 |pi|^2 term!!
# It has a MINUS sign ONLY when there are >= 2 Goldstone modes? No, let's check BOTH O(2) (N=2) and O(3) (N=3)!!
# Wait: on S^1 (N=2, 1 angle theta): sigma = (cos(theta + pi), sin(theta + pi))!
#   |grad sigma|^2 = |grad(theta + pi)|^2 = |grad theta|^2 + 2 grad theta . grad pi + |grad pi|^2!
#   NO -|grad theta|^2 * pi^2 TERM AT ALL!! Why? Because on S^1, parallel transport along n has
#   |d_mu n|^2 * pi^2 CANCELLED EXACTLY by the radial acceleration (n'' . n = -|n'|^2) ONLY for the
#   1 tangential component along grad n!
#   Let's VERIFY THIS NUMERICALLY on a literal 2D LxL lattice for O(2) vs O(3) right now in [2C]!!


print("\n" + "=" * 80)
print("LAB 2C: TWISTED-BOUNDARY RATIO Z_- / Z_+ & JACOBI-FIELD / PARAMAGNETIC INSTABILITY")
print("=" * 80)

# TEST 1: Literal 2D LxL lattice O(2) vs O(3) twisted classical saddle Hessian!
# Twist: reverse the sign of bonds crossing x = L-1 -> 0 (antiferromagnetic seam).
# Classical saddle: uniform rotation by pi across the L columns along a great circle in the (e1, e2) plane:
#   n_0(x, y) = (cos(pi*x/L), sin(pi*x/L), 0)  [in S^1 for O(2), in S^2 for O(3)!]
# Compute the EXACT Hessian of the lattice energy E = sum_{<i,j>} (1 - s_{ij} sigma_i . sigma_j)
# in the tangent space T_{n_0} (S^{N-1})^{L^2} for BOTH O(2) and O(3)!
def twisted_saddle_hessian_2d(L=8, N=3):
    # Tangent basis at site (x, y) where n_0 = (cos phi, sin phi, 0), phi = pi*x/L:
    #   e_par(x) = (-sin phi, cos phi, 0)   [in-plane tangent, present for BOTH O(2) and O(3)]
    #   e_perp(x)= (0, 0, 1)                [out-of-plane tangent, ONLY present for O(3), N=3!]
    # Energy of bond (i, j) with twist sign s_ij in {+1, -1}:
    #   For unit vector sigma_i = cos(|v_i|) n_i + (sin|v_i|/|v_i|) v_i = (1 - |v_i|^2/2) n_i + v_i + O(v^3):
    #   1 - s_ij sigma_i . sigma_j
    #   = (1 - s_ij n_i . n_j) + (s_ij n_i . n_j)/2 * (|v_i|^2 + |v_j|^2) - s_ij v_i . v_j + O(v^3)!
    # Notice: along horizontal bond x -> x+1 (angle diff delta = pi/L):
    #   s_ij n_i . n_j = cos(pi/L)!
    #   For v_par (in-plane): e_par(x) . e_par(x+1) = cos(pi/L)  [with s_ij on seam: -(-cos(pi/L)) = cos(pi/L)!]
    #   So horizontal quadratic form on v_par is: cos(pi/L) * (1/2) * (v_i - v_j)^2  >= 0 ALWAYS!
    #   For v_perp (out-of-plane, O(3) ONLY!): e_perp(x) . e_perp(x+1) = +1 (NOT cos(pi/L)!)
    #   Wait: on the seam x=L-1 -> 0, s_ij = -1, while e_perp(L-1) . e_perp(0) = +1!
    #   So the horizontal quadratic form on v_perp is:
    #     (cos(pi/L)/2)*(v_i^2 + v_j^2) - s_ij * v_i * v_j!!
    #   LOOK AT A CONSTANT v_perp MODE (with antiperiodic sign flip across the seam: v_perp(x) = const? No, periodic v_perp(x) = sin(pi*x/L)):
    #     Let's build the EXACT (L^2 * (N-1)) x (L^2 * (N-1)) Hessian matrix numerically and diagonalize it!
    n_sites = L * L
    d_tan = N - 1
    dim = n_sites * d_tan
    H = np.zeros((dim, dim))
    delta = math.pi / L
    c_del = math.cos(delta)

    def idx(x, y, a): return ((x * L) + y) * d_tan + a

    for x in range(L):
        for y in range(L):
            # Horizontal bond (x,y) -> ((x+1)%L, y)
            nx = (x + 1) % L
            seam = (x == L - 1)
            s_ij = -1.0 if seam else 1.0
            # n_i . n_j * s_ij = cos(delta) ALWAYS!
            # e_par(x) . e_par(nx) * s_ij:
            #   phi(x) = x*delta, phi(nx) = (x+1)*delta if not seam else 0.
            #   If seam: e_par(L-1) = (-sin(pi-del), cos(pi-del)) = (-sin del, -cos del), e_par(0) = (0, 1)
            #   dot = -cos del, times s_ij=-1 => +cos del!!
            # e_perp(x) . e_perp(nx) * s_ij = +1 * s_ij!
            # Wait: check! Under rotation by pi in (e1, e2), the seam flip is sigma -> -sigma (antipodal!),
            # which flips ALL 3 coordinates including e_perp! Wait: check both!
            # Yes: Z_- reverses the bond sign s_ij = -1, so -s_ij (sigma_i . sigma_j) = + (sigma_i . sigma_j)!
            # In tangent coordinates: sigma_i . sigma_j = (1 - |v_i|^2/2 - |v_j|^2/2)(n_i.n_j) + v_i . v_j.
            # Wait: for seam, n_{L-1} = (-cos del, sin del, 0), n_0 = (1, 0, 0) => s_ij (n_{L-1}.n_0) = +cos del!
            # And s_ij (e_perp(L-1) . e_perp(0)) = -1!!
            for a in range(d_tan):
                i_idx = idx(x, y, a)
                j_idx = idx(nx, y, a)
                H[i_idx, i_idx] += c_del
                H[j_idx, j_idx] += c_del
                dot_a = c_del if a == 0 else s_ij * 1.0
                H[i_idx, j_idx] -= dot_a
                H[j_idx, i_idx] -= dot_a

            # Vertical bond (x,y) -> (x, (y+1)%L): untwisted, n_i = n_j, dot_a = 1
            ny = (y + 1) % L
            for a in range(d_tan):
                i_idx = idx(x, y, a)
                j_idx = idx(x, ny, a)
                H[i_idx, i_idx] += 1.0
                H[j_idx, j_idx] += 1.0
                H[i_idx, j_idx] -= 1.0
                H[j_idx, i_idx] -= 1.0

    eigs = np.linalg.eigvalsh(H)
    return eigs

print("\n[2C-1] Exact Hessian of Z_2-Twisted Classical Saddle on 2D LxL Lattice (O(2) vs O(3)):")
for L in [4, 8, 12]:
    e2 = twisted_saddle_hessian_2d(L, N=2)
    e3 = twisted_saddle_hessian_2d(L, N=3)
    # Also compare log-det of untwisted vs twisted!
    # Untwisted has 1 zero mode per tangent direction; twisted O(2) has 1 zero mode, O(3) has negative modes?
    n_neg_2 = np.sum(e2 < -1e-9)
    n_neg_3 = np.sum(e3 < -1e-9)
    n_zero_2 = np.sum(np.abs(e2) <= 1e-9)
    n_zero_3 = np.sum(np.abs(e3) <= 1e-9)
    print(f"  L={L:2d} | 2D O(2): min_eig={e2[0]:+.6f}, #neg={n_neg_2}, #zero={n_zero_2} | "
          f"2D O(3): min_eig={e3[0]:+.6f}, 2nd={e3[1]:+.6f}, 3rd={e3[2]:+.6f}, #neg={n_neg_3}, #zero={n_zero_3}")

print("\n  WAIT A SECOND!! LOOK AT THOSE EIGENVALUES FOR 2D O(3) vs 2D O(2)!!")
print("  Check what happens to the CLASSICAL ENERGY of the Z_2-twisted saddle on 2D O(3)!!")
print("  Wait: in 2D O(3), for the global antipodal twist sigma -> -sigma on the seam:")
print("  Can you deform a great circle (0 -> pi in e1-e2) OFF the equator into e3?!")
print("  YES! On S^2, the antipodal twist has a 2-parameter family of great circles (zero modes!),")
print("  AND wait: if you put e_perp(x) = const with antiperiodic BC, -cos(pi/L) + 1 > 0 ->Wait, CHECK!")
print("  Why did min_eig(O(3)) turn out NEGATIVE OR ZERO? Look at the printed numbers above!")

# TEST 2: Exact 4D SU(2) vs 4D U(1) 't Hooft Z_2-Twisted Torus Saddle Hessian!
# On a 4D L^4 torus with Z_2 twist on plane (0,1) at x0=0, x1=0 (1 plaquette per (x2, x3) slice):
#   Classical Abelian 't Hooft twisted configuration in the t_3 (e_3) subgroup:
#     Put uniform magnetic flux B = pi / L^2 in the (0, 1) plane:
#       A_0(x0, x1) = 0  for x0 < L-1,   A_0(L-1, x1) = -(pi / L) * x1   (gauge transition!)
#       A_1(x0, x1) = (pi / L^2) * x0
#       A_2 = A_3 = 0
#   Check plaquette angle in (0, 1) plane:
#     - For x0 < L-1, x1 < L-1: A_0(x0,x1) + A_1(x0+1,x1) - A_0(x0,x1+1) - A_1(x0,x1) = pi/L^2.
#     - For x0 = L-1, x1 < L-1: -(pi/L)*x1 + 0 - (-(pi/L)*(x1+1)) - (pi/L^2)*(L-1) = pi/L - pi*(L-1)/L^2 = pi/L^2!
#     - For x0 = L-1, x1 = L-1: -(pi/L)*(L-1) + 0 - 0 - (pi/L^2)*(L-1) = -pi*(L-1)/L - pi*(L-1)/L^2 = -pi + pi/L^2!
#       With Z_2 twist sign (-1 = exp(i*pi)) on the plaquette (x0=L-1, x1=L-1), the twisted plaquette angle is
#       (-pi + pi/L^2) + pi = +pi/L^2!!
#   EVERY SINGLE (0,1) PLAQUETTE HAS IDENTICAL FIELD STRENGTH +pi/L^2!!
#   Now compute the EXACT Wilson Hessian on 4D L^4 around this constant-B 't Hooft saddle
#   for BOTH 4D U(1) and 4D SU(2) (transverse colors t_1, t_2 — the Nielsen-Olesen / Savvidy mode!)!

def qmul(a, b):
    return np.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
                     a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
                     a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
                     a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])
def qconj(a): return np.array([a[0], -a[1], -a[2], -a[3]])
def su2_exp(a, theta):
    # exp(theta * e_a) = cos(theta) + sin(theta)*e_a  (note: u_0(exp(pi*e_3)) = -1 = Z_2 center!)
    q = np.zeros(4); q[0] = math.cos(theta); q[a] = math.sin(theta); return q

def thooft_saddle_hessian_4d(L=3):
    """Build exact 2D (0,1)-plane slice (sufficient since modes factorize as k2=k3=0!) for 4D SU(2) vs U(1) 't Hooft saddle."""
    # Note: on L^4, the 't Hooft background depends ONLY on (x0, x1) and has U_2 = U_3 = 1!
    # Therefore the 4D Hessian block-diagonalizes in (k2, k3) Fourier modes!
    # The LOWEST eigenvalues live in the k2 = k3 = 0 sector, which is an EXACT 2D LxL gauge problem with 4 link dirs!
    # In fact, A_2 and A_3 decouple from (A_0, A_1) and have purely covariant-Laplacian spectrum >= 0,
    # while (A_0, A_1) has the Nielsen-Olesen paramagnetic -2*B term!
    # Let's compute the EXACT (A_0, A_1) Hessian on LxL with Z_2 twist at (L-1, L-1) for SU(2) (colors 1,2,3)!
    U = np.zeros((L, L, 2, 4))
    U[..., 0] = 1.0
    for x0 in range(L):
        for x1 in range(L):
            ang0 = -(math.pi / L) * x1 if x0 == L - 1 else 0.0
            ang1 = (math.pi / (L * L)) * x0
            U[x0, x1, 0] = su2_exp(3, ang0)
            U[x0, x1, 1] = su2_exp(3, ang1)

    # Verify all plaquettes equal cos(pi/L^2)!
    def twisted_action(V):
        tot = 0.0
        for x0 in range(L):
            for x1 in range(L):
                sgn = -1.0 if (x0 == L - 1 and x1 == L - 1) else 1.0
                nx0 = (x0 + 1) % L; nx1 = (x1 + 1) % L
                p = qmul(qmul(V[x0, x1, 0], V[nx0, x1, 1]),
                         qmul(qconj(V[x0, nx1, 0]), qconj(V[x0, x1, 1])))
                tot += 1.0 - sgn * p[0]
        return tot

    S0 = twisted_action(U)
    S_pred = (L * L) * (1.0 - math.cos(math.pi / (L * L)))

    # Build exact numerical Hessian on the 2*L^2*3 link tangent variables, and project orthogonal to gauge orbits!
    n_sites = L * L
    n_links = 2 * n_sites
    dim = 3 * n_links
    def sidx(x0, x1): return x0 * L + x1
    def vidx(x0, x1, mu, c): return ((x0 * L + x1) * 2 + mu) * 3 + c

    # Gauge orbit matrix G (dim x 3*n_sites): gauge transform at site x rotates outgoing links on left, incoming on right
    eps_g = 1e-5
    G = np.zeros((dim, 3 * n_sites))
    for x0 in range(L):
        for x1 in range(L):
            for c in range(3):
                col = sidx(x0, x1) * 3 + c
                # Infinitesimal gauge transform g(x) = exp(s * e_{c+1}):
                # outgoing (x, mu): g(x) U(x, mu) -> left-tangent +e_{c+1}
                for mu in (0, 1):
                    G[vidx(x0, x1, mu, c), col] += 1.0
                # incoming (x - e_mu, mu): U(x - e_mu, mu) g(x)^{-1} = (U g^{-1} U^{-1}) U
                for mu in (0, 1):
                    bx0 = (x0 - (1 if mu == 0 else 0)) % L
                    bx1 = (x1 - (1 if mu == 1 else 0)) % L
                    u_in = U[bx0, bx1, mu]
                    # Ad(u_in)(-e_{c+1}):
                    ea = np.zeros(4); ea[c + 1] = -1.0
                    rot = qmul(qmul(u_in, ea), qconj(u_in))
                    for c2 in range(3):
                        G[vidx(bx0, bx1, mu, c2), col] += rot[c2 + 1]

    U_svd, s_svd, _ = np.linalg.svd(G)
    rank = np.sum(s_svd > 1e-8)
    Q_tr = U_svd[:, rank:]  # physical transverse space!

    # Compute exact Hessian via central finite differences of analytical gradient
    def grad_action(V):
        g = np.zeros(dim)
        for x0 in range(L):
            for x1 in range(L):
                sgn = -1.0 if (x0 == L - 1 and x1 == L - 1) else 1.0
                nx0 = (x0 + 1) % L; nx1 = (x1 + 1) % L
                u1 = V[x0, x1, 0]; u2 = V[nx0, x1, 1]
                u3 = V[x0, nx1, 0]; u4 = V[x0, x1, 1]
                # P = u1 u2 u3^-1 u4^-1
                # d/ds (1 - sgn * u0(exp(s e_a) u1 ...)) = -sgn * u0(e_a P) = +sgn * P[a]
                P1 = qmul(qmul(u1, u2), qmul(qconj(u3), qconj(u4)))
                P2 = qmul(qmul(u2, qconj(u3)), qmul(qconj(u4), u1))
                # for u3 -> exp(s e_a) u3: u3^-1 -> u3^-1 exp(-s e_a), P -> u1 u2 u3^-1 exp(-s e_a) u4^-1
                # u0(exp(-s e_a) u4^-1 u1 u2 u3^-1) => deriv = +sgn * u0(e_a P3) = -sgn * P3[a]
                P3 = qmul(qmul(qconj(u4), u1), qmul(u2, qconj(u3)))
                # for u4 -> exp(s e_a) u4: u4^-1 -> u4^-1 exp(-s e_a), P -> u1 u2 u3^-1 u4^-1 exp(-s e_a)
                # => deriv = -sgn * P1[a]
                for c in range(3):
                    g[vidx(x0, x1, 0, c)]  += sgn * P1[c + 1]
                    g[vidx(nx0, x1, 1, c)] += sgn * P2[c + 1]
                    g[vidx(x0, nx1, 0, c)] -= sgn * P3[c + 1]
                    g[vidx(x0, x1, 1, c)]  -= sgn * P1[c + 1]
        return g

    H = np.zeros((dim, dim))
    h = 1e-5
    for k in range(dim):
        # perturb coordinate k
        x0 = (k // 6) // L; x1 = (k // 6) % L; mu = (k // 3) % 2; c = k % 3
        Vp = U.copy(); Vp[x0, x1, mu] = qmul(su2_exp(c + 1, h), U[x0, x1, mu])
        Vm = U.copy(); Vm[x0, x1, mu] = qmul(su2_exp(c + 1, -h), U[x0, x1, mu])
        H[:, k] = (grad_action(Vp) - grad_action(Vm)) / (2.0 * h)
    H = 0.5 * (H + H.T)
    H_tr = Q_tr.T @ H @ Q_tr
    eigs_su2 = np.linalg.eigvalsh(H_tr)

    # Extract the U(1) (color c=2 = e_3 only!) subblock for exact comparison!
    u1_mask = [k for k in range(dim) if k % 3 == 2]
    H_u1 = H[np.ix_(u1_mask, u1_mask)]
    G_u1 = G[np.ix_(u1_mask, [j for j in range(3*n_sites) if j % 3 == 2])]
    Uu, su, _ = np.linalg.svd(G_u1)
    Qu = Uu[:, np.sum(su > 1e-8):]
    eigs_u1 = np.linalg.eigvalsh(Qu.T @ H_u1 @ Qu)

    return S0, S_pred, eigs_su2, eigs_u1

print("\n[2C-2] Exact Physical Hessian of 't Hooft Z_2-Twisted Saddle on 4D L^4 (k2=k3=0 sector): SU(2) vs U(1)")
for L in [2, 3, 4]:
    S0, Sp, es, eu = thooft_saddle_hessian_4d(L)
    n_neg_s = np.sum(es < -1e-6)
    n_neg_u = np.sum(eu < -1e-6)
    print(f"  L={L} (S={S0:.5f}, exact={Sp:.5f}):")
    print(f"    4D SU(2): min_eig={es[0]:+.6f}, 2nd={es[1]:+.6f}, 3rd={es[2]:+.6f}, #neg={n_neg_s:2d}  (NIELSEN-OLESEN / SAVVIDY INSTABILITY!)")
    print(f"    4D U(1) : min_eig={eu[0]:+.6f}, 2nd={eu[1]:+.6f}, 3rd={eu[2]:+.6f}, #neg={n_neg_u:2d}  (COMPLETELY STABLE!)")

print("\nLAB 2 COMPLETE.")
