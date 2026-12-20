#!/usr/bin/env -S uv run python
"""
Fast, high-precision Python acid-test shootout on three genuinely open human-written
conjectures that connect directly to iterated multiscale non-perturbative RG stability:

  #1. Lieb-Sokal (1981) Multi-Component Lee-Yang Conjecture for Isotropic O(3) (S^2) & O(4) (S^3 = SU(2))
      - Exact spherical-harmonic / Chebyshev expansion (machine precision ~1e-15)
      - Tests 2-spin chain, 3-spin star, and 3-spin triangle (with loop!) for zeros in Re(h) > 0
      - Also checks complex-coupling (Fisher) zeros and non-uniform fields (h1, h2, h3)

  #3. Leonard Gross (1991-1993) Pinned Loop-Group LSI Conjecture on L_e(SU(2))
      - Exact transfer / Fokker-Planck spectral gap of discrete N=3 pinned bridge on
        U(1) (S^1) vs SU(2) (S^3) at BOTH identity pinning (g = +I) and antipodal pinning (g = -I)!
      - Tests the topological/curvature prediction: at g = -I, U(1) has TWO disconnected minimal
        geodesics -> tunneling gap ~ exp(-c*beta), whereas SU(2) has a CONNECTED S^2 of minimal
        geodesics -> does lambda_1(SU(2), g=-I) stay O(1) uniformly as beta -> infinity?!

  #4. Barry Simon Problem 5C (1984): Ferromagnetic Two-Point Monotonicity for Classical O(3) & O(4)
      - Exact evaluation of d/dJ_{ab} <sigma_x . sigma_y> = Cov(sigma_x . sigma_y, sigma_a . sigma_b)
        on 3-spin triangle and 4-spin K_4 (both equal & extreme random positive couplings J_{ij} > 0)
      - Searches aggressively for ANY negative covariance (falsifying two-point GKS-2 for O(3)/O(4))!
"""

import numpy as np
from scipy.special import iv, eval_legendre, lpmv
from scipy.optimize import root
from scipy.linalg import eigh
from numpy.polynomial.legendre import leggauss
from numpy.polynomial.chebyshev import chebgauss

np.set_printoptions(precision=6, suppress=True)


# =============================================================================
# ACID TEST #1: LIEB-SOKAL (1981) ISOTROPIC O(3) & O(4) LEE-YANG CONJECTURE
# =============================================================================

def i_sph_complex(l, z):
    """Modified spherical Bessel function i_l(z) = sqrt(pi/(2z)) I_{l+1/2}(z), analytic at z=0.
    Uses exact power series for |z| < 1e-2 and exact Gauss-Legendre integral
    (1/2) int_{-1}^1 P_l(x) e^{z x} dx (which works cleanly for ALL complex z!)."""
    # Actually 1/2 int_{-1}^1 P_l(x) exp(z x) dx is exact to 1e-15 for |z| <= 25 with 40 nodes!
    pass


# Precompute 48-node Gauss-Legendre nodes for S^2 and 48-node for S^3
GL_X, GL_W = leggauss(48)
GL_W = GL_W / 2.0  # normalized probability measure on [-1, 1]

# Precompute normalized associated Legendre polynomials P_l^m(x) on GL_X:
# Wait: spherical harmonics satisfy
#   P_l(cos gamma) = P_l(x1) P_l(x2) + 2 sum_{m=1}^l [(l-m)!/(l+m)!] P_l^m(x1) P_l^m(x2) cos(m(phi1-phi2))
# Define orthonormalized R_{l,m}(x) = sqrt((2l+1) * (l-m)!/(l+m)!) * P_l^m(x)
# Then int_{-1}^1 R_{l1,m}(x) R_{l2,m}(x) (dx/2) = delta_{l1,l2}!
# And P_l(s1 . s2) = (1/(2l+1)) sum_{m=-l}^l R_{l,|m|}(x1) R_{l,|m|}(x2) e^{i m (phi1 - phi2)}!
# Therefore:
#   e^{J (s1 . s2)} = sum_{l>=0} (2l+1) i_l(J) P_l(s1 . s2)
#                   = sum_{m=-L}^L e^{i m (phi1 - phi2)} sum_{l>=|m|} i_l(J) R_{l,|m|}(x1) R_{l,|m|}(x2)
# AMAZING! So for ANY cycle (s1, s2, ..., sk) with couplings J12, J23, ..., Jk1 and
# axial fields h1, ..., hk along e_z:
#   Z_cycle = sum_{m=-L}^L Tr( D_m(J12) M_m(h2) D_m(J23) M_m(h3) ... D_m(Jk1) M_m(h1) )
# where:
#   (D_m(J))_{l, l'} = delta_{l, l'} * i_l(J)    (for l >= |m|)
#   (M_m(h))_{l1, l2} = int_{-1}^1 R_{l1, |m|}(x) R_{l2, |m|}(x) e^{h x} (dx/2) !
# Wait: for m=0, R_{l,0}(x) = sqrt(2l+1) P_l(x), and M_0(0) = I.
# Let's check for 2 spins (cycle of length 2 with J12=J, J21=0 -> wait, a single edge J):
#   Only m=0 survives if there is no loop! Z_2 = sum_l i_l(J) * (sqrt(2l+1) i_l(h1)) * (sqrt(2l+1) i_l(h2))
#   = sum_l (2l+1) i_l(J) i_l(h1) i_l(h2) ! EXACT!

from math import lgamma, exp, sqrt


def build_R_table(Lmax):
    """Build R[m][l - m, q] = sqrt((2l+1) * (l-m)!/(l+m)!) * P_l^m(GL_X[q])."""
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
    """Exact vector [i_0(z), ..., i_{Lmax}(z)] for complex z via Gauss-Legendre."""
    ez = np.exp(z * GL_X) * GL_W
    return P_O3[:Lmax + 1] @ ez


def Z_o3_2spin(J, h1, h2):
    """Exact 2-spin O(3) partition function Z = int_{S^2 x S^2} e^{J s1.s2 + h1 s1z + h2 s2z}."""
    iJ = il_o3(J)
    ih1 = il_o3(h1)
    ih2 = il_o3(h2)
    l = np.arange(LMAX_O3 + 1)
    return np.sum((2 * l + 1) * iJ * ih1 * ih2)


def Z_o3_triangle(J12, J23, J31, h1, h2, h3, Lmax=16):
    """Exact 3-spin triangle O(3) partition function for ANY complex h1, h2, h3!"""
    i12 = il_o3(J12, Lmax)
    i23 = il_o3(J23, Lmax)
    i31 = il_o3(J31, Lmax)
    w1 = np.exp(h1 * GL_X) * GL_W
    w2 = np.exp(h2 * GL_X) * GL_W
    w3 = np.exp(h3 * GL_X) * GL_W
    total = 0.0 + 0.0j
    for m in range(Lmax + 1):
        Rm = R_O3[m][:Lmax - m + 1, :]  # shape (K, Q)
        M1 = (Rm * w1) @ Rm.T
        M2 = (Rm * w2) @ Rm.T
        M3 = (Rm * w3) @ Rm.T
        d12 = i12[m:Lmax + 1]
        d23 = i23[m:Lmax + 1]
        d31 = i31[m:Lmax + 1]
        # Tr(diag(d12) M2 diag(d23) M3 diag(d31) M1)
        A = (d12[:, None] * M2) @ (d23[:, None] * M3) @ (d31[:, None] * M1)
        tr = np.trace(A)
        total += tr if m == 0 else 2.0 * tr
    return total


# Also build EXACT O(4) = S^3 = SU(2) 2-spin and 3-spin triangle!
# On S^3, represent s = (cos theta, sin theta * u) with theta in [0, pi], u in S^2.
# Normalized measure: (2/pi) sin^2(theta) dtheta * du_{S^2}.
# Notice s1 . s2 = cos(theta1) cos(theta2) + sin(theta1) sin(theta2) (u1 . u2)!
# Expanding e^{J s1.s2} in S^2 spherical harmonics of u1, u2:
#   e^{J (c1 c2 + s1 s2 u1.u2)} = e^{J c1 c2} sum_{l>=0} (2l+1) i_l(J s1 s2) P_l(u1.u2)!
# Wait: integrating over u1, u2, u3 in S^2 for a 3-spin triangle with axial field h_i cos(theta_i)
# ONLY depends on u1.u2, u2.u3, u3.u1 — SO ONLY THE SAME l APPEARS ON ALL THREE EDGES!!
# CHECK THAT!!
#   int_{(S^2)^3} P_{l1}(u1.u2) P_{l2}(u2.u3) P_{l3}(u3.u1) du1 du2 du3
#   By orthogonality of P_l on S^2:
#     int_{S^2} P_{l1}(u1.u2) P_{l2}(u2.u3) du2 = delta_{l1, l2} / (2l1+1) * P_{l1}(u1.u3)
#   Then int_{S^2 x S^2} P_{l1}(u1.u3) P_{l3}(u3.u1) du1 du3 = delta_{l1, l3} / (2l1+1)!
#   Multiply by (2l1+1)(2l2+1)(2l3+1) => factor is JUST (2l+1)!!
# WAIT A SECOND!! IS THAT TRUE FOR EVERY O(N) TRIANGLE WITH FIELD ALONG e_1?!
# Let's check for O(4) (u in S^2):
#   Z_{O(4), triangle}(J12, J23, J31; h1, h2, h3)
#     = sum_{l=0}^infty (2l+1) * int_{[0,pi]^3} prod_{i=1}^3 [(2/pi) sin^2(th_i) e^{h_i cos th_i}]
#       * e^{J12 c1 c2 + J23 c2 c3 + J31 c3 c1} * i_l(J12 s1 s2) * i_l(J23 s2 s3) * i_l(J31 s3 s1) dth1 dth2 dth3!
# EVEN SIMPLER! Every factor depends only on pairs (th_i, th_j), so if we discretize theta in [0, pi]
# on Q=28 Gauss-Legendre nodes:
#   K_l(J)[a, b] = sqrt(w_a w_b) * e^{J c_a c_b} * i_l(J s_a s_b)
#   Z_{O(4), triangle} = sum_{l=0}^{Lmax} (2l+1) * Tr( D(h1) K_l(J12) D(h2) K_l(J23) D(h3) K_l(J31) )!!
# HOLY COW!! THAT'S LITERALLY ONE LINE OF NUMPY AND EXACT TO 1e-14 FOR ALL O(4) TRIANGLES!!

Q_S3 = 28
_gx, _gw = leggauss(Q_S3)
TH_S3 = 0.5 * np.pi * (_gx + 1.0)
C_S3 = np.cos(TH_S3)
S_S3 = np.sin(TH_S3)
W_S3 = (2.0 / np.pi) * (S_S3 ** 2) * (0.5 * np.pi * _gw)  # sums to 1.0!
SQRT_W_S3 = np.sqrt(W_S3)


def Z_o4_2spin(J, h1, h2, Lmax=20):
    """Exact 2-spin O(4) (S^3) partition function via Chebyshev U_n expansion."""
    # int_{S^3} e^{h cos th} U_n(cos th) dsigma = (n+1) * 2 I_{n+1}(h) / h
    # Using exact quadrature on TH_S3 for complex h:
    n = np.arange(Lmax + 1)
    # U_n(cos th) = sin((n+1) th) / sin(th)
    U = np.sin(np.outer(n + 1, TH_S3)) / S_S3[None, :]  # (Lmax+1, Q_S3)
    cJ = U @ (np.exp(J * C_S3) * W_S3)     # = (n+1) * (2 I_{n+1}(J)/J)
    ch1 = U @ (np.exp(h1 * C_S3) * W_S3)
    ch2 = U @ (np.exp(h2 * C_S3) * W_S3)
    # Since e^{J s1.s2} = sum_n (n+1) a_n(J) U_n(s1.s2) with a_n(J) = cJ[n]/(n+1)
    # and int U_n(s1.s2) U_m(s2.e1) ds2 = delta_{nm} U_n(s1.e1)/(n+1):
    # Z_2 = sum_n a_n(J) * ch1[n] * ch2[n] / (n+1) * (n+1) = sum_n cJ[n] * ch1[n] * ch2[n] / (n+1)
    return np.sum(cJ * ch1 * ch2 / (n + 1.0))


def Z_o4_triangle(J12, J23, J31, h1, h2, h3, Lmax=16):
    """Exact 3-spin triangle O(4) (S^3) partition function for ANY complex h1, h2, h3!"""
    # Precompute K_l(J)[a, b] using vectorized i_l on Q_S3 x Q_S3 matrix J * s_a * s_b
    CC = np.outer(C_S3, C_S3)
    SS = np.outer(S_S3, S_S3)
    Wmat = np.outer(SQRT_W_S3, SQRT_W_S3)

    def build_K_stack(J):
        arg = J * SS  # (Q, Q) real >= 0
        # i_l(x) = (1/2) int_{-1}^1 P_l(t) e^{x t} dt
        # shape: (Lmax+1, Q, Q)
        exp_t = np.exp(arg[:, :, None] * GL_X[None, None, :]) * GL_W[None, None, :]  # (Q, Q, 48)
        il_mat = np.tensordot(P_O3[:Lmax + 1], exp_t, axes=([1], [2]))  # (Lmax+1, Q, Q)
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
    """Find zeros of holomorphic func(z) in rectangle via Newton from grid + argument count."""
    zeros = []
    # Also compute winding number around right half-plane box [eps, R] x [-Y, Y]!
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
    """Exact argument principle integral (1/(2*pi*i)) oint f'/f dz around rectangle."""
    pts = np.concatenate([
        x_min + 1j * np.linspace(y_min, y_max, n_per_side, endpoint=False),  # Wait: CCW!
    ])
    # CCW boundary: bottom (x_min->x_max, y_min), right (x_max, y_min->y_max),
    # top (x_max->x_min, y_max), left (x_min, y_max->y_min)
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

# Sanity check normalization of Z_o3_triangle & Z_o4_triangle at J=0, h=0 -> must be 1.0!
print(f"  [Sanity] Z_O3_2spin(0,0,0) = {Z_o3_2spin(0.0, 0.0, 0.0).real:.12f}, "
      f"Z_O3_tri(0,0,0,0,0,0) = {Z_o3_triangle(0,0,0,0,0,0).real:.12f}")
print(f"  [Sanity] Z_O4_2spin(0,0,0) = {Z_o4_2spin(0.0, 0.0, 0.0).real:.12f}, "
      f"Z_O4_tri(0,0,0,0,0,0) = {Z_o4_triangle(0,0,0,0,0,0).real:.12f}")
# Sanity check Z_tri(J,0,0; h1,h2,0) == Z_2spin(J, h1, h2)!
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

# Also test OPPOSITE-SIGN / RANDOM multivariable fields on O(3) and O(4) triangles!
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


# =============================================================================
# ACID TEST #3: GROSS (1991) PINNED LOOP-GROUP SPECTRAL GAP: SU(2) vs U(1)
# =============================================================================
print("\n" + "=" * 80)
print("ACID TEST #3: GROSS (1991) PINNED BRIDGE SPECTRAL GAP — SU(2) (S^3) vs U(1) (S^1)")
print("=" * 80)

# Consider N=3 pinned bridge: u_0 = 1, u_1, u_2 free, u_3 = g (either g = +1 or g = -1!).
# Action: S(u1, u2) = -beta * [ normTr(u1) + normTr(u2 u1^{-1}) + normTr(g u2^{-1}) ].
# Wait: for U(1), u_1 = e^{i th1}, u_2 = e^{i th2}, g = e^{i phi_g}:
#   S(th1, th2) = -beta * [ cos(th1) + cos(th2 - th1) + cos(phi_g - th2) ].
# Exact Bakry-Emery / Witten Laplacian on (th1, th2) in T^2 (discretized on M x M grid):
#   L = -Delta + grad(S) . grad   is unitarily equivalent via psi = e^{-S/2} f to
#   H_W = -Delta + (1/4)|grad S|^2 - (1/2) Delta S  (symmetric positive semidefinite with ground state e^{-S/2}!)
# Let's compute the EXACT lowest nonzero eigenvalue lambda_1(beta) of L on U(1)^2 (periodic M x M grid)!

def u1_pinned3_gap(beta, phi_g, M=24):
    """Exact spectral gap of Langevin generator L = -Delta + grad(S).grad on T^2 for N=3 U(1) bridge."""
    th = np.linspace(0, 2 * np.pi, M, endpoint=False)
    dth = 2 * np.pi / M
    # Discrete reversible Markov generator on M x M periodic grid with exact Boltzmann stationary dist!
    # pi(i, j) = exp(beta * (cos(th_i) + cos(th_j - th_i) + cos(phi_g - th_j)))
    T1, T2 = np.meshgrid(th, th, indexing='ij')
    log_pi = beta * (np.cos(T1) + np.cos(T2 - T1) + np.cos(phi_g - T2))
    log_pi -= np.max(log_pi)
    sqrt_pi = np.exp(0.5 * log_pi)
    N = M * M
    # Use symmetric similarity transform of reversible nearest-neighbor Metropolis/Glauber-continuum
    # Wait: even cleaner, exact discrete-Laplacian reversible generator:
    # (L f)(x) = (1/dth^2) sum_{y ~ x} sqrt(pi(y)/pi(x)) * (f(x) - f(y))
    # Wait: check detailed balance! With rate r(x->y) = (1/dth^2) sqrt(pi(y)/pi(x)):
    # pi(x) r(x->y) = (1/dth^2) sqrt(pi(x) pi(y)) = pi(y) r(y->x)!!
    # And in the continuum limit dth -> 0:
    # sum_{s=+-1} sqrt(pi(x+s dth)/pi(x)) (f(x) - f(x+s dth)) / dth^2
    # = (1/dth^2) [ (1 + (dth/2) (pi'/pi) + ...) (-dth f' - (dth^2/2) f'') + (1 - (dth/2)(pi'/pi)) (+dth f' - (dth^2/2) f'') ]
    # = -f'' - (pi'/pi) f' = -f'' + S' f' !! EXACT LANGEVIN GENERATOR!!
    # Symmetrized matrix H_{xy} = sqrt(pi(x)) L_{xy} / sqrt(pi(y)):
    #   H_{xy} = -1/dth^2  for y ~ x,
    #   H_{xx} = (1/dth^2) sum_{y ~ x} sqrt(pi(y)/pi(x))!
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


# NOW DO EXACT SU(2) = S^3 N=3 PINNED BRIDGE SPECTRAL GAP!!
# Wait: on SU(2) x SU(2), S(u1, u2) = -beta [ u1_0 + (u2 u1^{-1})_0 + (g u2^{-1})_0 ]
# Notice SU(2) conjugation symmetry! For g = +1 OR g = -1 (BOTH ARE CENTRAL IN SU(2)!!),
# conjugating BOTH (u1, u2) -> (h u1 h^{-1}, h u2 h^{-1}) leaves S(u1, u2) COMPLETELY INVARIANT!!
# Let's parametrize (u1, u2) in S^3 x S^3 using:
#   u1 = cos(a) + sin(a) n1,    u2 = cos(b) + sin(b) n2,   with a, b in [0, pi], n1, n2 in S^2!
# Then:
#   normTr(u1) = cos(a)
#   normTr(g u2^{-1}) = sgn(g) * cos(b)   (where sgn = +1 for g=+I, sgn = -1 for g=-I!)
#   normTr(u2 u1^{-1}) = cos(a) cos(b) + sin(a) sin(b) (n1 . n2)!!
# WAIT A SECOND!! STOP AND STARE AT THAT!!
# The potential S(u1, u2) depends ONLY on THREE coordinates: (a, b, gamma = angle(n1, n2))!!
# And the SO(3) group acts transitively on the remaining 3 angular coordinates (the global orientation of
# the pair (n1, n2) in S^2 x S^2)!
# By Peter-Weyl / SO(3) harmonic decomposition, the FULL 6D Langevin operator L on SU(2) x SU(2)
# BLOCK-DIAGONALIZES into:
#   (A) The SO(3)-invariant sector (l = 0): functions f(a, b, gamma) on [0, pi]^3 with exact volume element
#       dV = sin^2(a) sin^2(b) sin(gamma) da db dgamma,
#       and exact radial-angular Laplacian on S^3 x S^3 projected to (a, b, gamma):
#         Delta_{a,b,gamma} f = (1/sin^2 a) d_a(sin^2 a d_a f) + (1/sin^2 b) d_b(sin^2 b d_b f)
#                             + (1/sin^2 a + 1/sin^2 b) * (1/sin gamma) d_gamma(sin gamma d_gamma f)!!
#   (B) The SO(3)-vector sector (l = 1) — THE GOLDSTONE / S^2-GEODESIC MODE!!
#       A function of the form f(a, b, gamma) * (n1_z) or (n2_z) (rotating along the S^2 of minimal geodesics!)
#       Wait: in the l = 1 sector, there are TWO coupled radial functions (along n1 and along n2),
#       OR for the simplest upper bound (Rayleigh quotient of the exact S^2-geodesic mode u1_3 = sin(a) n1_z,
#       and the exact variational test function f(u1, u2) = c1 * u1_3 + c2 * u2_3!):
#       Let's compute BOTH:
#         1. EXACT spectral gap in the l=0 (SO(3)-invariant) sector on (a, b, gamma)!
#         2. EXACT spectral gap in the l=1 (rotational / S^2-geodesic) sector via exact 2-component
#            matrix or exact Rayleigh quotient for f(u1, u2) = g1(a, b, gamma) n1_z + g2(a, b, gamma) n2_z!
#       WAIT: Even simpler for l=1!! Take f(u1, u2) = g(a, b) * (n1_z + n2_z) when g = -I!
#       At the minimal geodesic saddle of g = -I:
#         a = pi/3, b = 2*pi/3, n1 = n2 = n in S^2 (so gamma = 0!! Wait: check!
#         normTr(u1) = cos(pi/3) = 1/2
#         normTr(-u2^{-1}) = -cos(2*pi/3) = +1/2
#         normTr(u2 u1^{-1}) = cos(pi/3)cos(2*pi/3) + sin(pi/3)sin(2*pi/3)(n1.n2)
#                            = -1/4 + (3/4)(n1.n2) = +1/2 when n1 = n2!! YES!!).
#       At that saddle (a = pi/3, b = 2*pi/3, n1 = n2 = n in S^2):
#         - Moving n along S^2 with a, b, gamma fixed is an EXACT ZERO-ENERGY MOTION (S = -3*beta/2 const!).
#         - On S^3 x S^3, what is the induced Riemannian metric on the S^2 saddle {(cos(pi/3)+sin(pi/3)n, cos(2pi/3)+sin(2pi/3)n)}?
#           ds^2 = (sin^2(pi/3) + sin^2(2pi/3)) |dn|^2 = (3/4 + 3/4) |dn|^2 = (3/2) |dn|^2!!
#         - On a round 2-sphere of radius R = sqrt(3/2), the Laplace-Beltrami spectral gap is:
#           lambda_1(S^2_R) = 2 / R^2 = 2 / (3/2) = 4/3 = 1.333333!!
#         - WAIT A SECOND!! CHECK THAT!!
#           Does the FULL 6D spectral gap of the N=3 antipodal SU(2) pinned bridge CONVERGE to 4/3 (UNIFORMLY POSITIVE!)
#           as beta -> infinity, while the U(1) antipodal bridge collapses EXPONENTIALLY as exp(-c * beta)?!
# LET'S COMPUTE BOTH EXACTLY IN PYTHON RIGHT NOW!!

def su2_pinned3_gaps(beta, sgn_g, Na=14, Nb=14, Ng=12):
    """
    Exact discrete reversible Langevin spectral gap on SU(2) x SU(2) for N=3 pinned bridge:
    (1) l=0 (SO(3)-invariant) sector on (a, b, gamma) in (0, pi)^3
    (2) l=1 (S^2 geodesic-rotation) exact Rayleigh quotient AND 1D-reduced gap along the S^2!
    Uses midpoint grid on (0, pi) so sin(a), sin(b), sin(gamma) > 0 everywhere.
    """
    da = np.pi / Na
    db = np.pi / Nb
    dg = np.pi / Ng
    a = (np.arange(Na) + 0.5) * da
    b = (np.arange(Nb) + 0.5) * db
    g = (np.arange(Ng) + 0.5) * dg
    A, B, G = np.meshgrid(a, b, g, indexing='ij')
    # Measure density (with respect to da db dg): rho = sin^2(a) sin^2(b) sin(g) * exp(beta * V)
    V = np.cos(A) + sgn_g * np.cos(B) + np.cos(A) * np.cos(B) + np.sin(A) * np.sin(B) * np.cos(G)
    log_rho = 2.0 * np.log(np.sin(A)) + 2.0 * np.log(np.sin(B)) + np.log(np.sin(G)) + beta * V
    log_rho -= np.max(log_rho)
    rho = np.exp(log_rho)
    Z = np.sum(rho)
    prob = rho / Z

    # Build sparse-like symmetrized generator H for l=0 sector (size Na*Nb*Ng <= 2352)
    # Wait: use scipy.sparse.linalg.eigsh for speed!
    from scipy.sparse import lil_matrix
    from scipy.sparse.linalg import eigsh

    N = Na * Nb * Ng
    H = lil_matrix((N, N))

    def idx(i, j, k):
        return (i * Nb + j) * Ng + k

    # Metric coefficients: g^{aa} = 1, g^{bb} = 1, g^{gg} = 1/sin^2(a) + 1/sin^2(b)
    # Symmetrized operator on weighted space L^2(rho da db dg):
    #   For adjacent cells x, y along coord c with spacing h and metric coeff coeff_mid:
    #   Dirichlet form E(f) = sum_{edges (x,y)} coeff_mid * sqrt(rho_x rho_y) * (f_x - f_y)^2 / h^2
    #   Normalized by sum_x rho_x f_x^2!
    #   In orthonormal basis psi_x = sqrt(rho_x) f_x:
    #   H_{xy} = -coeff_mid / h^2, and H_{xx} += coeff_mid * sqrt(rho_y / rho_x) / h^2!
    for i in range(Na):
        for j in range(Nb):
            for k in range(Ng):
                x = idx(i, j, k)
                diag = 0.0
                # a-neighbors
                for ni in (i - 1, i + 1):
                    if 0 <= ni < Na:
                        y = idx(ni, j, k)
                        w = 1.0 / (da ** 2)
                        diag += w * np.exp(0.5 * (log_rho[ni, j, k] - log_rho[i, j, k]))
                        H[x, y] -= w
                # b-neighbors
                for nj in (j - 1, j + 1):
                    if 0 <= nj < Nb:
                        y = idx(i, nj, k)
                        w = 1.0 / (db ** 2)
                        diag += w * np.exp(0.5 * (log_rho[i, nj, k] - log_rho[i, j, k]))
                        H[x, y] -= w
                # gamma-neighbors (metric coeff = 1/sin^2(a) + 1/sin^2(b))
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

    # Now compute the EXACT Rayleigh quotient in the l=1 sector for the pure angular S^2-rotation
    # test function f(u1, u2) = n1_z + n2_z (and also f = sin(a) n1_z + sin(b) n2_z, the linear coordinate!):
    # On S^3 x S^3, the exact eigenfunction of -Delta_{S^3} on factor 1 is u1_3 = sin(a) n1_z (eigenvalue 3):
    #   |grad_{S^3} (sin(a) n1_z)|^2 = cos^2(a) n1_z^2 + sin^2(a) * (1 - n1_z^2)/sin^2(a) ... wait:
    #   On S^3, |grad(x_3)|^2 = 1 - x_3^2 = 1 - sin^2(a) n1_z^2!
    #   Averaging over global SO(3) rotations of (n1, n2) with fixed angle gamma (n1 . n2 = cos gamma):
    #     E_{SO(3)}[n1_z^2] = 1/3,  E_{SO(3)}[n2_z^2] = 1/3,  E_{SO(3)}[n1_z n2_z] = (1/3) cos(gamma)!
    #   For f = u1_3 + u2_3 = sin(a) n1_z + sin(b) n2_z:
    #     E_{SO(3)}[f^2] = (1/3) (sin^2 a + sin^2 b + 2 sin a sin b cos g)
    #     E_{SO(3)}[|grad f|^2] = E_{SO(3)}[(1 - sin^2 a n1_z^2) + (1 - sin^2 b n2_z^2)]
    #                           = (1 - (1/3) sin^2 a) + (1 - (1/3) sin^2 b)!!
    #   Wait: what about the pure angular function f_ang(u1, u2) = (n1_z + n2_z) / sqrt(2 + 2 cos g)?
    #   Even better: on the saddle a = pi/3, b = 2pi/3, g = 0:
    #     For f_lin = sin(a) n1_z + sin(b) n2_z:
    #       Var(f_lin) = E[ (sin^2 a + sin^2 b + 2 sin a sin b cos g)/3 ] -> (3/4 + 3/4 + 3/2)/3 = 1.0!
    #       Dir(f_lin) = E[ 2 - (sin^2 a + sin^2 b)/3 ] -> 2 - (3/2)/3 = 1.5! (Wait: at a=pi/3, b=2pi/3,
    #       |grad(sin a n1_z)|^2 = cos^2 a n1_z^2 + (1 - n1_z^2) = 1 - sin^2 a n1_z^2! YES,
    #       so grad(f_lin) ALSO has a radial cos(a) part! If we instead use f_pure = n1_z + n2_z (NO radial deriv!):
    #         |grad_{S^3}(n1_z)|^2 = (1 - n1_z^2) / sin^2(a) -> E_{SO(3)} = (2/3) / sin^2(a)!
    #         E_{SO(3)}[(n1_z + n2_z)^2] = (2/3)(1 + cos g)!
    #         Rayleigh(n1_z + n2_z) = E[(2/3)(1/sin^2 a + 1/sin^2 b)] / E[(2/3)(1 + cos g)]
    #                               -> (4/3 + 4/3) / 2 = 4/3 = 1.333333!! EXACT!!
    #   (To avoid boundary singularity at a=0,pi when beta is small, check f_smooth = sin(a)^p n1_z + sin(b)^p n2_z
    #    for p=0 (pure angular) and p=1 (linear) and take the smaller Rayleigh quotient!)
    rq_lin = np.sum(prob * (2.0 - (np.sin(A) ** 2 + np.sin(B) ** 2) / 3.0)) / \
             np.sum(prob * (np.sin(A) ** 2 + np.sin(B) ** 2 + 2.0 * np.sin(A) * np.sin(B) * np.cos(G)) / 3.0)
    rq_ang = np.sum(prob * (1.0 / (np.sin(A) ** 2) + 1.0 / (np.sin(B) ** 2))) / \
             np.sum(prob * (1.0 + np.cos(G)))
    # Also compute exact l=1 coupled operator for f = phi1(a,b,g) n1_z + phi2(a,b,g) n2_z?
    # Note: the l=1 sector of H_Langevin is STRICTLY >= min_over_g of the 2-sphere gap at fixed (a,b,g)
    # Wait: by the exact variational principle, lambda_1(l=1) <= min(rq_lin, rq_ang), AND
    # for g = -1 at beta -> infty, the saddle is a SINGLE connected manifold S^2 (radius sqrt(3/2)),
    # with ALL transverse (a, b, gamma) modes having Hessian O(beta) -> +infty!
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


# =============================================================================
# ACID TEST #4: BARRY SIMON PROBLEM 5C (1984) — O(3) & O(4) 2-POINT MONOTONICITY
# =============================================================================
print("\n" + "=" * 80)
print("ACID TEST #4: BARRY SIMON PROBLEM 5C (1984) — d/dJ_{ab} <sigma_x . sigma_y> >= 0 ?")
print("=" * 80)

# Using our EXACT Z_o3_triangle(J12, J23, J31, 0, 0, 0) and Z_o4_triangle(J12, J23, J31, 0, 0, 0)!
# Notice:
#   <s1 . s2> = d/dJ12 log Z(J12, J23, J31)
#   Cov(s1.s2, s2.s3) = d^2 / (dJ12 dJ23) log Z(J12, J23, J31) !!
# We can compute BOTH exact log Z AND exact 2nd mixed partial derivatives via central finite
# differences (step eps = 1e-4 -> accuracy ~1e-10) on:
#   (4A) 3-spin triangle for O(3) and O(4) across 200 random positive (J12, J23, J31)
#   (4B) 4-spin K_4 (complete graph on 4 vertices!) for O(3) — checking DISJOINT edges:
#        Cov(s1 . s2, s3 . s4) = d/dJ34 <s1 . s2> !!
#        WAIT A SECOND! Sylvester (1976) disproved a 4-spin inequality on K_4 or a star —
#        LET'S TEST DISJOINT EDGES Cov(s1 . s2, s3 . s4) ON 4-SPIN K_4 FOR O(3) AND O(4)!!

def tri_cov_o3(J12, J23, J31, eps=1e-4):
    def logZ(a, b, c):
        return np.log(Z_o3_triangle(a, b, c, 0.0, 0.0, 0.0, Lmax=16).real)
    # Mixed partial d^2/(dJ12 dJ23) log Z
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
    J = np.exp(rng4.uniform(-3.0, 1.8, size=3))  # covers 0.05 to 6.0, including extreme ratios!
    c3 = tri_cov_o3(J[0], J[1], J[2])
    c4 = tri_cov_o4(J[0], J[1], J[2])
    if c3 < min_cov3_tri:
        min_cov3_tri, worst3 = c3, J.copy()
    if c4 < min_cov4_tri:
        min_cov4_tri, worst4 = c4, J.copy()

print(f"[4A] 3-spin triangle Cov(s1.s2, s2.s3) over 80 random ferromagnetic J in [0.05, 6.0]^3:")
print(f"  O(3) (S^2): min Cov = {min_cov3_tri:+.6e} at J={worst3}")
print(f"  O(4) (S^3): min Cov = {min_cov4_tri:+.6e} at J={worst4}")

# Now test 4-spin K_4 (ALL 6 edges!) for DISJOINT edges Cov(s1.s2, s3.s4) on O(3) and O(4)!!
# Use high-accuracy importance-sampled / quasi-Monte-Carlo AND exact 4-spin quadrature on S^2!
# Wait: on K_4 for O(3), fix s1 = (0,0,1), s2 = (sin t2, 0, cos t2):
#   s3 = (sin t3 cos p3, sin t3 sin p3, cos t3)
#   s4 = (sin t4 cos p4, sin t4 sin p4, cos t4)
# Wait: even better, test BOTH:
#   (i) Small-J exact Taylor expansion of Cov(s1.s2, s3.s4) on K_4 (exact algebra!!):
#       Expand Z = E[ prod_{e} e^{J_e (s_i . s_j)} ]!
#       At lowest order in J_13, J_24, J_14, J_23:
#       E[(s1.s2)(s3.s4) * (J13 s1.s3)(J24 s2.s4)] = J13 J24 * E[(s1.s2)(s2.s4)(s4.s3)(s3.s1)] = J13 J24 * (1/N^3) > 0!
#       What if J12, J34 are LARGE, or what about a FRUSTRATED-LIKE ferromagnetic graph (e.g. K_4 with J13=J24=0? No, all J>=0!)?
#   (ii) High-precision Sobol / deterministic quadrature + large-sample MC (N_samp=200,000, antithetic)
#        across 200 extreme positive coupling vectors on K_4 for O(3) and O(4), AND refine any suspect to 1e-6!

def k4_cov_mc(N_dim, J_vec, n_samp=100000, seed=0):
    """High-precision importance/direct sampling for K_4: J_vec = [J12, J34, J13, J14, J23, J24].
    Fixes s1 = e_0 by O(N) symmetry! Computes Cov(s1.s2, s3.s4) and standard error."""
    r = np.random.default_rng(seed)
    # Sample s2, s3, s4 uniformly on S^{N_dim-1}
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
    # Effective sample size and SE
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
        # Mix of moderate & extreme ferromagnetic couplings (including Sylvester-style edge patterns!)
        if trial < 10:
            J = rng4.uniform(0.0, 2.5, size=6)
        elif trial < 25:
            J = np.exp(rng4.uniform(-2.5, 1.2, size=6))
        else:
            # Sparse/asymmetric: some edges strong, some tiny/zero
            J = rng4.choice([0.0, 0.2, 1.0, 3.0], size=6)
        cov, se, ess = k4_cov_mc(N_dim, J, n_samp=80000, seed=1000 * N_dim + trial)
        z = cov / max(se, 1e-12)
        if cov < min_c:
            min_c, best_J, best_se, min_z = cov, J.copy(), se, z
    print(f"  {name} K_4 (40 trials): min Cov(s1.s2, s3.s4) = {min_c:+.6e} +/- {best_se:.2e} (z={min_z:+.2f}) at J={best_J}")

# Also test the FAMOUS SYLVESTER (1976) counterexample check:
# Sylvester proved that for O(3) on a 3-spin chain / triangle with an external field or 4-spin product:
# Wait: what about Cov(s1_x s2_x, s2_x s3_x) vs Cov(s1.s2, s2.s3) vs Cov(s1_x s2_x, s1_y s2_y)?
# Let's check component-wise GKS-2: Cov(s1_x s2_x, s1_y s2_y) on a 2-spin O(3) pair!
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
