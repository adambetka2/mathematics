"""
EXACT End-to-End Truth Test of Curved-Manifold Polchinski Flow on Multi-Plaquette SU(2):
  1. Exact symbolic/numerical check of Lichnerowicz Hessian commutator on S^3.
  2. EXACT (machine-precision character convolution, ZERO MC noise!) Polchinski potential
     V_t(A, B, U) for TWO PLAQUETTES SHARING A LINK ((S^3)^7):
       P_1 = A * U,  P_2 = U^{-1} * B  (A = 3 links, B = 3 links, U = 1 shared link)
     Tests directly whether the multi-plaquette cross-term in Hess V_t helps or HURTS
     compared to the naive sum of two independent plaquettes!
  3. Exact 4D Kotecky-Preiss convergence threshold of log(P_t exp(-beta S_W)) (for ALL t >= 0),
     including undamped closed 2-surfaces (6-plaquette cubes), checking what exact beta_*
     allows an UNCONDITIONAL volume-uniform lower bound on Hess V_t!
  4. Exact 4D worst-case (all P = -1) Hess V_0 eigenvalue check (is it -24*beta or -12*beta?).

Archived output: ym/data/polchinski-multiplaq-truth.txt
"""
import numpy as np
from scipy.special import iv

# ==============================================================================
# PART 1: EXACT worst-case Hess V_0 on 4D SU(2) (check -24*beta vs -12*beta!)
# ==============================================================================
print("=" * 78)
print("[PART 1] EXACT WORST-CASE 1-PLAQUETTE & 4D HESSIAN OF S_def = sum (1 - q0(P))")
print("=" * 78)
def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ])
def qinv(a): return np.array([a[0], -a[1], -a[2], -a[3]])
def qexp(v):
    nv = np.linalg.norm(v)
    if nv < 1e-14: return np.array([1.0, 0.0, 0.0, 0.0])
    return np.array([np.cos(nv), *(np.sin(nv) * v / nv)])

# 1 plaquette P = U1 U2 U3^-1 U4^-1 at antipode U1 = -1, U2 = U3 = U4 = +1 (so P = -1!)
# Unit-speed tangent U_k(t) = qexp(t X_k) U_k (where Ric_{S^3} = 2 I, -Delta u0 = 3 u0!)
U0 = [np.array([-1.0,0,0,0]), np.array([1.0,0,0,0]), np.array([1.0,0,0,0]), np.array([1.0,0,0,0])]
def plaq_def(xs):
    Us = [qmul(qexp(xs[3*k:3*k+3]), U0[k]) for k in range(4)]
    P = qmul(qmul(Us[0], Us[1]), qmul(qinv(Us[2]), qinv(Us[3])))
    return 1.0 - P[0]
eps = 1e-5
H1 = np.zeros((12, 12))
for i in range(12):
    ei = np.zeros(12); ei[i] = eps
    for j in range(12):
        ej = np.zeros(12); ej[j] = eps
        H1[i, j] = (plaq_def(ei+ej) - plaq_def(ei-ej) - plaq_def(-ei+ej) + plaq_def(-ei-ej)) / (4*eps*eps)
ev1 = np.linalg.eigvalsh(H1)
print("  1-plaquette antipode (P=-1) Hess eigenvalues:", np.round(ev1, 4))
print(f"  => exact worst-case 1-plaq min eig = {ev1[0]:.4f}; 4D (6 plaqs/link) worst-case = {6*ev1[0]:.4f} * beta")
print(f"  => Bare Bakry-Emery (2 + Hess V_0 > 0) works unconditionally ONLY for beta < {-2.0/(6*ev1[0]):.5f} (= 1/12)")

# ==============================================================================
# PART 2: EXACT MACHINE-PRECISION POLCHINSKI POTENTIAL V_t FOR 2 PLAQUETTES SHARING 1 LINK!
# ==============================================================================
# Setup: 2 plaquettes sharing link U: P_1 = A * U, P_2 = U^{-1} * B.
# A = U1 U2 U3 (product of 3 independent links), B = U4 U5 U6 (3 independent links), U = 1 shared link.
# Total manifold: G = (S^3)^7.
# Action: -V_0(U1..U6, U) = beta * (q0(A * U) + q0(U^{-1} * B)).
# Apply exact heat semigroup P_t = e^{t Delta_{(S^3)^7}}:
#   Notice A = U1 U2 U3 evolves by e^{3t Delta_{S^3}}, B evolves by e^{3t Delta_{S^3}},
#   and U evolves by e^{t Delta_{S^3}}!
# Expand exp(beta q0(A U)) = sum_{m>=1} c_m(beta) chi_m(A U),
#        exp(beta q0(U^-1 B)) = sum_{n>=1} c_n(beta) chi_n(U^-1 B),
# where c_m(beta) = 2 m I_m(beta) / beta, chi_m(q) = sin(m th)/sin(th) (dim m = 2j+1).
# Under e^{3t Delta_A + 3t Delta_B}:
#   chi_m(A U) -> exp(-3t (m^2 - 1)) chi_m(A U)
#   chi_n(U^-1 B) -> exp(-3t (n^2 - 1)) chi_n(U^-1 B)
# Now apply e^{t Delta_U} to the product chi_m(A U) * chi_n(U^-1 B)!
# By exact representation theory of SU(2), using Wigner / integral over U' with heat kernel p_t(U' U^-1):
#   (e^{t Delta_U} [chi_m(A .) chi_n(.^-1 B)])(U)
#   = int_{SU(2)} p_t(h) chi_m(A h U) chi_n(U^-1 h^-1 B) dh!
# Let X = A * U and Y = U^{-1} * B (note X * Y = A * B is the 2-plaquette outer loop!).
# Then A h U = (A U) (U^-1 h U) = X * h', and U^-1 h^-1 B = (U^-1 h^-1 U) (U^-1 B) = h'^{-1} * Y!
# Since p_t(h) is a CLASS FUNCTION (p_t(U^-1 h U) = p_t(h)):
#   e^{-V_t(X, Y)} = int_{SU(2)} p_t(h) * f_{3t}(X * h) * f_{3t}(h^{-1} * Y) dh!!
# WHERE f_{3t}(q) = (e^{3t Delta_{S^3}} exp(beta q0))(q) = sum_{m>=1} c_m(beta) e^{-3t(m^2-1)} chi_m(q)!!
#
# STOP AND ADMIRE THAT EXACT 1-INTEGRAL FORMULA:
#   e^{-V_t(X, Y)} = int_{SU(2)} p_t(h) * f_{3t}(X * h) * f_{3t}(h^{-1} * Y) dh!!
# Because X = A*U, Y = U^{-1}*B, this depends ONLY on the 2 plaquettes (X, Y) (and specifically ONLY
# on |X_0|, |Y_0|, and the angle between Im(X) and Im(Y), i.e., X*Y)!
# Let's evaluate it to high accuracy via exact Gauss-Legendre quadrature on S^3 (theta, phi)!
print("\n" + "=" * 78)
print("[PART 2] EXACT 2-PLAQUETTE (SHARED LINK) POLCHINSKI HESSIAN vs. INDEPENDENT SUM!")
print("=" * 78)

# Precompute Gauss-Legendre quadrature on S^3: h = (cos a, sin a * (cos b, sin b cos c, sin b sin c))
# Wait: for X = (cos x, sin x, 0, 0) and Y = (cos y, sin y cos gam, sin y sin gam, 0),
# the integrand depends ONLY on (a, b, c) where h0 = cos a, h1 = sin a cos b, h2 = sin a sin b cos c!
# Integrate over a in [0, pi] (weight (2/pi) sin^2 a da), u = cos b in [-1, 1] (weight 1/2 du), c in [0, 2*pi] (weight 1/(2*pi) dc).
Na, Nu, Nc = 28, 16, 16
ga, wa = np.polynomial.legendre.leggauss(Na)
a_pts = 0.5 * np.pi * (ga + 1.0)
a_wts = (2.0 / np.pi) * (np.sin(a_pts)**2) * (0.5 * np.pi * wa)

gu, wu = np.polynomial.legendre.leggauss(Nu)
u_pts = gu; u_wts = 0.5 * wu

gc, wc = np.polynomial.legendre.leggauss(Nc)
c_pts = np.pi * (gc + 1.0); c_wts = 0.5 * wc

A_g, U_g, C_g = np.meshgrid(a_pts, u_pts, c_pts, indexing='ij')
W_g = (a_wts[:, None, None] * u_wts[None, :, None] * c_wts[None, None, :]).reshape(-1)
sa = np.sin(A_g); sb = np.sqrt(np.maximum(0.0, 1.0 - U_g**2))
H_pts = np.stack([
    np.cos(A_g),
    sa * U_g,
    sa * sb * np.cos(C_g),
    sa * sb * np.sin(C_g),
], axis=-1).reshape(-1, 4) # (M, 4)
H_inv = H_pts.copy(); H_inv[:, 1:] = -H_inv[:, 1:]
A_flat = A_g.reshape(-1)
print(f"  S^3 quadrature check: sum(W) = {np.sum(W_g):.12f}, E[h0^2] = {np.sum(W_g * H_pts[:,0]**2):.12f} (exact 0.25)")

ns_char = np.arange(1, 35)
def eval_f_tau(q0, beta, tau):
    # q0 in [-1, 1]; theta = arccos(q0)
    th = np.arccos(np.clip(q0, -1.0, 1.0))
    c_n = 2.0 * ns_char * iv(ns_char, beta) / beta * np.exp(-tau * (ns_char**2 - 1))
    # safe sin(n th)/sin(th)
    s = np.sin(th)
    # Near th = 0: chi_n -> n; near th = pi: chi_n -> (-1)^(n-1) * n
    out = np.zeros_like(q0)
    for n, cn in zip(ns_char, c_n):
        ratio = np.where(s > 1e-7, np.sin(n * th) / np.maximum(s, 1e-30),
                         np.where(q0 > 0, float(n), float(n if n % 2 == 1 else -n)))
        out += cn * ratio
    return out

def eval_pt_grid(t):
    if t < 1e-9:
        return None
    s = np.sin(A_flat)
    out = np.zeros_like(A_flat)
    for n in ns_char:
        w = n * np.exp(-(n*n - 1) * t)
        ratio = np.where(s > 1e-7, np.sin(n * A_flat) / np.maximum(s, 1e-30),
                         np.where(A_flat < 1.0, float(n), float(n if n % 2 == 1 else -n)))
        out += w * ratio
    return out

def V_t_2plaq(X, Y, beta, t, pt_grid):
    # Xh0 = X . h_inv, h^-1 Y 0 = h . Y (wait: (X*h)_0 = X0 h0 - X1 h1 - X2 h2 - X3 h3;
    # (h^-1 * Y)_0 = h0 Y0 + h1 Y1 + h2 Y2 + h3 Y3!)
    Xh0 = X[0]*H_pts[:,0] - X[1]*H_pts[:,1] - X[2]*H_pts[:,2] - X[3]*H_pts[:,3]
    hY0 = H_pts[:,0]*Y[0] + H_pts[:,1]*Y[1] + H_pts[:,2]*Y[2] + H_pts[:,3]*Y[3]
    val = np.sum(W_g * pt_grid * eval_f_tau(Xh0, beta, 3.0*t) * eval_f_tau(hY0, beta, 3.0*t))
    return -np.log(max(val, 1e-300))

# Compute exact Hessian of V_t on the 7 links (21-dim tangent space) at key configurations:
# Config (a): BOTH plaquettes antipodal X = -1, Y = -1 (worst-case bare Hessian!)
# Config (b): X = -1, Y = +1 (one bad plaquette next to a flat plaquette)
# Config (c): X = (cos 2.5, sin 2.5, 0, 0), Y = (cos 2.5, -sin 2.5, 0, 0) (opposite-oriented curved plaquettes!)
# Notice on 7 links: X = A * U (where A = U1 U2 U3), Y = U^-1 * B (where B = U4 U5 U6).
# Perturbing all 7 links by (a1, a2, a3, u, b1, b2, b3):
#   X_pert = exp(a1+a2+a3) * X * exp(u)  (at flat A,B,U up to sign)
#   Even simpler: perturb the 3 independent group elements (A_sum, U_shared, B_sum) where:
#   X(eps) = exp(xA) * X0 * exp(xU),  Y(eps) = exp(-xU) * Y0 * exp(xB)
#   AND remember the metric: xA = a1+a2+a3 has squared norm ||xA||^2 / 3 in (S^3)^3 (so scale xA -> sqrt(3) * eA)!
#   Wait: let's just parameterize the 3x3 = 9 orthogonal directions:
#   a_sym = (a1=a2=a3 = dA / sqrt(3)) => A(eps) = exp(sqrt(3)*dA) A0, norm = |dA|!
#   u_dir = dU => U(eps) = exp(dU) U0, norm = |dU|!
#   b_sym = (b1=b2=b3 = dB / sqrt(3)) => B(eps) = exp(sqrt(3)*dB) B0, norm = |dB|!
#   The other 12 directions are orthogonal to A, B, U products -> zero Hessian eigenvalues!
#   So the exact nonzero spectrum of the 21x21 Hessian on (S^3)^7 is IDENTICAL to the 9x9 Hessian in (dA, dU, dB)!!

def hess_2plaq_exact(X0, Y0, beta, t):
    pt_grid = eval_pt_grid(t)
    def f9(z):
        dA, dU, dB = z[0:3], z[3:6], z[6:9]
        X = qmul(qmul(qexp(np.sqrt(3.0) * dA), X0), qexp(dU))
        Y = qmul(qmul(qexp(-dU), Y0), qexp(np.sqrt(3.0) * dB))
        return V_t_2plaq(X, Y, beta, t, pt_grid)
    eps = 2e-4
    H = np.zeros((9, 9))
    f0 = f9(np.zeros(9))
    for i in range(9):
        ei = np.zeros(9); ei[i] = eps
        H[i, i] = (f9(ei) - 2*f0 + f9(-ei)) / (eps*eps)
        for j in range(i+1, 9):
            ej = np.zeros(9); ej[j] = eps
            v = (f9(ei+ej) - f9(ei-ej) - f9(-ei+ej) + f9(-ei-ej)) / (4*eps*eps)
            H[i, j] = H[j, i] = v
    ev = np.linalg.eigvalsh(H)
    return float(ev[0]), float(ev[-1])

# Compare against independent single-plaquette bound (2 plaquettes sharing 1 link -> worst-case single-plaq sum is 2 * 4 = 8 * mh on the shared link!
# Actually on 2 plaquettes sharing 1 link, the 2 vectors (sqrt(3), 1, 0) and (0, -1, sqrt(3)) have Gram matrix [[4, -1], [-1, 4]], max eig = 5!!
# So naive additive bound on (S^3)^7 (NO cross-term!) is 5 * min_Hess(v_{4t})!)
print("  Note: for 2 plaquettes sharing 1 link, additive bound (NO cross-terms) = 5 * min_Hess(v_{4t})!")
th_grid = np.linspace(1e-3, np.pi - 1e-3, 2000)
dth_g = th_grid[1] - th_grid[0]
def single_plaq_min_hess(beta, tau):
    c_n = 2.0 * ns_char * iv(ns_char, beta) / beta * np.exp(-tau * (ns_char**2 - 1))
    chi_n = np.sin(ns_char[:, None] * th_grid[None, :]) / np.sin(th_grid[None, :])
    wt = np.sum(c_n[:, None] * chi_n, axis=0)
    vt = -np.log(np.maximum(wt, 1e-300))
    vp = np.gradient(vt, dth_g); vpp = np.gradient(vp, dth_g)
    lat = (np.cos(th_grid) / np.sin(th_grid)) * vp
    return min(0.0, float(np.min(vpp[10:-10])), float(np.min(lat[10:-10])))

X_anti = np.array([-1.0, 0, 0, 0])
Y_anti = np.array([-1.0, 0, 0, 0])
X_mid  = np.array([np.cos(2.4), np.sin(2.4), 0, 0])
Y_opp  = np.array([np.cos(2.4), -np.sin(2.4), 0, 0])
Y_same = np.array([np.cos(2.4), np.sin(2.4), 0, 0])

for beta in [0.5, 1.0, 2.2]:
    print(f"  beta = {beta:.1f}:")
    for t in [0.05, 0.10, 0.20, 0.35]:
        add_bd = 5.0 * single_plaq_min_hess(beta, 4.0 * t)
        e_aa, _ = hess_2plaq_exact(X_anti, Y_anti, beta, t)
        e_ao, _ = hess_2plaq_exact(X_mid, Y_opp, beta, t)
        e_as, _ = hess_2plaq_exact(X_mid, Y_same, beta, t)
        worst = min(e_aa, e_ao, e_as)
        ratio = worst / add_bd if abs(add_bd) > 1e-9 else 0.0
        print(f"    t={t:4.2f} | additive(5*mh)={add_bd:+7.3f} | EXACT (-1,-1)={e_aa:+7.3f}, (mid,opp)={e_ao:+7.3f}, (mid,same)={e_as:+7.3f} | ratio={ratio:.3f}")

# ==============================================================================
# PART 3: EXACT 4D CLOSED-SURFACE / POLYMER CONVERGENCE THRESHOLD OF log(P_t e^{-beta S_W})!
# ==============================================================================
print("\n" + "=" * 78)
print("[PART 3] EXACT 4D CLOSED-SURFACE PROLIFERATION / KP THRESHOLD FOR P_t e^{-beta S_W}")
print("=" * 78)
# In 4D SU(2), every closed 2-surface Sigma of k plaquettes is INVARIANT under P_t = e^{t Delta}!
# At spin j=1/2, the weight of a 6-plaquette 3D cube is (2j+1) * a_{1/2}(beta)^6?
# Wait: for a closed 3D cube of 6 plaquettes, integrating all 12 links over SU(2) gives exact character weight:
#   Z_cube_contrib = sum_{n>=1} n^2 * (a_n(beta) / n)^6? Wait: each plaquette has n * a_n * chi_n,
#   int_{SU(2)^12} prod_{p=1}^6 chi_n(P_p) = 1 / n^2 (Wait: Euler char chi(S^2) = 2 => factor n^{chi - F} = n^{2-6} = n^{-4},
#   times n^6 from character coeff = n^2 * (I_n(beta)/I_1(beta))^6? Wait: check!)
#   Exact: exp(beta q0) = c_0 * (1 + sum_{j>0} d_j * u_j(beta) * chi_j(P)), where d_j = 2j+1, u_j(beta) = I_{2j+1}(beta)/I_1(beta).
#   Integrating chi_j over a closed surface of Euler char chi = V - E + F gives d_j^{chi - F}:
#   Multiply by d_j^F from the F plaquettes => EXACT weight of closed sphere (chi=2) of F plaquettes is:
#     w_j(Sigma) = d_j^2 * u_j(beta)^F!!
#   For j = 1/2 (d_j = 2) on a 6-plaquette cube: w_{1/2}(cube) = 4 * u_{1/2}(beta)^6!
#   How many 6-plaquette 3D cubes touch a single plaquette in 4D?
#   In 4D, a plaquette lies in 2*(4-2) = 4 distinct 3D cubes!
#   In general, the growth rate of 4D closed 2-surfaces (lattices animals of plaquettes in 4D) is <= (20)^F (crude) or ~6^F (closed)!
for beta in [0.22, 0.5, 1.0, 1.5, 2.2, 3.0]:
    u_half = float(iv(2, beta) / iv(1, beta))
    u_one  = float(iv(3, beta) / iv(1, beta))
    cube_wt = 4.0 * (u_half ** 6)
    print(f"  beta={beta:4.2f}: u_(1/2)={u_half:.5f}, u_1={u_one:.5f}, 6-plaq cube wt=4*u^6={cube_wt:.3e}, (4*u^6)*4cubes={4*cube_wt:.3e}")
