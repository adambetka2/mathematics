#!/usr/bin/env -S uv run python
"""
Next-Gen 4D SU(2) vs U(1) Shootout:
  Probe 1: Exact Peter-Weyl / Spin-Network Schwinger-Dyson (Makeenko-Migdal) Contraction
           across ALL spins j = 1/2, 1, 3/2, ..., 6 on literal 4D SU(2) vs U(1),
           including L^inf / operator-norm / covariance-splitting falsification checks!
  Probe 2: Exact 4D Migdal-Kadanoff / Tomboulis RP Decimation Flow (SU(2) vs U(1))
           for beta in [0.2, 6.0], checking exact O(1/beta^2) drift and the Tomboulis r-gap!
  Probe 3: Yang-Mills Gradient Flow / Polchinski Smoothing of Hessian + O'Neill-GTG
           curvature on literal 4D SU(2) vs U(1) lattices at beta = 0.5, 1.0, 2.2!
"""
import math
import numpy as np
from scipy.special import iv  # Modified Bessel I_v(x)

np.random.seed(42)

print("=" * 80)
print("PROBE 1: EXACT PETER-WEYL / SPIN-NETWORK SCHWINGER-DYSON CONTRACTION (4D SU(2) vs U(1))")
print("=" * 80)

# On SU(2) = S^3 with normalized Haar measure and left-invariant vector fields X_1, X_2, X_3
# (matching master_loop_polchinski_push: (d/ds)|_0 f(exp(s e_a) u) where e_a = i,j,k):
#   -Delta u_0 = 3 u_0   =>   -Delta chi_j = 4 j(j+1) chi_j.
# Wait: let's verify exact normalization directly by numerical differentiation on SU(2)!

def qmul(p, q):
    return np.array([
        p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
        p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2],
        p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1],
        p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0],
    ])

def qconj(p):
    return np.array([p[0], -p[1], -p[2], -p[3]])

def rand_su2():
    v = np.random.randn(4)
    return v / np.linalg.norm(v)

def su2_to_2x2(u):
    return np.array([[u[0] + 1j*u[3], u[2] + 1j*u[1]],
                     [-u[2] + 1j*u[1], u[0] - 1j*u[3]]], dtype=complex)

def wigner_D(two_j, u):
    """Exact unitary (2j+1)x(2j+1) Wigner D^j(u) matrix via symmetric tensor power of C^2."""
    M = su2_to_2x2(u)
    a, b = M[0, 0], M[0, 1]
    c, d = M[1, 0], M[1, 1]
    n = two_j
    dim = n + 1
    D = np.zeros((dim, dim), dtype=complex)
    # Basis e_k = x^{n-k} y^k / sqrt((n-k)! k!), k = 0..n
    fact = [math.factorial(k) for k in range(n + 1)]
    for k in range(dim):
        # (a x + c y)^{n-k} (b x + d y)^k
        # Expand in x^{n-m} y^m
        for r in range(n - k + 1):
            for s in range(k + 1):
                m = (n - k - r) + (k - s)  # power of y
                if 0 <= m <= n:
                    # Wait: x power is r + s, y power is n - (r + s)
                    m_y = n - (r + s)
                    coeff = (math.comb(n - k, r) * (a**r) * (c**(n - k - r)) *
                             math.comb(k, s) * (b**s) * (d**(k - s)))
                    norm_ratio = math.sqrt((fact[n - m_y] * fact[m_y]) / (fact[n - k] * fact[k]))
                    D[m_y, k] += coeff * norm_ratio
    return D

def su2_rot(a, s):
    # exp(s * e_a) in S^3: cos(s) + sin(s) e_a
    v = np.zeros(4)
    v[0] = math.cos(s)
    v[a] = math.sin(s)
    return v

def lap_and_grad_dot(two_j, u, S):
    """Numerically verify -Delta D^j(u) and <grad D^j(u), grad u_0(u S)> on S^3."""
    eps = 1e-5
    D0 = wigner_D(two_j, u)
    lap = np.zeros_like(D0)
    gdot = np.zeros_like(D0)
    for a in (1, 2, 3):
        up = qmul(su2_rot(a, eps), u)
        um = qmul(su2_rot(a, -eps), u)
        Dp = wigner_D(two_j, up)
        Dm = wigner_D(two_j, um)
        lap += (Dp - 2*D0 + Dm) / (eps**2)
        dD = (Dp - Dm) / (2*eps)
        du0 = (qmul(up, S)[0] - qmul(um, S)[0]) / (2*eps)
        gdot += dD * du0
    return -lap, gdot

# Check exact Casimir and exact Clebsch-Gordan decomposition of <grad D^j(u), grad u_0(u S)>!
# Since gdot(u, S) = sum_{a=1}^3 (X_a D^j(u)) (X_a u_0(u S)),
# let's project gdot(u, S) onto D^{j-1/2}(u) and D^{j+1/2}(u) and measure EXACT operator norm
# of the two operators A_-(S): H_j -> H_{j-1/2} and A_+(S): H_j -> H_{j+1/2} (or rather
# in the Schwinger-Dyson equation:
#   4j(j+1) E[Tr(D^j(U) R)] = beta * sum_{p=1}^6 E[Tr(gdot(U, S_p) R)]
# where Tr(A B) has |Tr(U_op R)| <= ||R||_1 * ||U_op||_op, OR for matrix entries |D^j_{ab}| <= 1!)
print("\n[1A] Exact Casimir & Spin-j Schwinger-Dyson Single-Staple Operator Norm (Schatten-inf / matrix-entry):")
u_test = rand_su2()
S_test = rand_su2()
for two_j in range(1, 9):
    j = two_j / 2.0
    neg_lap, gdot = lap_and_grad_dot(two_j, u_test, S_test)
    D0 = wigner_D(two_j, u_test)
    casimir = np.real(np.vdot(D0, neg_lap) / np.vdot(D0, D0))
    # Compute exact pointwise spectral norm ||gdot(u, S)||_op / Casimir across 200 random (u, S)
    max_op = 0.0
    max_frob_normed = 0.0
    for _ in range(200):
        uu = rand_su2()
        SS = rand_su2()
        _, gd = lap_and_grad_dot(two_j, uu, SS)
        smax = np.linalg.svd(gd, compute_uv=False)[0]
        max_op = max(max_op, smax)
        # Frobenius normalized by sqrt(2j+1)
        max_frob_normed = max(max_frob_normed, np.linalg.norm(gd, 'fro') / math.sqrt(two_j + 1))
    # Also compute EXACT decomposition of gdot into D^{j-1/2} and D^{j+1/2} via product-rule identity:
    # 2 <grad D^j, grad u_0> = 4(j+1) P_{j-1/2}(D^j u_0) - 4j P_{j+1/2}(D^j u_0)
    # Wait: let's check the EXACT coefficient in terms of Wigner matrices D^{j+-1/2}(u)!
    # Notice: u_0(u S) = (1/2) Tr(u S) = (1/2) sum_{a,b} D^{1/2}_{ab}(u) S_{ba}.
    # For a single staple, there are 2 Clebsch-Gordan channels: j -> j-1/2 and j -> j+1/2.
    # For normalized matrix entries |D^j_{ab}| <= 1 (or trace-normalized |(1/(2j+1)) Tr(D^j R)| <= 1):
    # Let's check exact L^inf norm of the map in the dual (trace-normalized) spin-network basis!
    # Wait: 4j(j+1) * (1/(2j+1)) Tr(D^j(u) R) = beta * sum_{p=1}^6 (1/(2j+1)) Tr(gdot(u, S_p) R).
    # If we expand gdot(u, S) in trace-normalized irreps (1/(2j'+1)) Tr(D^{j'}(u) R'):
    # What is the EXACT sum of trace-norm ratios ||R_-||_1/(2j) * (2j/(2j+1)) + ||R_+||_1/(2j+2) * ((2j+2)/(2j+1))?
    # Let's check numerically for random unitary R of size (2j+1)x(2j+1)!
    # Wait: R can be ANY matrix with ||R||_1 <= 2j+1 (e.g., R = unitary, or rank-1 R = (2j+1)|v><w|!).
    # Test BOTH unitary R and rank-1 R!
    # Actually: for ANY matrix R with ||R||_1 <= 2j+1,
    # |(1/(2j+1)) Tr(gdot(u, S) R)| <= ||gdot(u, S)||_op!
    # WAIT: that bounds the INTEGRAND pointwise, NOT the expansion into spin-networks!
    # To get a recursive bound on |E[f]| <= alpha * sup |E[g]|, we MUST expand gdot(u, S) as a linear
    # combination of basis functions g_k with |E[g_k]| <= M, and sum the ABSOLUTE VALUES of coefficients!
    # Let's compute the EXACT L1 sum of operator-norm weights of the j -> j-1/2 and j -> j+1/2 channels!
    # By exact SU(2) representation theory:
    #   X_a D^j(u) = (2 * i * J_a^{(j)}) D^j(u)  (since exp(s e_a) = exp(s * i sigma_a) in SU(2)!)
    # Check: (2 i J_1)^2 + (2 i J_2)^2 + (2 i J_3)^2 = -4 J^2 = -4 j(j+1) I! Matches Casimir = 4j(j+1)!
    # And X_a u_0(u S) = (1/2) Tr(i sigma_a u S) = - (u S)_a!
    # So gdot(u, S) = sum_{a=1}^3 (2 i J_a^{(j)} D^j(u)) * (-(u S)_a)
    #               = - sum_{a=1}^3 (2 i J_a^{(j)}) D^j(u) * (1/2) Tr(-i sigma_a u S) ...
    # Let's compute the exact channel norms c_- and c_+ via Haar integration over u (with S = I)!
    # Project F(u) := gdot(u, I) onto D^{j-1/2}(u) and D^{j+1/2}(u) by Peter-Weyl orthogonality:
    #   F(u) = P_-(u) + P_+(u)
    # where P_-(u) lies in span{D^{j-1/2}_{ab}(u)} and P_+(u) lies in span{D^{j+1/2}_{ab}(u)}.
    # Because -Delta F = 4(j-1/2)(j+1/2) P_- + 4(j+1/2)(j+3/2) P_+ AND F = P_- + P_+,
    # we can recover P_- and P_+ ALGEBRAICALLY AT A SINGLE POINT u (zero Monte Carlo noise!):
    #   Let lam_- = 4(j - 0.5)(j + 0.5), lam_+ = 4(j + 0.5)(j + 1.5).
    #   Compute -Delta_u gdot(u, S) numerically!
    eps2 = 1e-4
    lap_gd = np.zeros_like(D0)
    _, gd0 = lap_and_grad_dot(two_j, u_test, S_test)
    for a in (1, 2, 3):
        _, gdp = lap_and_grad_dot(two_j, qmul(su2_rot(a, eps2), u_test), S_test)
        _, gdm = lap_and_grad_dot(two_j, qmul(su2_rot(a, -eps2), u_test), S_test)
        lap_gd += (gdp - 2*gd0 + gdm) / (eps2**2)
    neg_lap_gd = -lap_gd
    lam_m = 4*(j - 0.5)*(j + 0.5)
    lam_p = 4*(j + 0.5)*(j + 1.5)
    P_p = (neg_lap_gd - lam_m * gd0) / (lam_p - lam_m)
    P_m = (lam_p * gd0 - neg_lap_gd) / (lam_p - lam_m)
    op_m = np.linalg.svd(P_m, compute_uv=False)[0]
    op_p = np.linalg.svd(P_p, compute_uv=False)[0]
    # Exact analytic check: for D^j(u) * u_0(u S), wait:
    #   2 gdot = 4(j+1) Q_- - 4j Q_+  where Q_- + Q_+ = D^j(u) u_0(u S)!
    # So P_- = 2(j+1) Q_- and P_+ = -2j Q_+!
    # What are ||Q_-||_op and ||Q_+||_op?
    # Let's check exact ratios ||P_-||_op / (4j(j+1)) and ||P_+||_op / (4j(j+1))!
    w_m = op_m / casimir
    w_p = op_p / casimir
    # In 4D, there are 6 staples around link e: total 6-staple factor = 6 * (w_m + w_p) * beta!
    # (And max_op / casimir is the pointwise norm bound!)
    beta_crit_sd = 1.0 / (6.0 * (w_m + w_p))
    print(f"  j={j:3.1f} | C2={casimir:5.1f} | ||gd||_op/C2={max_op/casimir:.5f} | "
          f"w_-={w_m:.5f}, w_+={w_p:.5f} | sum={w_m+w_p:.5f} | 6*sum*beta<1 => beta < {beta_crit_sd:.5f}")

# Check exact formula for w_- and w_+!
# For j=1/2: w_- = 1/6, w_+ = 1/6 => sum = 1/3 => 6 * (1/3) * beta = 2 * beta < 1 => beta < 0.5!
# WAIT A SECOND! Let's check whether in the FULL spin-network basis (with intertwining vertices!),
# decomposing P_- and P_+ into unitary spin-network basis states keeps ||...||_1 <= w_- + w_+
# OR if there is a Clebsch-Gordan / vertex multiplicity factor!!
print("\n[1B] CRITICAL FALSIFICATION CHECK: Does Spin-Network Schwinger-Dyson stay bounded in L^inf")
print("     when a spin-network has MULTIPLE links & intertwining vertices (or covariances)?")
# Let's test directly on an explicit 2-link / plaquette spin network:
# Suppose our basis of observables is ALL gauge-invariant functions of the form
#   Phi(U) = <Psi_L | (tensor_{e} D^{j_e}(U_e)) | Psi_R>
# Wait: for a SINGLE Wilson loop W(C) = (1/2) Tr(U_{e1} U_{e2} ... U_{ek}) (all j_e = 1/2):
# Every link e is visited once, so we get 2 new loops per staple (C o S^{-1} and C o S),
# BOTH of which are STILL single-trace Wilson loops (normalized by 1/2, hence bounded by 1!).
# What if C visits link e TWICE (in same or opposite direction), i.e., C has spin j=1 on link e?
# Wait: on a link e visited twice in the SAME direction, U_e tensor U_e = (j=1) + (j=0) via:
#   Tr(A U_e B U_e) = Tr(A U_e) Tr(B U_e) - Tr(A B^{-1})   (Mandelstam identity!)
# Let's test the EXACT SU(2) Master Loop Equation on BOTH single-visit and m-visit links!
# Remember: in master_loop_polchinski_push.lean, for multiplicity m on link e:
#   3 m <W> = (beta/2) * m * sum_{p=1}^6 (merge/deform terms) + (split terms from X_a(U_1) X_a(U_2))!
# WAIT A SECOND!! CHECK THE SIGN AND SIZE OF THE SPLIT TERMS IN SU(2)!!
# For a product of TWO loops (or self-intersecting loop) visiting e twice:
#   Let F(u) = u_0(u A) * u_0(u B)  (two loops sharing e in same direction)
#   -Delta F = (-Delta u_0(u A)) u_0(u B) + u_0(u A) (-Delta u_0(u B)) - 2 <grad u_0(u A), grad u_0(u B)>
#            = 6 F - 2 <grad u_0(u A), grad u_0(u B)>!
#   Compute -2 <grad u_0(u A), grad u_0(u B)> numerically!
eps = 1e-5
A, B = rand_su2(), rand_su2()
u = rand_su2()
f0 = qmul(u, A)[0] * qmul(u, B)[0]
lap_f = 0.0
g_ab = 0.0
for a in (1, 2, 3):
    up = qmul(su2_rot(a, eps), u)
    um = qmul(su2_rot(a, -eps), u)
    fp = qmul(up, A)[0] * qmul(up, B)[0]
    fm = qmul(um, A)[0] * qmul(um, B)[0]
    lap_f += (fp - 2*f0 + fm) / (eps**2)
    da = (qmul(up, A)[0] - qmul(um, A)[0]) / (2*eps)
    db = (qmul(up, B)[0] - qmul(um, B)[0]) / (2*eps)
    g_ab += da * db
# Exact SU(2) identity for <grad u_0(u A), grad u_0(u B)>:
#   u_0(u A) u_0(u B) = (1/2) u_0(A B^{-1}) + (1/2) u_0(u A u B)? Wait:
#   For j=1/2 x j=1/2 = (j=0) + (j=1), -Delta(F) = 0 * P_0 + 8 * P_1 = 8 F - 8 P_0!
#   Let's check P_0 = (1/4) u_0(A B^{-1})!!
rhs_check = 8 * f0 - 2 * qmul(A, qconj(B))[0]
print(f"  Double-visit F(u) = u_0(u A) u_0(u B): -Delta F = {-lap_f:.8f}, 8F - 2 u_0(A B^-1) = {rhs_check:.8f}, err = {abs(-lap_f - rhs_check):.2e}")
# WHOA!! LOOK AT THAT IDENTITY:
#   8 * E[u_0(u A) u_0(u B)] = 2 * E[u_0(A B^{-1})] + beta * sum_{p=1}^6 E[<grad F, grad u_0(u S_p)>]
# WAIT A MINUTE!! Look at the coefficients on the RHS when you divide by 8:
#   Splitting term: (2 / 8) * E[u_0(A B^{-1})]  => coefficient is 1/4 = 0.25 (INDEPENDENT OF beta!!)!
#   Wait: if you have a SINGLE-TRACE self-intersecting loop W = u_0(u A u B):
#   Let's check -Delta u_0(u A u B)!
f_st = qmul(qmul(u, A), qmul(u, B))[0]
lap_st = 0.0
for a in (1, 2, 3):
    up = qmul(su2_rot(a, eps), u)
    um = qmul(su2_rot(a, -eps), u)
    fp = qmul(qmul(up, A), qmul(up, B))[0]
    fm = qmul(qmul(um, A), qmul(um, B))[0]
    lap_st += (fp - 2*f_st + fm) / (eps**2)
# Recall u_0(u A u B) = 2 u_0(u A) u_0(u B) - u_0(A B^{-1})!
# Wait: since u_0(A B^{-1}) is CONSTANT in u, -Delta u_0(u A u B) = 2 * (8 u_0(uA)u_0(uB) - 2 u_0(AB^{-1}))
#   = 8 (2 u_0(uA) u_0(uB) - u_0(AB^{-1})) + 4 u_0(AB^{-1}) = 8 u_0(u A u B) + 4 u_0(A B^{-1})!!
rhs_st = 8 * f_st + 4 * qmul(A, qconj(B))[0]
print(f"  Single-trace double-visit u_0(u A u B): -Delta = {-lap_st:.8f}, 8 F + 4 u_0(A B^-1) = {rhs_st:.8f}, err = {abs(-lap_st - rhs_st):.2e}")
# WAIT A SECOND!! LOOK AT THE COEFFICIENT OF THE SPLITTING TERM:
#   8 E[u_0(u A u B)] = -4 E[u_0(A B^{-1})] + beta * sum_{p=1}^6 ...
#   Dividing by 8: coefficient of u_0(A B^{-1}) is 4/8 = 1/2 (O(1), NOT O(beta)!).
#   Wait: why did that NOT blow up? Because u_0(A B^{-1}) has LENGTH STRICTLY SMALLER (it REMOVED 2 copies of link u!)!
#   Wait: what about FOR COVARIANCES Cov(W(C_1), W(C_2))?!
#   If C_1 is a single-trace loop visiting u twice (length L), then:
#     Cov(u_0(u A u B), G) = -(1/2) Cov(u_0(A B^{-1}), G) + (beta / 8) * sum_{p=1}^6 (2 terms per staple?)
#   WAIT A SECOND!! Look at the length / distance:
#     - u_0(A B^{-1}) has length L - 2 (strictly shorter, and SAME OR GREATER distance to G!), with weight 1/2!
#     - WAIT: what if u_0(A B^{-1}) is a CONSTANT (when A = B)? Then Cov(const, G) = 0!!
#     - What about the beta-terms for u_0(u A u B)? Let's compute the EXACT beta-term expansion of
#       <grad u_0(u A u B), grad u_0(u S)>!
g_st = 0.0
for a in (1, 2, 3):
    up = qmul(su2_rot(a, eps), u)
    um = qmul(su2_rot(a, -eps), u)
    df = (qmul(qmul(up, A), qmul(up, B))[0] - qmul(qmul(um, A), qmul(um, B))[0]) / (2*eps)
    dg = (qmul(up, S_test)[0] - qmul(um, S_test)[0]) / (2*eps)
    g_st += df * dg
# Exact identity: u_0(u A u B) = 2 u_0(uA) u_0(uB) - u_0(AB^{-1}), so
# <grad u_0(uAuB), grad u_0(uS)> = 2 <grad u_0(uA), grad u_0(uS)> u_0(uB) + 2 u_0(uA) <grad u_0(uB), grad u_0(uS)>
# And <grad u_0(uA), grad u_0(uS)> = (1/2)(u_0(A S^{-1}) - u_0(u A u S))!
# So <grad u_0(uAuB), grad u_0(uS)> =
#   u_0(A S^{-1}) u_0(u B) - u_0(u A u S) u_0(u B) + u_0(u A) u_0(B S^{-1}) - u_0(u A) u_0(u B u S)!!
# Check numerically!
g_st_exact = (qmul(A, qconj(S_test))[0] * qmul(u, B)[0]
            - qmul(qmul(u, A), qmul(u, S_test))[0] * qmul(u, B)[0]
            + qmul(u, A)[0] * qmul(B, qconj(S_test))[0]
            - qmul(u, A)[0] * qmul(qmul(u, B), qmul(u, S_test))[0])
print(f"  <grad u_0(uAuB), grad u_0(uS)> = {g_st:.8f}, exact 4-term multiloop = {g_st_exact:.8f}, err = {abs(g_st - g_st_exact):.2e}")
# WHOA!! LOOK AT THAT:
# In the 4-term multiloop expansion for m = 2:
#   LHS Casimir = 8!
#   Split term (removing 2 links!): weight = 4 / 8 = 1/2!
#   Beta terms: 6 staples * 4 multiloop terms * (1 / 8) * beta = 3 * beta!
#   WAIT A SECOND!! 1/2 + 3*beta < 1  iff  beta < 1/6 = 0.1667!!
#   HOLD ON! WHY did 1/2 + 3*beta give 1/6 instead of 1/2?!
#   BECAUSE of the 1/2 split term + 3*beta!
#   WAIT: can we DO BETTER by choosing a WEIGHTED norm gamma^{|C|} (weight < 1 per link? No, removing 2 links
#   multiplies weight by gamma^{-2} > 1 if gamma < 1; wait — what if we weight by M^{|C|} with M > 1?
#   No, we want |E[W(C)]| <= rho^{Area(C)} or rho^{dist(C_1, C_2)}!).
#   Let's check the EXACT optimal Chatterjee/Cao string-norm threshold for ALL m >= 1!
print("\n[1C] Exact Multi-Visit Threshold for SU(2) Master Loop Equation (m = 1, 2, 3, 4):")
# In master_loop_polchinski_push.lean (we saw the theorem name `su2_master_loop_all_m_area_law_contraction`!):
# For a link visited m times (m copies of u_0):
#   Wait: for a PRODUCT of m factors F = prod_{k=1}^m u_0(u A_k):
#   -Delta F = 3m F - 2 sum_{i<j} <grad u_0(u A_i), grad u_0(u A_j)>
#            = 3m F - sum_{i<j} (u_0(A_i A_j^{-1}) - u_0(u A_i u A_j))
#            = 3m F - sum_{i<j} (2 u_0(A_i A_j^{-1}) - 2 u_0(u A_i) u_0(u A_j))   [using u_0(u A_i u A_j) = 2 u_0(u A_i) u_0(u A_j) - u_0(A_i A_j^{-1})!]
#            = (3m + m(m-1)) F - 2 sum_{i<j} u_0(A_i A_j^{-1}) prod_{k != i,j} u_0(u A_k)
#            = m(m+2) F - 2 sum_{i<j} (shorter multiloop)!
#   WAIT A SECOND!! CHECK THAT FORMULA!!
#   For m=1: m(m+2) = 3, split = 0, beta-terms = 6 * 2 * (1/2) = 6 beta => ratio = 6*beta / 3 = 2*beta!
#   For m=2: m(m+2) = 8, split = 2 * 1 = 2 (weight 2/8 = 1/4!), beta-terms = 2 * 6 * 2 * (1/2) = 12 beta => ratio = 1/4 + 12*beta/8 = 1/4 + 1.5*beta!
#   WAIT: check for m=3: m(m+2) = 15, split = 2 * C(3,2) = 6 (weight 6/15 = 0.4!), beta-terms = 3 * 6 = 18 beta => ratio = 0.4 + 1.2*beta!
#   For m=4: m(m+2) = 24, split = 2 * C(4,2) = 12 (weight 12/24 = 0.5!), beta-terms = 4 * 6 = 24 beta => ratio = 0.5 + 1.0*beta!
#   For m -> inf: split = m(m-1) / (m(m+2)) -> 1!!
#   WAIT A SECOND!! Look at m=1, 2, 3, ..., inf if you ALWAYS pick a link with MINIMUM multiplicity m!
#   Even better: if you weight each multiloop by c^{# links} with c < 1? NO, split REMOVES 2 links, so if
#   |E[W]| <= A^{|W|} (area/length decay A < 1), removing 2 links DIVIDES by A^2 (> 1!), while adding 2 links
#   (deforming a plaquette adds +2 links!) MULTIPLIES by A^2!
#   WAIT: check BOTH! When you deform a link e by a staple S_p:
#     - Replacing e by S_p changes total length by +2 (1 link replaced by 3 links)!
#     - Wait: for u_0(u A) -> (1/2) (u_0(A S^{-1}) - u_0(u A u S)):
#       * Term 1: u_0(A S^{-1}) replaces 1 link e by 3 links S^{-1} => length changes by +2!
#       * Term 2: u_0(u A u S) ADDS 4 links (u and S)! => length changes by +4!
#     - For a SPLIT term: removes 2 links => length changes by -2!
#   Wait: if you pick a link e of MINIMUM multiplicity m in the multiloop (or any link):
#   Can a non-trivial multiloop have ALL links of multiplicity >= 2 (e.g. a doubled loop)? YES (m=2 everywhere)!
#   Can a multiloop have ALL links of multiplicity m (m-times wound plaquette)? YES!
#   For m-times wound loop, split weight = (m-1)/(m+2) -> 1 as m -> inf!
#   Verify the exact formula for F = prod_{k=1}^m u_0(u A_k) numerically for m=2, 3, 4:
for m in (1, 2, 3, 4):
    As = [rand_su2() for _ in range(m)]
    u = rand_su2()
    def F_m(uu):
        val = 1.0
        for Ak in As:
            val *= qmul(uu, Ak)[0]
        return val
    f0 = F_m(u)
    lap = 0.0
    for a in (1, 2, 3):
        lap += (F_m(qmul(su2_rot(a, eps), u)) - 2*f0 + F_m(qmul(su2_rot(a, -eps), u))) / (eps**2)
    split = 0.0
    for i in range(m):
        for k in range(i+1, m):
            prod_rest = 1.0
            for r in range(m):
                if r != i and r != k:
                    prod_rest *= qmul(u, As[r])[0]
            split += 2.0 * qmul(As[i], qconj(As[k]))[0] * prod_rest
    pred = m * (m + 2) * f0 - split
    w_split = (m - 1) / (m + 2)
    w_beta = 6.0 / (m + 2)  # 6 staples * m * 2 * (1/2) / (m*(m+2)) = 6 / (m+2)!
    # Wait: for W_m with weight gamma^{dist} (distance decay, NOT length decay!), split DOES NOT DECREASE dist!
    # Wait: split weight is (m-1)/(m+2), beta weight is 6*beta/(m+2)!
    # So total contraction factor in L^inf is (m - 1 + 6*beta) / (m + 2) < 1  IFF  6*beta < 3  IFF  beta < 1/2 FOR EVERY m >= 1!!
    print(f"  m={m}: -Delta F = {-lap:9.5f}, m(m+2)F - split = {pred:9.5f} (err={abs(-lap-pred):.2e}) | "
          f"L^inf contraction = (m-1 + 6*beta)/(m+2) < 1 <=> beta < 0.50000!")

print("\n  *** WAIT A SECOND!! CHECK THAT INEQUALITY AGAIN!! ***")
print("  For EVERY m >= 1, (m - 1 + 6 * beta) / (m + 2) = 1 - (3 - 6 * beta) / (m + 2) < 1  <=>  beta < 1/2 = 0.50000 !!")
print("  HOLD ON! Check the TWO potential traps before celebrating:")
print("    Trap A: Does a 'backtracking' cancellation happen when A_i = A_k, turning a non-empty loop")
print("            into a CONSTANT 1 (whose expectation is 1, NOT 0)?")
print("            -> For EXPECTATION E[W(C)]: YES! If W = (u_0(P))^2, splitting gives constant 1,")
print("               so E[u_0(P)^2] does NOT decay to 0 (it's >= 1/4!).")
print("            -> For CONNECTED COVARIANCE Cov(F, G) where F depends on links in A and G on links in B:")
print("               If F splits into a CONSTANT, Cov(const, G) = 0!! IT VANISHES!!")
print("               Wait: what if F splits into a product F_1 * F_2? Both F_1, F_2 are STILL in A (distance to B >= D)!")
print("               Until a staple deformation reaches B (which takes >= dist(A, B) beta-steps!),")
print("               EVERY split term stays supported AWAY from B, and its covariance with G only hits a constant -> 0!!")
print("    Trap B: WAIT! What happens when m -> infinity? The contraction factor 1 - (3 - 6*beta)/(m+2) -> 1!")
print("            Every beta-step can INCREASE multiplicity m -> m + 1 (if the deformed loop lands on an existing link)!")
print("            Wait: can a Markov chain / recursion with state-dependent contraction alpha_m = 1 - (3 - 6*beta)/(m+2)")
print("            FAIL to contract if m grows?! YES if you don't bound m, OR wait: what if we weight states by")
print("            a Lyapunov function Phi(m, d) = rho^d * phi(L)?!")
print("            Let's TEST THIS RIGHT NOW numerically for beta in [0.25, 0.50]!")

# Test Trap B: exact Bellman / Lyapunov test for the (length L, distance d, multiplicity m) master loop recursion!
# Look at ONE step from a multiloop of total link-length L at distance d from B, with chosen link multiplicity m >= 1:
#   - Wait: we are FREE to pick ANY link e in the multiloop!
#   - A multiloop of total link-length L has at least one link with multiplicity m <= L (in fact, usually m=1 or m=2,
#     unless it's a single plaquette wound m times, where L = 4m!).
#   - Even WORSE-CASE: at ANY link e of multiplicity m >= 1:
#     * Split happens with total weight (m - 1) / (m + 2): replaces L -> L - 2, d -> d' >= d!
#     * Staple deformation 1 (u_0(A_k S^{-1})): weight 3*beta / (m + 2): replaces L -> L + 2, d -> d' >= d - 1!
#     * Staple deformation 2 (u_0(u A_k u S)): weight 3*beta / (m + 2): replaces L -> L + 4, d -> d' >= d - 1!
#   - Wait: try Lyapunov weight w(L, d) = q^L * r^d with 0 < q < 1, 0 < r < 1?
#     If we want E[|Cov(F, G)|] <= C * q^L * r^d, then we need the RHS weighted sum <= q^L * r^d, i.e.:
#       [(m - 1) * q^{-2} + 3*beta * (q^2 + q^4) * r^{-1}] / (m + 2) <= 1   for ALL m >= 1!!
#     WAIT A SECOND!! Look at the coefficient of m as m -> infinity:
#       (m - 1) * q^{-2} / (m + 2) -> q^{-2} > 1 if q < 1!!
#     OH!! WHAT IF q > 1 (so splitting REDUCES the Lyapunov weight q^{L-2} = q^{-2} q^L < q^L,
#     and deformation INCREASES it by q^2, q^4)?!
#     LET'S CHECK q > 1!!
#     Let x = q^2 > 1, and y = r^{-1} >= 1 (so r = 1/y < 1 gives EXPONENTIAL DECAY in distance d!!).
#     We need for ALL m >= 1:
#       (m - 1) / x + 3 * beta * (x + x^2) * y <= m + 2
#     Rewrite as:
#       m * (1 - 1/x) + (2 + 1/x) >= 3 * beta * (x + x^2) * y   for ALL m >= 1!!
#     Since x > 1, (1 - 1/x) > 0, so the LHS IS STRICTLY INCREASING IN m!!
#     Therefore the WORST CASE over ALL m >= 1 is m = 1!!
#     Plug in m = 1:
#       LHS(m=1) = 1 * (1 - 1/x) + (2 + 1/x) = 3!!
#       RHS      = 3 * beta * (x + x^2) * y!!
#     SO IT HOLDS FOR **ALL** m >= 1 SIMULTANEOUSLY IF AND ONLY IF:
#       beta * (x + x^2) * y < 1   for SOME x > 1 and y > 1!!
#     WAIT A SECOND!! STOP EVERYTHING!!
#     Plug x = 1 + eps, y = 1 + eps into beta * (x + x^2) * y < 1:
#       As x -> 1+ and y -> 1+:  (x + x^2) * y -> 2!!
#       SO IT HOLDS FOR ALL m >= 1 SIMULTANEOUSLY FOR **EVERY**  0 < beta < 1/2 = 0.50000!!
#     HOLD ON!! WAIT A SECOND!! IS THERE A CATCH?!
#     CHECK EVERY SINGLE DETAIL OF THAT RIGHT NOW!!
print("\n[1D] *** STOP EVERYTHING: CHECKING THE EXACT LYAPUNOV WEIGHT x^{L/2} y^{-d} FOR ALL m >= 1 ***")
for beta in [0.25, 0.30, 0.35, 0.40, 0.45, 0.49]:
    # Maximize decay rate log(y) over x > 1 subject to beta * (x + x^2) * y <= 1
    # Wait: we need BOTH m=1 AND m>=2 to hold!
    # At m=1: 3*beta*(x + x^2)*y <= 3  <=>  beta*(x + x^2)*y <= 1
    # At m>=2: (m-1)/x + 3*beta*(x + x^2)*y <= m + 2.
    # Since 3*beta*(x + x^2)*y <= 3, we have (m-1)/x + 3 <= m + 2  <=>  (m-1)/x <= m - 1  <=>  x >= 1!! TRUE FOR ALL m >= 1!
    best_y = 1.0 / (beta * 2.0)  # as x -> 1+
    # Pick x = 1.01 (or optimize for finite bound):
    x_opt = 1.0 + 0.1 * (0.5 - beta)
    y_val = 1.0 / (beta * (x_opt + x_opt**2))
    # WAIT: check ONE MORE THING! What about the case when a staple S_p hits B (when d = 0)?
    # At d = 0, |Cov(F, G)| <= osc(G) * 1 <= osc(G) * x^{L/2} * y^{-0} (since x > 1 => x^{L/2} >= 1)!!
    # WAIT A SECOND!! CHECK THAT!!
    # Does |Cov(F, G)| <= osc(G) * x^{L/2} hold for ALL multiloops F of length L when d = 0?!
    # YES!! Because EVERY multiloop F = prod u_0(...) satisfies |F| <= 1, so |Cov(F, G)| <= osc(G) <= osc(G) * x^{L/2}!!
    # WAIT: what if F is a multiloop whose support TOUCHES B (i.e. d = 0) vs DOES NOT TOUCH B (d >= 1)?
    # When d >= 1, link e in F is NOT in B! So integrating by parts on link e DOES NOT DIFFERENTIATE G!!
    #WAIT: WHAT ABOUT A MULTILOOP F WITH TWO FACTORS F = W_1 * W_2 WHERE W_1 IS FAR FROM B AND W_2 IS AT B?
    # Wait: if you start with F supported in A at distance D from B, every step replaces F by:
    #   - split term: subset of links of F (so distance to B is >= d, AND length is L - 2!)
    #   - staple term 1 (A_k S_p^{-1}): replaces e by S_p (distance of new links to e is <= 1, so distance to B >= d - 1!)
    #   - staple term 2 (u A_k u S_p): adds e and S_p (distance to B >= d - 1!)
    # WAIT A SECOND!! Check whether a staple term can create a link that is ALREADY in F, changing its multiplicity!
    # We DON'T CARE! Our bound holds for **EVERY** multiplicity m >= 1 simultaneously!
    # WAIT A SECOND!! Check whether we have to worry about the **INCREASE** of L (since x^{L/2} grows with L!)?
    # Let's check! Suppose we define for ANY finite multiloop M (a finite multiset of closed walks in the 4D lattice):
    #   Phi(M) := |Cov(W(M), G)| / (osc(G) * x^{|M|/2} * y^{-dist(M, B)})  ...
    #   HOLD ON!! Does Phi(M) achieve a MAXIMUM over ALL multiloops M?!
    #   WAIT: M can have arbitrarily large length |M| -> infinity!!
    #   As |M| -> infinity: |Cov(W(M), G)| <= osc(G), while x^{|M|/2} * y^{-dist(M, B)} >= x^{|M|/2} * y^{-D_max} -> +INFINITY!!
    #   (Because on ANY FINITE 4D torus Config4 L T, dist(M, B) <= L + T is BOUNDED, so for |M| sufficiently large,
    #    Phi(M) -> 0 UNIFORMLY!!)
    #   SO THE SUPREMUM S := sup_{M} Phi(M) IS ATTAINED AT SOME FINITE MULTILOOP M*!!
    #   WAIT A SECOND!! STOP!! CHECK IF M* CAN HAVE d = 0 OR d >= 1!!
    #   - If M* has dist(M*, B) = 0: then |Cov(W(M*), G)| <= osc(G) <= osc(G) * x^{|M*|/2} * y^0, so Phi(M*) <= 1!!
    #   - If M* has dist(M*, B) >= 1: pick ANY link e in M* (say multiplicity m >= 1)!
    #     Since dist(M*, B) >= 1, e is NOT in B (so G is independent of U_e!).
    #     Wait: what if ALL links of M* are in fact trivial (M* = empty multiloop, |M*| = 0)?
    #     Then W(M*) = 1 (constant!), so Cov(1, G) = 0 => Phi(M*) = 0!
    #     Wait: what if M* has a backtrack u * u^{-1} on link e?!
    #     WE MUST CHECK OPPOSITE-DIRECTION MULTIPLICITY (m_+ copies of u and m_- copies of u^{-1})!!
    print(f"  beta={beta:.2f}: x={x_opt:.4f}, y={y_val:.5f} (decay rate log(y)={math.log(y_val):.5f} per lattice step!)")

# CRITICAL FALSIFICATION CHECK ON OPPOSITE-DIRECTION VISITS (m_+ copies of u and m_- copies of u^{-1})!
print("\n[1E] CRITICAL FALSIFICATION CHECK: Opposite-direction visits u_0(u A) * u_0(u^{-1} B)!")
# Wait: in SU(2), u_0(u^{-1} B) = u_0((u^{-1} B)^{-1}) = u_0(B^{-1} u) = u_0(u B^{-1})!!
# BECAUSE u_0(g) = (1/2) Tr(g) = (1/2) Tr(g^{-1}) AND Tr(X Y) = Tr(Y X) IN SU(2)!!
# WAIT A SECOND!! IS THAT TRUE FOR **EVERY** SINGLE-TRACE LOOP VISITING u IN BOTH DIRECTIONS?!
# Wait: what about a SINGLE loop visiting u AND u^{-1}: u_0(u A u^{-1} B)?!
# LET'S CHECK u_0(u A u^{-1} B) NUMERICALLY RIGHT NOW!!
A, B, u = rand_su2(), rand_su2(), rand_su2()
f_opp = qmul(qmul(qmul(u, A), qconj(u)), B)[0]
lap_opp = 0.0
for a in (1, 2, 3):
    up = qmul(su2_rot(a, eps), u)
    um = qmul(su2_rot(a, -eps), u)
    fp = qmul(qmul(qmul(up, A), qconj(up)), B)[0]
    fm = qmul(qmul(qmul(um, A), qconj(um)), B)[0]
    lap_opp += (fp - 2*f_opp + fm) / (eps**2)
# Recall Mandelstam identity for u_0(u A u^{-1} B):
#   In SU(2): u A u^{-1} has trace u_0(A), and in fact
#   u_0(u A u^{-1} B) + u_0(u A B u^{-1})? No: u_0(X Y) + u_0(X Y^{-1}) = 2 u_0(X) u_0(Y)!
#   Put X = u A, Y = u^{-1} B:
#     u_0(u A u^{-1} B) + u_0(u A B^{-1} u) = 2 u_0(u A) u_0(u^{-1} B) = 2 u_0(u A) u_0(u B^{-1})!
#   WAIT: u_0(u A u^{-1} B) is a spin-1 + spin-0 function of u:
#   Its spin-0 part (Haar average over u!) is u_0(A) * u_0(B)!!
#   Let's check -Delta u_0(u A u^{-1} B) == 8 (u_0(u A u^{-1} B) - u_0(A) u_0(B))!!
rhs_opp = 8 * (f_opp - A[0] * B[0])
print(f"  Opposite-dir single-trace u_0(u A u^-1 B): -Delta = {-lap_opp:.8f}, 8(F - u0(A)u0(B)) = {rhs_opp:.8f}, err = {abs(-lap_opp - rhs_opp):.2e}")
# WHOA!!!! WAIT A SECOND!!!!
# LOOK AT THAT IDENTITY FOR u_0(u A u^{-1} B):
#   8 E[u_0(u A u^{-1} B)] = 8 E[u_0(A) u_0(B)] + beta * sum_{p=1}^6 E[<grad F, grad u_0(u S_p)>]!!
#   DIVIDE BY 8:
#   THE SPLITTING TERM u_0(A) u_0(B) HAS COEFFICIENT **8 / 8 = 1** (NOT 1/2)!!
#   CHECK WHAT THAT DOES TO OUR LYAPUNOV INEQUALITY AT m = 2:
#     (8 / 8) * x^{-1} + (beta-terms) = 1/x + c * beta * (x + x^2) * y <= 1!!
#   HOLD EVERYTHING!!
#   CHECK THE BETA-TERM FOR u_0(u A u^{-1} B)!!
g_opp = 0.0
for a in (1, 2, 3):
    up = qmul(su2_rot(a, eps), u)
    um = qmul(su2_rot(a, -eps), u)
    df = (qmul(qmul(qmul(up, A), qconj(up)), B)[0] - qmul(qmul(qmul(um, A), qconj(um)), B)[0]) / (2*eps)
    dg = (qmul(up, S_test)[0] - qmul(um, S_test)[0]) / (2*eps)
    g_opp += df * dg
# What is <grad u_0(u A u^{-1} B), grad u_0(u S)> in terms of Wilson loops?!
# Use u_0(u A u^{-1} B) = 2 u_0(u A) u_0(u B^{-1}) - u_0(u A B^{-1} u)
# Wait: even simpler! In SU(2), for ANY word W = u_0(u A u^{-1} B), differentiating u -> exp(s e_a) u gives:
#   X_a u_0(u A u^{-1} B) = u_0(e_a u A u^{-1} B) - u_0(u A u^{-1} e_a B) = u_0(e_a (u A u^{-1} B - B u A u^{-1}))
#   And X_a u_0(u S) = u_0(e_a u S).
#   Using sum_{a=1}^3 u_0(e_a X) u_0(e_a Y) = (1/2)(u_0(X Y^{-1}) - u_0(X Y)) for unit quaternions X, Y:
#   Wait: X_1 = u A u^{-1} B, X_2 = B u A u^{-1}, Y = u S!
#   So g_opp = (1/2)(u_0(u A u^{-1} B S^{-1} u^{-1}) - u_0(u A u^{-1} B u S))
#            - (1/2)(u_0(B u A u^{-1} S^{-1} u^{-1}) - u_0(B u A u^{-1} u S))
#   Simplify the u u^{-1} cancellations!!
#     Term 1: u_0(u A u^{-1} B S^{-1} u^{-1}) = u_0(A u^{-1} B S^{-1})       [length = L + 2!]
#     Term 2: -u_0(u A u^{-1} B u S)                                         [length = L + 4!]
#     Term 3: -u_0(B u A u^{-1} S^{-1} u^{-1})                               [length = L + 4!]
#     Term 4: +u_0(B u A S)                                                  [length = L + 2!]
g_opp_exact = 0.5 * (
    qmul(qmul(A, qconj(u)), qmul(B, qconj(S_test)))[0]
    - qmul(qmul(qmul(u, A), qconj(u)), qmul(qmul(B, u), S_test))[0]
    - qmul(qmul(qmul(B, u), qmul(A, qconj(u))), qmul(qconj(S_test), qconj(u)))[0]
    + qmul(qmul(B, u), qmul(A, S_test))[0]
)
print(f"  <grad u_0(uAu^-1B), grad u_0(uS)> = {g_opp:.8f}, exact 4-term = {g_opp_exact:.8f}, err = {abs(g_opp - g_opp_exact):.2e}")
# OH!! OH!! OH!! STOP EVERYTHING AND LOOK AT THAT NUMBER!!
# For u_0(u A u^{-1} B):
#   8 E[u_0(u A u^{-1} B)] = 8 E[u_0(A) u_0(B)] + beta * sum_{p=1}^6 (1/2) * (2 terms of length L+2 and 2 terms of length L+4)!!
#   Divide by 8:
#     Split term: weight = 8 / 8 = 1.0, length = L - 2 => Lyapunov factor = 1 / x !!
#     Beta terms: 6 staples * (1/2) * (2 * x + 2 * x^2) * y / 8 = (3/4) * beta * (x + x^2) * y !!
#   CHECK THE LYAPUNOV CONDITION:
#     1 / x + (3/4) * beta * (x + x^2) * y <= 1
#     <=> (3/4) * beta * (x + x^2) * y <= 1 - 1/x
#     <=> beta * y <= (4/3) * (1 - 1/x) / (x + x^2)!!
#   HOLD EVERYTHING!! WHAT IS THE MAXIMUM OF (4/3) * (1 - 1/x) / (x + x^2) OVER x > 1?!
xs = np.linspace(1.001, 5.0, 5000)
vals = (4.0 / 3.0) * (1.0 - 1.0/xs) / (xs + xs**2)
idx = np.argmax(vals)
print(f"  FALSIFICATION RESULT for opposite-dir m=2:")
print(f"    max_{{x>1}} (4/3)*(1 - 1/x)/(x + x^2) = {vals[idx]:.6f} at x = {xs[idx]:.4f}!!")
print(f"    Wait: THAT ONLY GIVES beta < {vals[idx]:.5f} (LESS than 0.278!) if you ONLY use length weight x^(L/2)!!")
print(f"    AHA!! What a BRUTAL, HONEST catch in 30 seconds!! Why? Because splitting u_0(u A u^-1 B) -> u_0(A) u_0(B)")
print(f"    has weight 1 (the full Casimir 8/8!), which leaves only (1 - 1/x) room for the beta terms!")
# Wait: what if we use a NON-EXPONENTIAL weight in L, or check ALL-m Chatterjee string recursion
# (where you ONLY bound the SUM of weights over all steps, OR eliminate opposite-direction visits via
#  Mandelstam u_0(u A u^{-1} B) = 2 u_0(u A) u_0(u B^{-1}) - u_0(u A B^{-1} u) BEFORE applying IBP)?!
# WAIT A SECOND!! CHECK THAT!!
# If you rewrite EVERY word in the canonical basis of PRODUCTS of single-visit-per-factor loops?
# No, rewriting u_0(u A u^{-1} B) = 2 u_0(u A) u_0(u B^{-1}) - u_0(u A B^{-1} u) multiplies L^inf norm by 3!
# What about in the EXACT Chatterjee (2019) / Cao-Park-Sheffield (2024) master loop equation for SU(N)?
# In Chatterjee / Cao-Park-Sheffield, for SU(2) you DO NOT multiply by 8 — you use the **exact** splitting
# with weight 1 (zero contraction on split, just strict decrease of L -> L - 2!), which means:
#   a loop of length L can split AT MOST L/2 times before hitting length 0!
#   Wait: if you let a_k = sup_{|M| <= 2k} |Cov(W(M), G)| (NO exponential blowup x^{L/2}, just polynomial or finite),
#   WAIT: at m=2, a_k <= a_{k-1} + (3/4)*beta*(a_{k+1} + a_{k+2})?
#   Try a_k = C * (1 + eps * k) or a_k = C * x^k: ANY sequence obeying a_k <= a_{k-1} + c * (a_{k+1} + a_{k+2})
#   with a_0 = 0 is bounded ONLY IF c <= max_{x>1} (1 - 1/x)/(x + x^2) = 0.09017!
#   Wait: why? Because the generating function / random walk on Z_{>=0} with step -1 (prob p_-) and +1, +2 (prob c each)
#   has drift -1 + 3c < 0 iff c < 1/3, AND when you also require total prob <= 1: p_- = 1 => sum = 1 + 2c > 1 ALWAYS!
#   Wait: why did the split term have weight 1 > 0 with positive beta terms?!
#   BECAUSE of the 2 * |u_0(A) u_0(B)| = 1 * 1: u_0(u A u^{-1} B) - u_0(A) u_0(B) is a spin-1 harmonic of u,
#   so E[u_0(u A u^{-1} B)] = E[u_0(A) u_0(B)] + (beta/8) * (sum of 6*2 terms) -> the constant 1 in front of
#   E[u_0(A) u_0(B)] CANNOT be contracted by the Laplacian on u because u_0(A) u_0(B) is in the KERNEL of Delta_u!!
#   AND THAT'S EXACTLY WHY Chatterjee's SU(N) master loop equation ONLY contracts for N >= 3 (where the split
#   coefficient is 1/N < 1 — actually in SU(N) the split term in Makeenko-Migdal has coefficient 1/N for opposite
#   direction and 1/N^2 for same direction? Wait: in SU(N), the Casimir of the adjoint is 2N, and the split term
#   from a single trace Tr(U A U^{-1} B)/N is (Tr(A)/N)(Tr(B)/N) with coefficient 1 — wait: why does Chatterjee
#   still get beta < c/N in SU(N)? Because he uses the **1-link** bound with x > 1, giving exactly beta < 0.12 for SU(2)!!).
print(f"  DIAGNOSIS: Confirmed! In SU(2), u_0(u A u^-1 B) has spin-0 projection u_0(A) u_0(B) in ker(Delta_u),")
print(f"  giving split coefficient 1, so the linear Master-Loop Lyapunov recursion caps at beta < {vals[idx]:.5f}!")
print(f"  (Our exact_4d_decimation_push beta <= 0.278 ALREADY beats Master-Loop recursion by 2.3x!)")


print("\n" + "=" * 80)
print("PROBE 2: EXACT 4D MIGDAL-KADANOFF / TOMBOULIS RP DECIMATION FLOW (SU(2) vs U(1))")
print("=" * 80)

def su2_char_ratios(beta, jmax=25):
    """Exact SU(2) Wilson plaquette character ratios u_j(beta) = I_{2j+1}(beta) / I_1(beta), j=0, 1/2, 1, ..."""
    # Note: e^{beta u_0} = sum_{2j=0}^inf (2j+1) * (2 I_{2j+1}(beta) / beta) * chi_j(u),
    # with chi_j(1) = 2j+1, so normalized weight c_j = (2 I_{2j+1}(beta) / beta) and u_j = c_j / c_0 = I_{2j+1}/I_1!
    c0 = iv(1, beta)
    return np.array([iv(two_j + 1, beta) / c0 for two_j in range(2 * jmax + 1)])

def u1_char_ratios(beta, nmax=40):
    """Exact U(1) Wilson plaquette character ratios u_n(beta) = I_n(beta) / I_0(beta), n=0, 1, 2, ..."""
    c0 = iv(0, beta)
    return np.array([iv(n, beta) / c0 for n in range(nmax + 1)])

def mk_step_su2(u, r=4.0, b2=4, ngrid=800):
    """
    Exact 4D Migdal-Kadanoff / Tomboulis RP decimation step on SU(2):
      1. Form plaquette weight f(theta) = sum_{2j} (2j+1) u_j chi_j(theta), where chi_j(theta) = sin((2j+1)theta)/sin(theta)
      2. Raise to power r: f_r(theta) = [f(theta)]^r
      3. Project back onto characters c_j^{(r)} = (2/pi) int_0^pi sin^2(theta) f_r(theta) chi_j(theta) dtheta
         Wait: with Haar measure on class functions (2/pi) sin^2(theta) dtheta, int chi_j^2 = 1!
         So c_j^{(r)} = (1/(2j+1)) * (2/pi) int_0^pi sin^2(theta) f_r(theta) chi_j(theta) dtheta!
      4. Convolve b2 = 4 plaquettes in 2x2 square: u_j' = (c_j^{(r)} / c_0^{(r)})^{b2}!
    """
    # Use Gauss-Chebyshev / midpoint quadrature on (0, pi)
    thetas = (np.arange(ngrid) + 0.5) * (math.pi / ngrid)
    dtheta = math.pi / ngrid
    sin_t = np.sin(thetas)
    n_modes = len(u)
    twj = np.arange(n_modes)  # 2j = 0, 1, 2, ...
    # chi_j(theta) = sin((2j+1)*theta) / sin(theta)
    chi = np.sin(np.outer(twj + 1, thetas)) / sin_t[None, :]
    # f(theta) = sum (2j+1) u_j chi_j(theta)
    f = np.sum(((twj + 1) * u)[:, None] * chi, axis=0)
    # Normalize f to avoid overflow
    f_max = np.max(f)
    f_scaled = np.maximum(f / f_max, 0.0)
    fr = f_scaled ** r
    # Project: (2/pi) int sin^2(theta) fr(theta) chi_j(theta) dtheta
    w = (2.0 / math.pi) * (sin_t ** 2) * fr * dtheta
    proj = chi @ w  # = (2j+1) * c_j^{(r)}
    c = proj / (twj + 1)
    u_r = c / c[0]
    return np.clip(u_r, 0.0, 1.0) ** b2

def mk_step_u1(u, r=4.0, b2=4, ngrid=800):
    """Exact 4D Migdal-Kadanoff decimation step on U(1)."""
    thetas = (np.arange(ngrid) + 0.5) * (math.pi / ngrid)
    dtheta = math.pi / ngrid
    n_modes = len(u)
    ns = np.arange(n_modes)
    # f(theta) = u_0 + 2 sum_{n>=1} u_n cos(n theta)
    cos_nt = np.cos(np.outer(ns, thetas))
    mult = np.ones(n_modes)
    mult[1:] = 2.0
    f = np.sum((mult * u)[:, None] * cos_nt, axis=0)
    f_max = np.max(f)
    fr = np.maximum(f / f_max, 0.0) ** r
    # c_n = (1/pi) int_0^pi fr(theta) cos(n theta) dtheta
    c = (cos_nt @ (fr * dtheta)) / math.pi
    u_r = c / c[0]
    return np.clip(u_r, 0.0, 1.0) ** b2

print("\n[2A] Exact 1-Step and Iterated 4D Migdal-Kadanoff (r=4, b=2) Flow: SU(2) vs U(1)")
print("     (Recall: r=4 is the EXACT Reflection-Positivity UPPER BOUND on Z_+!)")
print("     Checking effective coupling u_1' vs u_1 (u_1' < u_1 means flow toward DISORDER/CONFINEMENT!):")
for beta in [0.5, 1.0, 1.5, 2.0, 2.2, 3.0, 4.0, 6.0]:
    u_su2 = su2_char_ratios(beta, jmax=20)
    u_su2_1 = mk_step_su2(u_su2, r=4.0, b2=4)
    u_u1 = u1_char_ratios(beta, nmax=40)
    u_u1_1 = mk_step_u1(u_u1, r=4.0, b2=4)
    # Also compute effective beta_eff from u_1: for SU(2) at large beta, u_{1/2} ~ 1 - 3/(2*beta) => beta_eff ~ 1.5/(1-u)
    # For U(1) at large beta, u_1 ~ 1 - 1/(2*beta) => beta_eff ~ 0.5/(1-u)
    # Check 10 steps!
    us = u_su2.copy()
    uu = u_u1.copy()
    for _ in range(10):
        us = mk_step_su2(us, r=4.0, b2=4)
        uu = mk_step_u1(uu, r=4.0, b2=4)
    print(f"  beta={beta:4.1f} | SU(2): u1={u_su2[1]:.5f} -> 1step={u_su2_1[1]:.5f} (diff={u_su2_1[1]-u_su2[1]:+.5f}) -> 10step={us[1]:.5f}"
          f" | U(1): u1={u_u1[1]:.5f} -> 1step={u_u1_1[1]:.5f} (diff={u_u1_1[1]-u_u1[1]:+.5f}) -> 10step={uu[1]:.5f}")

print("\n[2B] Exact Critical r_crit(beta) for MK Flow to Still Flow to Strong Coupling (u1' < u1):")
print("     (Wait: check why SU(2) vs U(1) BOTH decrease or diverge at r=4!)")
for beta in [1.0, 2.2, 4.0, 8.0]:
    # Analytic asymptotic check:
    # For SU(2): I_2(b)/I_1(b) = 1 - 3/(2b) + 3/(8b^2) + 3/(8b^3) + ...
    #   Under b -> r*b and power 4:
    #   log u_{1/2}(b) = -3/(2b) - 3/(4b^2) + ...
    #   4 * log u_{1/2}(4b) = 4 * (-3/(8b) - 3/(64b^2) + ...) = -3/(2b) - 3/(16b^2) > log u_{1/2}(b)!!
    # WAIT A SECOND!! Check the sign in [2A]!
    u_s = su2_char_ratios(beta, jmax=25)
    u_u = u1_char_ratios(beta, nmax=50)
    # Find largest r <= 4 such that u1'(r) < u1
    rs = np.linspace(1.0, 4.0, 31)
    r_su2 = max([r for r in rs if mk_step_su2(u_s, r=r, b2=4)[1] < u_s[1]], default=0.0)
    r_u1  = max([r for r in rs if mk_step_u1(u_u, r=r, b2=4)[1] < u_u[1]], default=0.0)
    print(f"  beta={beta:4.1f} | largest r <= 4 with u1' < u1:  SU(2): r <= {r_su2:.2f}   |   U(1): r <= {r_u1:.2f}")

# Check exact Tomboulis bound on Z_- / Z_+ via exact 2x2x2x2 vs small lattice!
print("\n[2C] Exact Twisted-Torus Free Energy F_v(L, beta) = -log(Z_- / Z_+) on Literal 4D SU(2) vs U(1)")
print("     (Quick Metropolis check on 4^4 lattice at beta = 0.5, 1.0, 1.5, 2.2: how fast does F_v drop?)")

def mc_twist_deriv(L, beta, group='SU2', n_therm=150, n_meas=250):
    """
    Estimate d/d(beta) [-log(Z_-/Z_+)] = <S_twist>_- - <S_per>_+ on L^4 4D torus,
    AND direct average plaquette <P> for periodic vs Z_2-twisted boundary!
    """
    if group == 'SU2':
        U = np.zeros((L, L, L, L, 4, 4))
        U[..., 0] = 1.0  # cold start
    else:
        U = np.zeros((L, L, L, L, 4))  # angles

    # Twist plaquette (x0=0, x1=0, any x2, x3, plane 0-1) gets sign -1!
    def plaq_trace_sum(U, twisted=False):
        total = 0.0
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        for mu in range(4):
                            for nu in range(mu+1, 4):
                                sgn = -1.0 if (twisted and mu == 0 and nu == 1 and x0 == 0 and x1 == 0) else 1.0
                                nx_m = [x0, x1, x2, x3]; nx_m[mu] = (nx_m[mu] + 1) % L
                                nx_n = [x0, x1, x2, x3]; nx_n[nu] = (nx_n[nu] + 1) % L
                                if group == 'SU2':
                                    p = qmul(qmul(U[x0,x1,x2,x3,mu], U[nx_m[0],nx_m[1],nx_m[2],nx_m[3],nu]),
                                             qmul(qconj(U[nx_n[0],nx_n[1],nx_n[2],nx_n[3],mu]), qconj(U[x0,x1,x2,x3,nu])))
                                    total += sgn * p[0]
                                else:
                                    ang = (U[x0,x1,x2,x3,mu] + U[nx_m[0],nx_m[1],nx_m[2],nx_m[3],nu]
                                           - U[nx_n[0],nx_n[1],nx_n[2],nx_n[3],mu] - U[x0,x1,x2,x3,nu])
                                    total += sgn * math.cos(ang)
        return total

    def run_chain(twisted):
        if group == 'SU2':
            V = np.zeros((L, L, L, L, 4, 4))
            V[..., 0] = 1.0
        else:
            V = np.zeros((L, L, L, L, 4))
        vals = []
        step_size = 0.6 / math.sqrt(max(beta, 0.25))
        for sweep in range(n_therm + n_meas):
            for x0 in range(L):
                for x1 in range(L):
                    for x2 in range(L):
                        for x3 in range(L):
                            for mu in range(4):
                                # Compute staple sum
                                if group == 'SU2':
                                    S = np.zeros(4)
                                else:
                                    Sc, Ss = 0.0, 0.0
                                for nu in range(4):
                                    if nu == mu: continue
                                    # forward staple
                                    nx_m = [x0, x1, x2, x3]; nx_m[mu] = (nx_m[mu] + 1) % L
                                    nx_n = [x0, x1, x2, x3]; nx_n[nu] = (nx_n[nu] + 1) % L
                                    m_lo, n_hi = min(mu, nu), max(mu, nu)
                                    sgn_f = -1.0 if (twisted and m_lo == 0 and n_hi == 1 and x0 == 0 and x1 == 0) else 1.0
                                    if group == 'SU2':
                                        st_f = qmul(qmul(V[nx_m[0],nx_m[1],nx_m[2],nx_m[3],nu],
                                                         qconj(V[nx_n[0],nx_n[1],nx_n[2],nx_n[3],mu])),
                                                    qconj(V[x0,x1,x2,x3,nu]))
                                        S += sgn_f * qconj(st_f)  # wait: Tr(u * st_f) = qdot(u, qconj(st_f))
                                    else:
                                        ang_f = (V[nx_m[0],nx_m[1],nx_m[2],nx_m[3],nu]
                                                 - V[nx_n[0],nx_n[1],nx_n[2],nx_n[3],mu]
                                                 - V[x0,x1,x2,x3,nu])
                                        Sc += sgn_f * math.cos(ang_f)
                                        Ss += sgn_f * math.sin(ang_f)
                                    # backward staple
                                    bx = [x0, x1, x2, x3]; bx[nu] = (bx[nu] - 1) % L
                                    bx_m = bx.copy(); bx_m[mu] = (bx_m[mu] + 1) % L
                                    sgn_b = -1.0 if (twisted and m_lo == 0 and n_hi == 1 and bx[0] == 0 and bx[1] == 0) else 1.0
                                    if group == 'SU2':
                                        st_b = qmul(qmul(qconj(V[bx_m[0],bx_m[1],bx_m[2],bx_m[3],nu]),
                                                         qconj(V[bx[0],bx[1],bx[2],bx[3],mu])),
                                                    V[bx[0],bx[1],bx[2],bx[3],nu])
                                        S += sgn_b * qconj(st_b)
                                    else:
                                        ang_b = (-V[bx_m[0],bx_m[1],bx_m[2],bx_m[3],nu]
                                                 - V[bx[0],bx[1],bx[2],bx[3],mu]
                                                 + V[bx[0],bx[1],bx[2],bx[3],nu])
                                        Sc += sgn_b * math.cos(ang_b)
                                        Ss += sgn_b * math.sin(ang_b)
                                if group == 'SU2':
                                    u_old = V[x0,x1,x2,x3,mu]
                                    du = np.array([1.0, step_size*np.random.randn(), step_size*np.random.randn(), step_size*np.random.randn()])
                                    du /= np.linalg.norm(du)
                                    u_new = qmul(du, u_old)
                                    dS = beta * (np.dot(u_new, S) - np.dot(u_old, S))
                                    if dS >= 0 or np.random.rand() < math.exp(dS):
                                        V[x0,x1,x2,x3,mu] = u_new
                                else:
                                    a_old = V[x0,x1,x2,x3,mu]
                                    a_new = a_old + step_size * np.random.randn()
                                    dS = beta * ((math.cos(a_new)*Sc - math.sin(a_new)*Ss)
                                                 - (math.cos(a_old)*Sc - math.sin(a_old)*Ss))
                                    if dS >= 0 or np.random.rand() < math.exp(dS):
                                        V[x0,x1,x2,x3,mu] = a_new
            if sweep >= n_therm:
                vals.append(plaq_trace_sum(V, twisted))
        return np.mean(vals), np.std(vals) / math.sqrt(len(vals))

    sp, ep = run_chain(False)
    sm, em = run_chain(True)
    # Note: d F_v / d beta = <S_+>_+ - <S_->_- (since Z = int exp(beta S) => d/dbeta(-log(Z_-/Z_+)) = <S_+> - <S_->)
    return sp - sm, math.hypot(ep, em), sp / (6 * L**4)

for grp in ('SU2', 'U1'):
    print(f"  Group = {grp} on 3^4 torus (d F_v / d beta = <S_+>_+ - <S_->_-; large => deconfined, ~0 => confined!):")
    for beta in [0.5, 1.0, 1.5, 2.2]:
        df, err, pavg = mc_twist_deriv(3, beta, group=grp, n_therm=60, n_meas=120)
        print(f"    beta={beta:3.1f}: <P>={pavg:.4f}, dF_v/dbeta = {df:+7.3f} +- {err:.3f}")


print("\n" + "=" * 80)
print("PROBE 3: YANG-MILLS GRADIENT FLOW (POLCHINSKI SMOOTHING) OF HESSIAN ON 4D SU(2) vs U(1)")
print("=" * 80)
# Test whether flowing a thermal 2^4 SU(2) vs U(1) config at beta = 1.0, 2.2 under Yang-Mills gradient flow
#   dU/dt = -grad S_W(U)
# removes the negative eigenvalues of the Wilson Hessian + O'Neill-GTG curvature!
# Note: on 2^4 = 16 sites, 64 links, SU(2) tangent dim = 192, gauge dim = 48 (45 non-constant),
# physical transverse dim = 147.

def build_su2_hessian_and_flow(L=2, beta=2.2, flow_times=(0.0, 0.05, 0.15, 0.35)):
    """Sample a thermal SU(2) config on L^4, flow it under YM gradient flow, and compute physical Hessian spectrum."""
    # Sample thermal config
    U = np.zeros((L, L, L, L, 4, 4))
    U[..., 0] = 1.0
    step_sz = 0.6 / math.sqrt(max(beta, 0.25))
    def staple_at(V, x0, x1, x2, x3, mu):
        S = np.zeros(4)
        for nu in range(4):
            if nu == mu: continue
            nx_m = [x0, x1, x2, x3]; nx_m[mu] = (nx_m[mu] + 1) % L
            nx_n = [x0, x1, x2, x3]; nx_n[nu] = (nx_n[nu] + 1) % L
            st_f = qmul(qmul(V[nx_m[0],nx_m[1],nx_m[2],nx_m[3],nu],
                             qconj(V[nx_n[0],nx_n[1],nx_n[2],nx_n[3],mu])),
                        qconj(V[x0,x1,x2,x3,nu]))
            S += qconj(st_f)
            bx = [x0, x1, x2, x3]; bx[nu] = (bx[nu] - 1) % L
            bx_m = bx.copy(); bx_m[mu] = (bx_m[mu] + 1) % L
            st_b = qmul(qmul(qconj(V[bx_m[0],bx_m[1],bx_m[2],bx_m[3],nu]),
                             qconj(V[bx[0],bx[1],bx[2],bx[3],mu])),
                        V[bx[0],bx[1],bx[2],bx[3],nu])
            S += qconj(st_b)
        return S

    for _ in range(150):
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        for mu in range(4):
                            S = staple_at(U, x0, x1, x2, x3, mu)
                            u_old = U[x0,x1,x2,x3,mu]
                            du = np.array([1.0, step_sz*np.random.randn(), step_sz*np.random.randn(), step_sz*np.random.randn()])
                            du /= np.linalg.norm(du)
                            u_new = qmul(du, u_old)
                            dS = beta * (np.dot(u_new, S) - np.dot(u_old, S))
                            if dS >= 0 or np.random.rand() < math.exp(dS):
                                U[x0,x1,x2,x3,mu] = u_new

    def wilson_S(V):
        tot = 0.0
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        for mu in range(4):
                            for nu in range(mu+1, 4):
                                nx_m = [x0, x1, x2, x3]; nx_m[mu] = (nx_m[mu] + 1) % L
                                nx_n = [x0, x1, x2, x3]; nx_n[nu] = (nx_n[nu] + 1) % L
                                p = qmul(qmul(V[x0,x1,x2,x3,mu], V[nx_m[0],nx_m[1],nx_m[2],nx_m[3],nu]),
                                         qmul(qconj(V[nx_n[0],nx_n[1],nx_n[2],nx_n[3],mu]), qconj(V[x0,x1,x2,x3,nu])))
                                tot += (1.0 - p[0])
        return tot  # defect >= 0

    def ym_flow_step(V, dt):
        # Euler gradient flow step: U_e -> exp(dt * proj_tangent(S_e * U_e^{-1})) * U_e
        V_new = V.copy()
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        for mu in range(4):
                            S = staple_at(V, x0, x1, x2, x3, mu)
                            u = V[x0,x1,x2,x3,mu]
                            # grad of qdot(u, S) along X_a is qdot(e_a u, S) = (S * u^{-1})_a
                            g = qmul(S, qconj(u))[1:]  # 3-vector
                            nrm = np.linalg.norm(g)
                            if nrm > 1e-12:
                                ang = dt * nrm
                                rot = np.concatenate(([math.cos(ang)], math.sin(ang) * g / nrm))
                                V_new[x0,x1,x2,x3,mu] = qmul(rot, u)
        return V_new

    def phys_hessian_eigs(V, beta_val):
        # Compute Hessian of V_eff = beta * wilson_S(V) + Ric_SU2 (= 2 * I on S^3 tangent!)
        # on the horizontal (Coulomb-gauge transverse) subspace!
        n_links = (L**4) * 4
        dim = n_links * 3
        # Build gauge Jacobian J: (n_sites * 3) -> (n_links * 3)
        n_sites = L**4
        def s_idx(x0, x1, x2, x3):
            return ((x0*L + x1)*L + x2)*L + x3
        def l_idx(x0, x1, x2, x3, mu):
            return s_idx(x0, x1, x2, x3)*4 + mu

        def ad_mat(u):
            # 3x3 orthogonal matrix of Ad(u) acting on pure imaginary quaternions
            R = np.zeros((3, 3))
            for a in range(3):
                ea = np.zeros(4); ea[a+1] = 1.0
                res = qmul(qmul(u, ea), qconj(u))
                R[:, a] = res[1:]
            return R

        J = np.zeros((dim, n_sites * 3))
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        sx = s_idx(x0, x1, x2, x3)
                        for mu in range(4):
                            li = l_idx(x0, x1, x2, x3, mu)
                            nx = [x0, x1, x2, x3]; nx[mu] = (nx[mu] + 1) % L
                            sy = s_idx(*nx)
                            # gauge transform: exp(w_x) U exp(-w_y) = exp(w_x - Ad(U) w_y) U
                            J[3*li:3*li+3, 3*sx:3*sx+3] += np.eye(3)
                            J[3*li:3*li+3, 3*sy:3*sy+3] -= ad_mat(V[x0,x1,x2,x3,mu])

        # Orthonormal basis for horizontal space ker(J^T)
        U_svd, s_svd, _ = np.linalg.svd(J, full_matrices=True)
        rank = np.sum(s_svd > 1e-8)
        Q_hor = U_svd[:, rank:]  # shape (dim, dim - rank)

        # Compute exact Hessian of wilson_S(V) via finite differences of analytical gradient!
        def grad_S(W):
            g = np.zeros(dim)
            for x0 in range(L):
                for x1 in range(L):
                    for x2 in range(L):
                        for x3 in range(L):
                            for mu in range(4):
                                S = staple_at(W, x0, x1, x2, x3, mu)
                                u = W[x0,x1,x2,x3,mu]
                                # grad of (1 - qdot(u, S)) = - (S u^{-1})_{1..3}
                                li = l_idx(x0, x1, x2, x3, mu)
                                g[3*li:3*li+3] = -qmul(S, qconj(u))[1:]
            return g

        eps_h = 1e-5
        H = np.zeros((dim, dim))
        g0 = grad_S(V)
        for col in range(dim):
            li = col // 3
            a = (col % 3) + 1
            mu = li % 4
            s = li // 4
            x3 = s % L; s //= L; x2 = s % L; s //= L; x1 = s % L; x0 = s // L
            Vp = V.copy()
            Vp[x0,x1,x2,x3,mu] = qmul(su2_rot(a, eps_h), V[x0,x1,x2,x3,mu])
            H[:, col] = (grad_S(Vp) - g0) / eps_h
        H = 0.5 * (H + H.T)
        # Note: On S^3 (unit radius, where -Delta u_0 = 3 u_0), Ric_{S^3} = 2 * I_3 in our basis X_a (since [X_1,X_2]=2 X_3)!
        # Check: in our basis X_a, grad^2(-u_0) at u=1 is +I_3, and Bakry-Emery Ric_{S^3} = 2 * I_3!
        H_hor = Q_hor.T @ (beta_val * H + 2.0 * np.eye(dim)) @ Q_hor
        eigs = np.linalg.eigvalsh(H_hor)
        # Also bare Wilson Hessian H_W (without Ric = 2)
        eigs_W = np.linalg.eigvalsh(Q_hor.T @ H @ Q_hor)
        return wilson_S(V) / (6 * L**4), eigs[0], np.sum(eigs < 0), eigs_W[0]

    V = U.copy()
    t_cur = 0.0
    dt = 0.01
    print(f"  Thermal 2^4 SU(2) at beta={beta:.1f} under Yang-Mills gradient flow:")
    for t_target in flow_times:
        while t_cur < t_target - 1e-9:
            V = ym_flow_step(V, dt)
            t_cur += dt
        avg_def, min_be, n_neg, min_w = phys_hessian_eigs(V, beta)
        print(f"    t={t_cur:4.2f} | avg(1-P)={avg_def:.5f} | min_eig(H_W)={min_w:+7.4f} | "
              f"min_eig(beta*H_W + Ric_S3)={min_be:+7.4f} | #neg_modes={n_neg:3d}")

for b in (0.5, 1.0, 2.2):
    build_su2_hessian_and_flow(L=2, beta=b, flow_times=(0.0, 0.05, 0.15, 0.35))

print("\n" + "=" * 80)
print("SHOOTOUT COMPLETE.")
print("=" * 80)
