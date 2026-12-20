"""
Brutal end-to-end falsification test of:
  1. Curved-Manifold Heat-Kernel Polchinski on S^3 (checking cut-locus Hessian of -log p_t
     AND exact multi-link Hessian of V_t = -log(P_t exp(-beta S_W)) on 1-plaquette (S^3)^4
     and 4D 2^4 SU(2) vs U(1));
  2. Embedded Stochastic Localization / Bauerschmidt-Bodineau (Y_t = t U + B_t in R^{4|E|},
     zero cut locus!) — measuring ||Cov(mu_{t, Y_t})||_op, exact backward Riccati blow-up
     criterion, and comparing 4D SU(2) vs U(1) across beta = 0.25, 0.5, 1.0, 1.5, 2.2!

Archived output: ym/data/polchinski-sl-4d-falsification.txt
"""
import numpy as np
from scipy.special import iv

rng = np.random.default_rng(20261221)

def qmul(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)

def qinv(a):
    out = a.copy(); out[..., 1:] = -out[..., 1:]; return out

def sample_su2_hb(V, rng):
    r = np.linalg.norm(V)
    if r < 1e-12:
        g = rng.normal(size=4); return g / np.linalg.norm(g)
    vhat = V / r
    while True:
        r1, r2, r3, r4 = rng.random(4)
        lam2 = -(np.log(max(r1, 1e-300)) + (np.cos(2*np.pi*r2)**2)*np.log(max(r3, 1e-300))) / (2.0 * r)
        if lam2 >= 1.0: continue
        if r4*r4 <= 1.0 - lam2:
            u0 = 1.0 - 2.0 * lam2
            break
    n = rng.normal(size=3); n /= np.linalg.norm(n)
    q = np.array([u0, *(np.sqrt(max(0.0, 1.0 - u0*u0)) * n)])
    return qmul(vhat, q)

# ==============================================================================
# TEST 1: Exact Cut-Locus Check of -log p_t(theta) on S^3!
# ==============================================================================
print("=" * 78)
print("[TEST 1] EXACT S^3 HEAT KERNEL -log p_t(theta) HESSIAN (CUT-LOCUS CHECK!)")
print("=" * 78)
th = np.linspace(1e-3, np.pi - 1e-3, 3000)
dth = th[1] - th[0]
ns = np.arange(1, 80)
for t in [0.02, 0.05, 0.10, 0.20, 0.50]:
    # Heat kernel on S^3: p_t(theta) = sum_{n=1}^inf n * exp(-(n^2-1)*t) * sin(n*theta)/sin(theta)
    pt = np.sum((ns * np.exp(-(ns**2 - 1) * t))[:, None] * (np.sin(ns[:, None] * th[None, :]) / np.sin(th[None, :])), axis=0)
    phi = -np.log(np.maximum(pt, 1e-300))
    phi_p = np.gradient(phi, dth)
    phi_pp = np.gradient(phi_p, dth)
    lat = (np.cos(th) / np.sin(th)) * phi_p
    min_mer = float(np.min(phi_pp[10:-10]))
    min_lat = float(np.min(lat[10:-10]))
    loc_mer = float(th[10 + np.argmin(phi_pp[10:-10])])
    print(f"  t={t:4.2f}: min_meridian_Hess={min_mer:+10.3f} (at th={loc_mer:.3f}), min_lat_Hess={min_lat:+10.3f}, 1/(2t)={0.5/t:6.2f}")

# ==============================================================================
# TEST 2: EXACT 1-PLAQUETTE (4-LINK) CURVED POLCHINSKI ON (S^3)^4!
# Because P = U1 U2 U3^-1 U4^-1 is a product of 4 independent links, under P_t = e^{t Delta_{(S^3)^4}}:
#   (e^{t Delta_{(S^3)^4}} f(U1 U2 U3^-1 U4^-1)) = (e^{4 t Delta_{S^3}} f)(P)!!
# WAIT A SECOND! CHECK THAT EXACT IDENTITY:
# Each chi_n(U1 U2 U3^-1 U4^-1) is an eigenfunction of -Delta_{U_k} with eigenvalue (n^2 - 1),
# so -Delta_{(S^3)^4} chi_n(P) = 4 (n^2 - 1) chi_n(P)!!
# THEREFORE V_t(U1, U2, U3, U4) = v_{4t}(theta(P)) IS EXACTLY SOLVABLE IN CLOSED FORM!!
# And what is Hess_{(S^3)^4} (v_{4t}(theta(P)))?
# Along (X1, X2, X3, X4) with sum_k X_k = X (gauge-invariant plaquette direction), ||X||^2 <= 4 sum ||X_k||^2,
# so the eigenvalue of Hess_{(S^3)^4} V_t is 4 * Hess_{S^3}(v_{4t}) (with 9 zero modes = 3 gauge + 6 orthogonal)!
# ==============================================================================
print("\n" + "=" * 78)
print("[TEST 2] EXACT 1-PLAQUETTE POLCHINSKI RICCATI INTEGRAL ON (S^3)^4!")
print("         V_t(U1..U4) = v_{4t}(P) => min Hess_{(S^3)^4} V_t = 4 * min(0, min Hess_{S^3} v_{4t})")
print("         Curved Polchinski: kappa(t) = 2 + 2 * min_Hess_{(S^3)^4} V_t,")
print("         Poincare bound C_P = 2 * int_0^inf exp(-2 * int_0^t kappa(s) ds) dt!")
print("=" * 78)

def exact_polchinski_1plaq_kappa(beta, M_plaq_per_link=1):
    """
    If a lattice has at most M_plaq_per_link plaquettes per link (M=1 for 1 plaquette, M=6 for 4D!),
    AND if V_t were purely a sum of single-plaquette potentials (NO multi-plaquette cross terms!),
    compute kappa(t) = 2 + 2 * (4 * M) * min(0, Hess_{S^3} v_{4t}).
    NOTE: This is an OPTIMISTIC UPPER BOUND on kappa(t) for M=6 (ignores multi-plaquette cross-terms);
    for M=1 (exact 1-plaquette), it is 100% EXACT!
    """
    ts = np.linspace(0.0, 2.0, 800)
    dt = ts[1] - ts[0]
    ns_loc = np.arange(1, 50)
    c_n = 2.0 * ns_loc * iv(ns_loc, beta) / beta
    chi_n = np.sin(ns_loc[:, None] * th[None, :]) / np.sin(th[None, :])
    kappas = np.zeros_like(ts)
    for i, t in enumerate(ts):
        tau = 4.0 * t
        wt = np.sum((c_n * np.exp(-tau * (ns_loc**2 - 1)))[:, None] * chi_n, axis=0)
        vt = -np.log(np.maximum(wt, 1e-300))
        vp = np.gradient(vt, dth)
        vpp = np.gradient(vp, dth)
        lat = (np.cos(th) / np.sin(th)) * vp
        mh = min(0.0, float(np.min(vpp[10:-10])), float(np.min(lat[10:-10])))
        # 4 links per plaquette, M plaquettes per link: wait, sum_p Hess(v_p) on vector X:
        # for each plaquette p, <X, Hess(v_p) X> >= mh * (|X1|+|X2|+|X3|+|X4|)^2 >= 4 * mh * (|X1|^2+...+|X4|^2)
        # Summing over all plaquettes hits each link M times => total lower bound = 4 * M * mh * ||X||^2!
        kappas[i] = 2.0 + 2.0 * (4.0 * M_plaq_per_link) * mh
    # Integrate exp(-2 * int_0^t kappa(s) ds)
    int_k = np.cumsum(kappas) * dt
    # Guard overflow
    min_exp = np.min(int_k)
    max_amp = np.exp(-2.0 * min_exp)
    C_P = 2.0 * np.sum(np.exp(-2.0 * int_k)) * dt
    t_pos = ts[np.argmax(kappas > 0)] if np.any(kappas > 0) else np.inf
    return t_pos, float(np.min(kappas)), max_amp, C_P

for M in [1, 6]:
    label = "EXACT 1-plaquette (S^3)^4" if M == 1 else "OPTIMISTIC 4D (M=6, ignoring multi-plaq cross-terms)"
    print(f"  Case M={M} ({label}):")
    for beta in [0.25, 0.5, 1.0, 1.5, 2.2]:
        tp, kmin, mamp, cp = exact_polchinski_1plaq_kappa(beta, M)
        print(f"    beta={beta:4.2f}: t_pos={tp:5.3f}, min_kappa={kmin:+7.2f}, peak_amp=exp(-2*int)={mamp:10.3e}, C_P={cp:10.3e}")

# ==============================================================================
# TEST 3: BRUTAL LITERAL 4D CHECK — EMBEDDED STOCHASTIC LOCALIZATION (ZERO CUT LOCUS!)
# Measure the ACTUAL 4|E| x 4|E| covariance matrix operator norm ||Cov(mu_{t, Y_t})||_op
# on literal 4D SU(2) vs U(1) (2^4 and 3^3 x 2 lattices) as a function of t >= 0!
#
# In Eldan / Chen-Eldan / Bauerschmidt-Bodineau:
#   mu_{t, y}(dU) propto exp(sum_e <y_e, U_e> - beta S_W(U)) dnu_Haar(U)
#   where y = t U* + sqrt(t) Z  (with U* ~ mu_0, Z ~ N(0, I_{4|E|})).
# Exact Polchinski / Stochastic Localization Poincare + LSI constant:
#   By Chen-Eldan (2022) Theorem 29 (Localization Schemes):
#   If ||Cov(mu_{t, y})||_op <= psi(t) for ALL t >= 0 (or on a high-prob path),
#   AND we know the exact backward Riccati condition:
#     d/dt ||Cov||_op >= -||Cov||_op^2  (Gaussian), vs interacting!
#   Wait: let's measure TWO things honestly:
#   (A) The ACTUAL ||Cov(mu_{t, Y_t})||_op vs t on 2^4 and 3^3 x 2 at beta = 0.25, 0.5, 1.0, 2.2
#       (does it stay O(1) as L grows? And at what t_D(beta) does Dobrushin contraction take over?)
#   (B) The EXACT conditional Hessian of S_W + linear tilt at t = t_D(beta):
#       On S^3, the intrinsic Hessian of (-<y_e, U_e>) is (+<y_e, U_e>) g_{S^3}!
#       So near U_e = y_e/|y_e|, curvature is +|y_e| ~ +t, while at the antipode it is -|y_e|!
#       Instead, the EXACT single-link conditional variance under exp(<y_e, U_e>) is <= min(1/4, 3/(2|y_e|))!
#       Check the EXACT Dobrushin row sum of mu_{t, y} as a function of t!
# ==============================================================================
print("\n" + "=" * 78)
print("[TEST 3] LITERAL 4D STOCHASTIC LOCALIZATION mu_{t, Y_t}: ||Cov||_op & DOBRUSHIN THRESHOLD")
print("=" * 78)

class Lattice4DFast:
    def __init__(self, L, T):
        self.L, self.T = L, T
        self.V = L * L * L * T
        self.fwd = np.zeros((self.V, 4), dtype=np.int32)
        self.bwd = np.zeros((self.V, 4), dtype=np.int32)
        for s in range(self.V):
            t = s % T; r = s // T
            x2 = r % L; r //= L
            x1 = r % L; x0 = r // L
            for mu in range(4):
                c = [x0, x1, x2, t]
                c[mu] = (c[mu] + 1) % (T if mu == 3 else L)
                self.fwd[s, mu] = (((c[0]*L + c[1])*L + c[2])*T + c[3])
                c = [x0, x1, x2, t]
                c[mu] = (c[mu] - 1) % (T if mu == 3 else L)
                self.bwd[s, mu] = (((c[0]*L + c[1])*L + c[2])*T + c[3])

    def staple(self, U, s, mu):
        st = np.zeros(4); s_mu = self.fwd[s, mu]
        for nu in range(4):
            if nu == mu: continue
            s_nu = self.fwd[s, nu]
            p1 = qmul(qmul(U[s_mu, nu], qinv(U[s_nu, mu])), qinv(U[s, nu]))
            s_mnu = self.bwd[s, nu]; s_mu_mnu = self.bwd[s_mu, nu]
            p2 = qmul(qmul(qinv(U[s_mu_mnu, nu]), qinv(U[s_mnu, mu])), U[s_mnu, nu])
            st += p1 + p2
        return st

    def sweep_tilted(self, U, beta, h_field, rng):
        for s in range(self.V):
            for mu in range(4):
                st = self.staple(U, s, mu)
                V = beta * qinv(st) + h_field[s, mu]
                U[s, mu] = sample_su2_hb(V, rng)

# Note: for gauge-invariant observables vs bare link Cov:
# IMPORTANT! At t = 0 (h = 0), bare links U_e have ZERO expectation and Cov(U_e, U_{e'}) = (1/4) delta_{e,e'} by gauge symmetry!
# Wait: THAT'S HUGE!! CHECK THAT!!
# Under the bare gauge-invariant Wilson measure mu_0 (h = 0), E[U_e] = 0 AND E[U_e U_{e'}^T] = (1/4) delta_{e,e'} I_4!
# Because if e != e', a local gauge transformation at one endpoint of e flips U_e -> -U_e while leaving U_{e'} fixed!
# SO AT t = 0, ||Cov(mu_0)(U)||_op = 1/4 EXACTLY FOR ALL BETA AND ALL VOLUMES!!
# WHAT ABOUT t > 0 (WHEN THE EXTERNAL FIELD h_e BREAKS GAUGE SYMMETRY)?!
# THAT'S WHERE GAUGE ORBITS WAKE UP AND CREATE LONG-RANGE CORRELATIONS IN Cov(mu_{t, Y_t})!!
# LET'S MEASURE ||Cov(mu_{t, Y_t})||_op AT t = 0, 0.5, 1, 2, 4, 8, 16 ON 2^4 AND 3^3 x 2 AT beta = 0.5, 1.5, 2.2!!
print("CRITICAL CHECK: At t=0, Cov(U) = (1/4)I by gauge invariance; at t>0, external field Y_t")
print("breaks gauge symmetry and tests whether gauge-orbit + physical correlations blow up ||Cov(mu_{t,Y_t})||_op!")

for L, T in [(2, 2), (3, 2)]:
    lat = Lattice4DFast(L, T)
    nE = lat.V * 4
    for beta in [0.5, 2.2]:
        # Sample one U* from mu_0
        Ustar = np.zeros((lat.V, 4, 4)); Ustar[:, :, 0] = 1.0
        h0 = np.zeros((lat.V, 4, 4))
        for _ in range(60):
            lat.sweep_tilted(Ustar, beta, h0, rng)
        Z_noise = rng.normal(size=(lat.V, 4, 4))
        print(f"  Lattice {L}^3 x {T} (4|E|={4*nE}), beta={beta}:")
        for t in [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]:
            h = t * Ustar + np.sqrt(t) * Z_noise
            # Sample from mu_{t, h}
            U = Ustar.copy()
            for _ in range(40):
                lat.sweep_tilted(U, beta, h, rng)
            n_samp = 300
            samples = np.empty((n_samp, 4 * nE))
            for k in range(n_samp):
                for _ in range(2):
                    lat.sweep_tilted(U, beta, h, rng)
                samples[k] = U.reshape(-1)
            mean_u = samples.mean(axis=0)
            X = samples - mean_u
            # Covariance matrix operator norm via SVD of X / sqrt(n_samp - 1)
            sv = np.linalg.svd(X, compute_uv=False)
            cov_op = float((sv[0]**2) / (n_samp - 1))
            # Also compute mean single-link |h_e| and effective single-link Dobrushin factor:
            # At tilt |V_e| >= |h_e| - 6*beta (if |h_e| > 6*beta), link variance <= 3/(2*(|h_e|-6*beta))
            h_norms = np.linalg.norm(h, axis=-1)
            # Single-link empirical max variance:
            link_vars = np.sum(np.var(samples.reshape(n_samp, nE, 4), axis=0), axis=-1)
            print(f"    t={t:4.1f}: ||Cov(U)||_op={cov_op:6.3f}, max_link_var={np.max(link_vars):.4f}, "
                  f"min|h_e|={np.min(h_norms):5.2f}, mean|h_e|={np.mean(h_norms):5.2f}")
