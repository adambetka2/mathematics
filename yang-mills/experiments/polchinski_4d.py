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

print("=" * 78)
print("[TEST 1] EXACT S^3 HEAT KERNEL -log p_t(theta) HESSIAN (CUT-LOCUS CHECK!)")
print("=" * 78)
th = np.linspace(1e-3, np.pi - 1e-3, 3000)
dth = th[1] - th[0]
ns = np.arange(1, 80)
for t in [0.02, 0.05, 0.10, 0.20, 0.50]:
    pt = np.sum((ns * np.exp(-(ns**2 - 1) * t))[:, None] * (np.sin(ns[:, None] * th[None, :]) / np.sin(th[None, :])), axis=0)
    phi = -np.log(np.maximum(pt, 1e-300))
    phi_p = np.gradient(phi, dth)
    phi_pp = np.gradient(phi_p, dth)
    lat = (np.cos(th) / np.sin(th)) * phi_p
    min_mer = float(np.min(phi_pp[10:-10]))
    min_lat = float(np.min(lat[10:-10]))
    loc_mer = float(th[10 + np.argmin(phi_pp[10:-10])])
    print(f"  t={t:4.2f}: min_meridian_Hess={min_mer:+10.3f} (at th={loc_mer:.3f}), min_lat_Hess={min_lat:+10.3f}, 1/(2t)={0.5/t:6.2f}")

print("\n" + "=" * 78)
print("[TEST 2] EXACT 1-PLAQUETTE POLCHINSKI RICCATI INTEGRAL ON (S^3)^4!")
print("         V_t(U1..U4) = v_{4t}(P) => min Hess_{(S^3)^4} V_t = 4 * min(0, min Hess_{S^3} v_{4t})")
print("         Curved Polchinski: kappa(t) = 2 + 2 * min_Hess_{(S^3)^4} V_t,")
print("         Poincare bound C_P = 2 * int_0^inf exp(-2 * int_0^t kappa(s) ds) dt!")
print("=" * 78)

def exact_polchinski_1plaq_kappa(beta, M_plaq_per_link=1):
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
        kappas[i] = 2.0 + 2.0 * (4.0 * M_plaq_per_link) * mh
    int_k = np.cumsum(kappas) * dt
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

print("CRITICAL CHECK: At t=0, Cov(U) = (1/4)I by gauge invariance; at t>0, external field Y_t")
print("breaks gauge symmetry and tests whether gauge-orbit + physical correlations blow up ||Cov(mu_{t,Y_t})||_op!")

for L, T in [(2, 2), (3, 2)]:
    lat = Lattice4DFast(L, T)
    nE = lat.V * 4
    for beta in [0.5, 2.2]:
        Ustar = np.zeros((lat.V, 4, 4)); Ustar[:, :, 0] = 1.0
        h0 = np.zeros((lat.V, 4, 4))
        for _ in range(60):
            lat.sweep_tilted(Ustar, beta, h0, rng)
        Z_noise = rng.normal(size=(lat.V, 4, 4))
        print(f"  Lattice {L}^3 x {T} (4|E|={4*nE}), beta={beta}:")
        for t in [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]:
            h = t * Ustar + np.sqrt(t) * Z_noise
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
            sv = np.linalg.svd(X, compute_uv=False)
            cov_op = float((sv[0]**2) / (n_samp - 1))
            h_norms = np.linalg.norm(h, axis=-1)
            link_vars = np.sum(np.var(samples.reshape(n_samp, nE, 4), axis=0), axis=-1)
            print(f"    t={t:4.1f}: ||Cov(U)||_op={cov_op:6.3f}, max_link_var={np.max(link_vars):.4f}, "
                  f"min|h_e|={np.min(h_norms):5.2f}, mean|h_e|={np.mean(h_norms):5.2f}")
