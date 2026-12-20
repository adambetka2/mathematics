"""
Brutal falsification probes for Path 1 (Giusti-Meyer Shifted-Boundary Thermal Step)
and Path 2 (Wilson-Flowed / Polchinski Renormalized Curvature + O'Neill-GTG Ric_A)
on literal 4D SU(2) vs. U(1) Wilson lattices.

Archived output: ym/data/path1-path2-falsification.txt
"""
import numpy as np
import time

rng = np.random.default_rng(20261220)

# ==============================================================================
# Quaternion / SU(2) helpers (4-vectors [q0, q1, q2, q3] on S^3)
# ==============================================================================
def qmul(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)

def qinv(a):
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out

def qnorm(a):
    n = np.linalg.norm(a, axis=-1, keepdims=True)
    return a / np.maximum(n, 1e-15)

def qad_mat(q):
    """3x3 SO(3) adjoint matrix of unit quaternion q."""
    q0, q1, q2, q3 = q
    return np.array([
        [1 - 2*(q2*q2 + q3*q3), 2*(q1*q2 - q0*q3),     2*(q1*q3 + q0*q2)],
        [2*(q1*q2 + q0*q3),     1 - 2*(q1*q1 + q3*q3), 2*(q2*q3 - q0*q1)],
        [2*(q1*q3 - q0*q2),     2*(q2*q3 + q0*q1),     1 - 2*(q1*q1 + q2*q2)],
    ])

def sample_su2_hb(V, rng):
    """Exact Kennedy-Pendleton heat-bath for exp(u . V) on S^3."""
    r = np.linalg.norm(V)
    if r < 1e-12:
        g = rng.normal(size=4)
        return g / np.linalg.norm(g)
    vhat = V / r
    # Sample u0 in [-1, 1] with density proportional to sqrt(1-u0^2) exp(r u0)
    # Rejection using Kennedy-Pendleton (x = 1 - u0 in [0, 2])
    while True:
        r1 = rng.random()
        r2 = rng.random()
        r3 = rng.random()
        r4 = rng.random()
        # x = -(log(r1) + cos^2(2 pi r2) log(r3)) / r
        lam2 = -(np.log(max(r1, 1e-300)) + (np.cos(2*np.pi*r2)**2)*np.log(max(r3, 1e-300))) / (2.0 * r)
        if lam2 >= 1.0:
            continue
        if r4*r4 <= 1.0 - lam2:
            u0 = 1.0 - 2.0 * lam2
            break
    # Uniform unit 3-vector
    n = rng.normal(size=3)
    n /= np.linalg.norm(n)
    q = np.array([u0, *(np.sqrt(max(0.0, 1.0 - u0*u0)) * n)])
    return qmul(vhat, q)

def sample_u1_metro(angle, staple_re, staple_im, beta, rng, n_hits=4):
    """Metropolis update for U(1) angle theta with exp(beta * Re(e^{i theta} S))."""
    cur_s = beta * (np.cos(angle)*staple_re - np.sin(angle)*staple_im)
    for _ in range(n_hits):
        prop = angle + rng.uniform(-np.pi, np.pi) * min(1.0, 1.5 / max(beta, 0.5))
        new_s = beta * (np.cos(prop)*staple_re - np.sin(prop)*staple_im)
        if new_s >= cur_s or rng.random() < np.exp(new_s - cur_s):
            angle = prop
            cur_s = new_s
    return angle

# ==============================================================================
# 4D Lattice indexing with OPTIONAL Giusti-Meyer spatial shift at t = T-1 -> 0
# ==============================================================================
class Lattice4D:
    def __init__(self, L, T, shift_x=0):
        self.L = L
        self.T = T
        self.shift_x = shift_x
        self.V = L * L * L * T

    def idx(self, x0, x1, x2, t):
        return (((x0 % self.L) * self.L + (x1 % self.L)) * self.L + (x2 % self.L)) * self.T + (t % self.T)

    def coords(self, s):
        t = s % self.T; s //= self.T
        x2 = s % self.L; s //= self.L
        x1 = s % self.L; s //= self.L
        x0 = s % self.L
        return x0, x1, x2, t

    def step(self, s, mu, d=1):
        x0, x1, x2, t = self.coords(s)
        if mu == 0:
            x0 = (x0 + d) % self.L
        elif mu == 1:
            x1 = (x1 + d) % self.L
        elif mu == 2:
            x2 = (x2 + d) % self.L
        else:
            t_new = t + d
            if t_new >= self.T:
                t_new -= self.T
                x0 = (x0 + self.shift_x) % self.L
            elif t_new < 0:
                t_new += self.T
                x0 = (x0 - self.shift_x) % self.L
            t = t_new
        return self.idx(x0, x1, x2, t)

    def build_tables(self):
        self.fwd = np.zeros((self.V, 4), dtype=np.int32)
        self.bwd = np.zeros((self.V, 4), dtype=np.int32)
        for s in range(self.V):
            for mu in range(4):
                self.fwd[s, mu] = self.step(s, mu, +1)
                self.bwd[s, mu] = self.step(s, mu, -1)

    def staple_su2(self, U, s, mu):
        st = np.zeros(4)
        s_mu = self.fwd[s, mu]
        for nu in range(4):
            if nu == mu:
                continue
            # Forward staple: U(s+mu, nu) U(s+nu, mu)^-1 U(s, nu)^-1
            s_nu = self.fwd[s, nu]
            p1 = qmul(qmul(U[s_mu, nu], qinv(U[s_nu, mu])), qinv(U[s, nu]))
            # Backward staple: U(s+mu-nu, nu)^-1 U(s-nu, mu)^-1 U(s-nu, nu)
            s_mnu = self.bwd[s, nu]
            s_mu_mnu = self.bwd[s_mu, nu]
            p2 = qmul(qmul(qinv(U[s_mu_mnu, nu]), qinv(U[s_mnu, mu])), U[s_mnu, nu])
            st += p1 + p2
        return st

    def sweep_su2(self, U, beta, rng):
        for s in range(self.V):
            for mu in range(4):
                st = self.staple_su2(U, s, mu)
                # qdot(u, V) = u . V; plaquette trace = q0(u * st) = u . qinv(st)
                V = beta * qinv(st)
                U[s, mu] = sample_su2_hb(V, rng)

    def plaq_stats_su2(self, U):
        sp_vals, tp_vals = [], []
        max_def = 0.0
        for mu in range(4):
            s_mu = self.fwd[:, mu]
            for nu in range(mu + 1, 4):
                s_nu = self.fwd[:, nu]
                P = qmul(qmul(U[:, mu], U[s_mu, nu]), qmul(qinv(U[s_nu, mu]), qinv(U[:, nu])))
                d = 1.0 - P[:, 0]
                m = float(np.max(d))
                if m > max_def: max_def = m
                if nu == 3: tp_vals.append(d)
                else: sp_vals.append(d)
        sp_m = float(np.mean(sp_vals))
        tp_m = float(np.mean(tp_vals))
        return sp_m, tp_m, 0.5 * (sp_m + tp_m), max_def

    def wilson_flow_step_su2(self, U, dt):
        """Vectorized Euler step of continuous Wilson gradient flow dU/dt = -nabla S_W(U) on SU(2)."""
        U_new = np.empty_like(U)
        for mu in range(4):
            s_mu = self.fwd[:, mu]
            st = np.zeros((self.V, 4))
            for nu in range(4):
                if nu == mu: continue
                s_nu = self.fwd[:, nu]
                p1 = qmul(qmul(U[s_mu, nu], qinv(U[s_nu, mu])), qinv(U[:, nu]))
                s_mnu = self.bwd[:, nu]
                s_mu_mnu = self.bwd[s_mu, nu]
                p2 = qmul(qmul(qinv(U[s_mu_mnu, nu]), qinv(U[s_mnu, mu])), U[s_mnu, nu])
                st += p1 + p2
            W = qmul(U[:, mu], st)
            v = dt * W[:, 1:]
            nv = np.linalg.norm(v, axis=-1, keepdims=True)
            sinc = np.where(nv > 1e-12, np.sin(nv) / np.maximum(nv, 1e-30), 1.0)
            exp_m = np.concatenate([np.cos(nv), -sinc * v], axis=-1)
            U_new[:, mu] = qnorm(qmul(exp_m, U[:, mu]))
        return U_new

    def oneill_and_hessian_su2(self, U, beta):
        """
        Compute exact discrete 4D O'Neill Ricci Ric_A and horizontal Wilson Hessian H_W_hor
        on the orbit space SU(2)^E / SU(2)^V (exact tangent basis: U_e(t) = exp(t X_e) U_e).
        Note: for left-invariant basis with [T_a, T_b] = 2 eps_{abc} T_c (quaternion i,j,k):
          - Unit-speed tangent norm on S^3: ||X||^2 = sum_e |X_e|^2 (with U(t) = (cos t, sin t n) * U)
          - Round S^3 Ricci curvature in this metric: Ric_{S^3} = 2 I
          - Gauge action g_x U_e g_{x+mu}^{-1}: infinitesimal (d_U eps)_e = eps_x - Ad(U_e) eps_{x+mu}
        """
        nE = self.V * 4
        dimE = 3 * nE
        dimV = 3 * self.V

        # Build covariant differential D : R^{dimV} -> R^{dimE}
        D = np.zeros((dimE, dimV))
        for s in range(self.V):
            for mu in range(4):
                e = s * 4 + mu
                s2 = self.fwd[s, mu]
                D[3*e:3*e+3, 3*s:3*s+3] += np.eye(3)
                D[3*e:3*e+3, 3*s2:3*s2+3] -= qad_mat(U[s, mu])

        # SVD of D to get exact orthonormal vertical & horizontal bases!
        u_svd, s_svd, _ = np.linalg.svd(D, full_matrices=True)
        rank_v = int(np.sum(s_svd > 1e-9))
        zero_modes = dimV - rank_v
        V_basis = u_svd[:, :rank_v]      # dimE x rank_v (vertical)
        H_basis = u_svd[:, rank_v:]      # dimE x dimH (horizontal)
        dimH = H_basis.shape[1]
        min_pos_lap = float(s_svd[rank_v - 1]**2) if rank_v > 0 else 0.0

        # O'Neill tensor: for horizontal X, Y: A_X Y = (1/2) [X, Y]^V.
        # In unit-speed S^3 basis (X_e in R^3, quaternion commutator [i,j]=2k => [X,Y]_e = 2 (X_e x Y_e)):
        # Ric_A(X, X) = 3 * sum_k ||A_X E_k||^2 = 3 * sum_a sum_k (1/4) <V_a, 2 (X x E_k)>^2
        #             = 3 * sum_a sum_k <V_a, X x E_k>^2!
        # Wait: let's build the exact matrix M_A of the quadratic form X -> 3 * sum_{a,k} <V_a, X x E_k>^2!
        # Equivalently: <V_a, X x E_k> = <E_k, V_a x X> = (H^T (V_a x X))_k,
        # so sum_k <V_a, X x E_k>^2 = || H^T (V_a x X) ||^2!
        # Even faster: for each basis vector X = H_j, compute 3 * sum_a ||H^T (V_a x H_j)||^2?
        # Wait: that only gives diagonal; build the exact symmetric matrix Ric_A = 3 * sum_a (H^T [V_a x] H)^T (H^T [V_a x] H)!
        # Let's do it fast by vectorizing over links e!
        H_3 = H_basis.reshape(nE, 3, dimH) # (nE, 3, dimH)
        V_3 = V_basis.reshape(nE, 3, rank_v)
        Ric_A = np.zeros((dimH, dimH))
        for a in range(rank_v):
            va = V_3[:, :, a] # (nE, 3)
            # cross(va, H_3) has shape (nE, 3, dimH)
            cr = np.cross(va[:, :, None], H_3, axisa=1, axisb=1, axisc=1)
            # Project onto H: C_a = H^T @ cr.reshape(dimE, dimH)
            Ca = H_basis.T @ cr.reshape(dimE, dimH)
            Ric_A += Ca.T @ Ca
        Ric_A *= 3.0
        ev_RicA = np.linalg.eigvalsh(Ric_A)

        # Exact Wilson Hessian H_W (of S_def = sum_p (1 - q0(P_p))) in the SAME unit-speed tangent basis!
        # For a plaquette P = U1 U2 U3^{-1} U4^{-1}, parameterize U_k(t) = exp(t X_k) U_k where exp(t X) = (cos t, sin t X).
        # Compute exact analytic 2nd derivative via finite difference of exact analytic gradient (1e-6 accuracy -> 1e-11 Hessian)!
        def grad_S_def(U_cfg):
            # Vectorized over all V sites simultaneously (~100x faster!)
            g = np.zeros((self.V, 4, 3))
            for mu in range(4):
                s_mu = self.fwd[:, mu]
                st = np.zeros((self.V, 4))
                for nu in range(4):
                    if nu == mu: continue
                    s_nu = self.fwd[:, nu]
                    p1 = qmul(qmul(U_cfg[s_mu, nu], qinv(U_cfg[s_nu, mu])), qinv(U_cfg[:, nu]))
                    s_mnu = self.bwd[:, nu]
                    s_mu_mnu = self.bwd[s_mu, nu]
                    p2 = qmul(qmul(qinv(U_cfg[s_mu_mnu, nu]), qinv(U_cfg[s_mnu, mu])), U_cfg[s_mnu, nu])
                    st += p1 + p2
                W = qmul(U_cfg[:, mu], st)
                g[:, mu, :] = W[:, 1:]
            return g.reshape(-1)

        # Build H_W_hor = H^T H_W H directly by directional finite differences along H_basis!
        eps = 1e-6
        HW_hor = np.zeros((dimH, dimH))
        U_flat = U.reshape(nE, 4)
        for j in range(dimH):
            hj = H_basis[:, j].reshape(nE, 3)
            # U_plus = exp(+eps hj) U, U_minus = exp(-eps hj) U
            norms = np.linalg.norm(hj, axis=1, keepdims=True)
            ang = eps * norms
            sinc = np.where(ang > 1e-12, np.sin(ang) / np.maximum(norms, 1e-30), eps)
            exp_p = np.concatenate([np.cos(ang), sinc * hj], axis=1)
            exp_m = np.concatenate([np.cos(ang), -sinc * hj], axis=1)
            Up = qmul(exp_p, U_flat).reshape(self.V, 4, 4)
            Um = qmul(exp_m, U_flat).reshape(self.V, 4, 4)
            dg = (grad_S_def(Up) - grad_S_def(Um)) / (2.0 * eps)
            HW_hor[:, j] = H_basis.T @ dg
        HW_hor = 0.5 * (HW_hor + HW_hor.T)
        ev_HW = np.linalg.eigvalsh(HW_hor)
        ev_BE = np.linalg.eigvalsh(2.0 * np.eye(dimH) + Ric_A + beta * HW_hor)
        return {
            "dimH": dimH, "zero_modes": zero_modes, "min_pos_lap": min_pos_lap,
            "RicA_min": float(ev_RicA[0]), "RicA_max": float(ev_RicA[-1]),
            "HW_min": float(ev_HW[0]), "HW_max": float(ev_HW[-1]),
            "HW_nneg": int(np.sum(ev_HW < -1e-6)),
            "BE_min": float(ev_BE[0]), "BE_nneg": int(np.sum(ev_BE < -1e-6)),
        }

# ==============================================================================
# PROBE 2A: Exact 1-Plaquette Heat-Kernel (Polchinski) Flow: SU(2) vs. U(1)
# ==============================================================================
print("=" * 78)
print("[PROBE 2A] EXACT 1-PLAQUETTE POLCHINSKI / HEAT-KERNEL FLOW: SU(2) vs. U(1)")
print("=" * 78)
from scipy.special import iv

def polchinski_1plaq_su2(beta, t_list):
    """
    Exact heat-kernel evolution of w_0(theta) = exp(beta * cos(theta)) on S^3 (SU(2)):
      w_t(theta) = sum_{n=1}^{N} n * (2 I_n(beta) / beta) * exp(-t * (n^2 - 1)) * (sin(n theta)/sin(theta))
    Wait: check eigenvalue of -Delta_{S^3} on character chi_j (dim n = 2j+1):
      -Delta_{S^3} chi_j = 4 j (j + 1) chi_j = (n^2 - 1) chi_j (in unit-speed S^3 metric where lambda_1 = 3 for n=2!).
    And Ric_{S^3} = 2!
    Compute min_{theta in [0, pi]} (2 + V_t''(theta)) where V_t(theta) = -log w_t(theta).
    """
    th = np.linspace(1e-4, np.pi - 1e-4, 2000)
    dth = th[1] - th[0]
    ns = np.arange(1, 50)
    # Fourier-character coeff of exp(beta cos theta) on S^3:
    # (2/pi) int_0^pi sin^2(theta) exp(beta cos theta) (sin(n theta)/sin(theta)) dtheta = 2 n I_n(beta) / beta!
    # Wait: int_0^pi (2/pi) sin(theta) sin(n theta) exp(beta cos theta) dtheta = 2 n I_n(beta) / beta!
    c_n = 2.0 * ns * iv(ns, beta) / beta
    chi_n = np.sin(ns[:, None] * th[None, :]) / np.sin(th[None, :]) # (N, M)
    res = []
    for t in t_list:
        wt = np.sum((c_n * np.exp(-t * (ns**2 - 1)))[:, None] * chi_n, axis=0)
        Vt = -np.log(np.maximum(wt, 1e-300))
        Vpp = np.gradient(np.gradient(Vt, dth), dth)
        # Note on S^3, intrinsic Hessian along meridian is V_t''(theta), and along S^2 latitude is cot(theta)*V_t'(theta)!
        Vp = np.gradient(Vt, dth)
        lat = (np.cos(th) / np.sin(th)) * Vp
        min_hess = min(np.min(Vpp[5:-5]), np.min(lat[5:-5]))
        res.append((t, min_hess, 2.0 + min_hess))
    return res

def polchinski_1plaq_u1(beta, t_list):
    """Exact heat-kernel evolution of exp(beta cos theta) on S^1 (U(1)): -Delta chi_n = n^2 chi_n, Ric_{S^1} = 0!"""
    th = np.linspace(0, np.pi, 2000)
    dth = th[1] - th[0]
    ns = np.arange(0, 50)
    c_n = iv(ns, beta) * np.where(ns == 0, 1.0, 2.0)
    cos_n = np.cos(ns[:, None] * th[None, :])
    res = []
    for t in t_list:
        wt = np.sum((c_n * np.exp(-t * (ns**2)))[:, None] * cos_n, axis=0)
        Vt = -np.log(np.maximum(wt, 1e-300))
        Vpp = np.gradient(np.gradient(Vt, dth), dth)
        min_hess = np.min(Vpp[5:-5])
        res.append((t, min_hess, 0.0 + min_hess))
    return res

for beta in [1.0, 2.2, 3.0]:
    ts = [0.0, 0.05, 0.1, 0.2, 0.4, 0.8]
    r_su2 = polchinski_1plaq_su2(beta, ts)
    r_u1  = polchinski_1plaq_u1(beta, ts)
    print(f"beta={beta:.1f}:")
    for (t, h2, be2), (_, h1, be1) in zip(r_su2, r_u1):
        print(f"  t={t:4.2f} | SU(2): minHess={h2:+7.3f}, Ric+Hess={be2:+7.3f} | U(1): minHess={h1:+7.3f}, Ric+Hess={be1:+7.3f}")

# ==============================================================================
# PROBE 2B: Wilson Flow on Thermalized Literal 4D SU(2) (2^4 vs 3^4 scaling!)
# ==============================================================================
print("\n" + "=" * 78)
print("[PROBE 2B] WILSON-FLOWED CURVATURE & VOLUME SCALING OF Ric_A ON 4D SU(2)")
print("=" * 78)
for L, T in [(2, 2), (3, 2)]:
    lat = Lattice4D(L, T, shift_x=0)
    lat.build_tables()
    for beta in [2.2]:
        U = np.zeros((lat.V, 4, 4))
        U[:, :, 0] = 1.0
        for _ in range(80):
            lat.sweep_su2(U, beta, rng)
        print(f"Lattice {L}^3 x {T} (V={lat.V}, links={4*lat.V}), beta={beta}:")
        U_flow = U.copy()
        t_cur = 0.0
        checkpoints = [0.0, 0.05, 0.15, 0.35, 0.70]
        dt = 0.01
        for t_target in checkpoints:
            while t_cur + 1e-9 < t_target:
                U_flow = lat.wilson_flow_step_su2(U_flow, dt)
                t_cur += dt
            sp, tp, tot, mdef = lat.plaq_stats_su2(U_flow)
            if lat.V <= 20:
                info = lat.oneill_and_hessian_su2(U_flow, beta)
                print(f"  t={t_cur:4.2f}: avg_def={tot:.4f}, max_def={mdef:.4f} | "
                      f"Ric_A in [{info['RicA_min']:.4f}, {info['RicA_max']:.4f}] | "
                      f"HW_hor in [{info['HW_min']:+.4f}, {info['HW_max']:+.4f}] (#neg={info['HW_nneg']}/{info['dimH']}) | "
                      f"2+RicA+b*HW min={info['BE_min']:+.4f} (#neg={info['BE_nneg']})")
            else:
                # For 3^3x2 (V=54, dimE=648, dimV=162), compute Ric_A_min and HW_hor_min directly!
                info = lat.oneill_and_hessian_su2(U_flow, beta)
                print(f"  t={t_cur:4.2f}: avg_def={tot:.4f}, max_def={mdef:.4f} | "
                      f"Ric_A in [{info['RicA_min']:.4f}, {info['RicA_max']:.4f}] | "
                      f"HW_hor in [{info['HW_min']:+.4f}, {info['HW_max']:+.4f}] (#neg={info['HW_nneg']}/{info['dimH']}) | "
                      f"2+RicA+b*HW min={info['BE_min']:+.4f} (#neg={info['BE_nneg']})")

# ==============================================================================
# PROBE 1: Giusti-Meyer Shifted vs. Periodic Plaquette Energy Difference (SU(2) vs U(1))
# ==============================================================================
print("\n" + "=" * 78)
print("[PROBE 1] GIUSTI-MEYER SHIFTED vs. PERIODIC PLAQUETTE ENERGY (4D SU(2) vs. U(1))")
print("=" * 78)

def run_shifted_vs_periodic_su2(L, T, beta, n_therm=100, n_meas=250):
    lat_p = Lattice4D(L, T, shift_x=0); lat_p.build_tables()
    lat_s = Lattice4D(L, T, shift_x=1); lat_s.build_tables()
    Up = np.zeros((lat_p.V, 4, 4)); Up[:, :, 0] = 1.0
    Us = np.zeros((lat_s.V, 4, 4)); Us[:, :, 0] = 1.0
    for _ in range(n_therm):
        lat_p.sweep_su2(Up, beta, rng)
        lat_s.sweep_su2(Us, beta, rng)
    dp_list, ds_list = [], []
    sp_p_list, tp_p_list, sp_s_list, tp_s_list = [], [], [], []
    for _ in range(n_meas):
        lat_p.sweep_su2(Up, beta, rng)
        lat_s.sweep_su2(Us, beta, rng)
        sp_p, tp_p, tot_p, _ = lat_p.plaq_stats_su2(Up)
        sp_s, tp_s, tot_s, _ = lat_s.plaq_stats_su2(Us)
        dp_list.append(tot_p); ds_list.append(tot_s)
        sp_p_list.append(sp_p); tp_p_list.append(tp_p)
        sp_s_list.append(sp_s); tp_s_list.append(tp_s)
    dp, ds = np.array(dp_list), np.array(ds_list)
    diff = np.mean(ds) - np.mean(dp)
    err = np.sqrt(np.var(ds)/len(ds) + np.var(dp)/len(dp))
    # Recall: S_plaq = 6*V*(1 - avg_def), so d/dbeta log(Z_shift/Z_per) = 6*V*(avg_def_per - avg_def_shift) = -6*V*diff!
    # Dimensionless thermal derivative per spatial volume: (L^3 T) * (T^3) ... just report diff = <def>_shift - <def>_per and 6*V*diff!
    diff_sp = np.mean(sp_s_list) - np.mean(sp_p_list)
    diff_tp = np.mean(tp_s_list) - np.mean(tp_p_list)
    return diff, err, diff_sp, diff_tp, np.mean(dp)

def run_shifted_vs_periodic_u1(L, T, beta, n_therm=100, n_meas=250):
    lat_p = Lattice4D(L, T, shift_x=0); lat_p.build_tables()
    lat_s = Lattice4D(L, T, shift_x=1); lat_s.build_tables()
    th_p = np.zeros((lat_p.V, 4))
    th_s = np.zeros((lat_s.V, 4))
    def sweep_u1(lat, th):
        for s in range(lat.V):
            for mu in range(4):
                s_mu = lat.fwd[s, mu]
                sr, si = 0.0, 0.0
                for nu in range(4):
                    if nu == mu: continue
                    s_nu = lat.fwd[s, nu]
                    ang1 = th[s_mu, nu] - th[s_nu, mu] - th[s, nu]
                    s_mnu = lat.bwd[s, nu]; s_mu_mnu = lat.bwd[s_mu, nu]
                    ang2 = -th[s_mu_mnu, nu] - th[s_mnu, mu] + th[s_mnu, nu]
                    sr += np.cos(ang1) + np.cos(ang2)
                    si += np.sin(ang1) + np.sin(ang2)
                th[s, mu] = sample_u1_metro(th[s, mu], sr, si, beta, rng, n_hits=3)
    def def_u1(lat, th):
        tot = 0.0; cnt = 0
        for s in range(lat.V):
            for mu in range(4):
                s_mu = lat.fwd[s, mu]
                for nu in range(mu + 1, 4):
                    s_nu = lat.fwd[s, nu]
                    ang = th[s, mu] + th[s_mu, nu] - th[s_nu, mu] - th[s, nu]
                    tot += 1.0 - np.cos(ang); cnt += 1
        return tot / cnt
    for _ in range(n_therm):
        sweep_u1(lat_p, th_p); sweep_u1(lat_s, th_s)
    dp_list, ds_list = [], []
    for _ in range(n_meas):
        sweep_u1(lat_p, th_p); sweep_u1(lat_s, th_s)
        dp_list.append(def_u1(lat_p, th_p)); ds_list.append(def_u1(lat_s, th_s))
    dp, ds = np.array(dp_list), np.array(ds_list)
    diff = np.mean(ds) - np.mean(dp)
    err = np.sqrt(np.var(ds)/len(ds) + np.var(dp)/len(dp))
    return diff, err, np.mean(dp)

print("4D 4^3 x 2 Lattice (compact T=2 to maximize signal-to-noise):")
for beta in [0.8, 1.5, 2.2, 3.0]:
    d2, e2, dsp2, dtp2, avg2 = run_shifted_vs_periodic_su2(4, 2, beta, n_therm=80, n_meas=200)
    print(f"  SU(2) beta={beta:3.1f}: avg_def={avg2:.4f} | Delta_def(shift-per)={d2:+.5f} +/- {e2:.5f} (sp={dsp2:+.5f}, tp={dtp2:+.5f}) | d/db log(Zs/Zp)={-6*128*d2:+.3f}")

print("4D 4^3 x 2 U(1) comparison (confined beta=0.8 vs Coulomb massless beta=1.5, 2.2):")
for beta in [0.8, 1.5, 2.2]:
    d1, e1, avg1 = run_shifted_vs_periodic_u1(4, 2, beta, n_therm=80, n_meas=200)
    print(f"  U(1)  beta={beta:3.1f}: avg_def={avg1:.4f} | Delta_def(shift-per)={d1:+.5f} +/- {e1:.5f} | d/db log(Zs/Zp)={-6*128*d1:+.3f}")
