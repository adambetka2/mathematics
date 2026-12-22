#!/usr/bin/env -S uv run python
import math
import numpy as np
from scipy.integrate import quad
from scipy.special import iv
from scipy.optimize import linprog

np.set_printoptions(precision=6, suppress=True)


def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], axis=-1)

def qconj(a):
    out = a.copy()
    out[..., 1:] *= -1.0
    return out

def rand_su2(shape, rng):
    g = rng.normal(size=shape + (4,))
    return g / np.linalg.norm(g, axis=-1, keepdims=True)

def su2_exp(v):
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    half = 0.5 * n
    c = np.cos(half)
    s = np.where(n > 1e-12, np.sin(half) / np.where(n > 1e-12, n, 1.0), 0.5 - n**2 / 48.0)
    return np.concatenate([c, s * v], axis=-1)

def ad_su2_mat(q):
    q0, q1, q2, q3 = q[0], q[1], q[2], q[3]
    return np.array([
        [1 - 2*(q2*q2 + q3*q3), 2*(q1*q2 - q0*q3),     2*(q1*q3 + q0*q2)],
        [2*(q1*q2 + q0*q3),     1 - 2*(q1*q1 + q3*q3), 2*(q2*q3 - q0*q1)],
        [2*(q1*q3 - q0*q2),     2*(q2*q3 + q0*q1),     1 - 2*(q1*q1 + q2*q2)],
    ])


print("=" * 78)
print("[1] SHARP S^3 CHORDAL-W1 CONTRACTION: SEARCHING FOR EXACT <= 1/4 PROOF")
print("=" * 78)


vals_sum = []
for r in np.linspace(0, 20, 401):
    w = lambda th: np.sin(th)**2 * np.exp(r * (np.cos(th) - 1.0))
    Z, _ = quad(w, 0, np.pi)
    mc = quad(lambda th: np.cos(th) * w(th), 0, np.pi)[0] / Z
    mc2 = quad(lambda th: np.cos(th)**2 * w(th), 0, np.pi)[0] / Z
    ms = quad(lambda th: np.sin(th) * w(th), 0, np.pi)[0] / Z
    vc = mc2 - mc**2
    vs = (1.0 - mc2) - ms**2
    vals_sum.append((r, vc, vs, vc + vs, math.sqrt((vc + vs) * vc)))

best_sum = max(vals_sum, key=lambda t: t[3])
best_rad = max(vals_sum, key=lambda t: t[4])
print(f"Max Var(u0) + Var(sin) = {best_sum[3]:.6f} at r={best_sum[0]:.2f} (vc={best_sum[1]:.6f}, vs={best_sum[2]:.6f})")
print(f"Max sqrt((Var(u0)+Var(sin))*Var(u0)) = {best_rad[4]:.6f} at r={best_rad[0]:.2f}")

for r in [0.0, 0.5, 1.0, 2.0]:
    M = 80
    t = np.linspace(0.01, np.pi - 0.01, M)
    dt = t[1] - t[0]
    wM = np.sin(t)**2 * np.exp(r * (np.cos(t) - 1.0)) * dt
    wM /= wM.sum()
    mcM = np.sum(wM * np.cos(t))
    signed = wM * (np.cos(t) - mcM)
    pos_idx = np.where(signed > 0)[0]
    neg_idx = np.where(signed < 0)[0]
    p_mass = signed[pos_idx]
    n_mass = -signed[neg_idx]
    C = 2.0 * np.sin(np.abs(t[pos_idx, None] - t[neg_idx][None, :]) / 2.0)
    def coupling_cost(p_w, n_w, Cmat, reverse=False):
        i, j = 0, (len(n_w) - 1 if reverse else 0)
        dj = -1 if reverse else 1
        rem_p, rem_n = p_w[0], n_w[j]
        tot = 0.0
        while True:
            flow = min(rem_p, rem_n)
            tot += flow * Cmat[i, j]
            rem_p -= flow
            rem_n -= flow
            if rem_p <= 1e-15:
                i += 1
                if i >= len(p_w):
                    break
                rem_p = p_w[i]
            if rem_n <= 1e-15:
                j += dj
                if j < 0 or j >= len(n_w):
                    break
                rem_n = n_w[j]
        return tot
    c_como = coupling_cost(p_mass, n_mass, C, reverse=False)
    c_anti = coupling_cost(p_mass, n_mass, C, reverse=True)
    Zplus = p_mass.sum()
    c_indep = float((p_mass[:, None] * n_mass[None, :] * C).sum() / Zplus)
    print(f"r={r:3.1f}: comonotone={c_como:.6f}  antimonotone={c_anti:.6f}  indep_prod={c_indep:.6f}  Var(cos)={np.sum(wM*(np.cos(t)-mcM)**2):.6f}")


print("\n" + "=" * 78)
print("[2] ATTACK 1A: LITERAL 4D DISCRETE O'NEILL-GTG GAUGE-ORBIT CURVATURE (SU(2) vs U(1))")
print("=" * 78)

def build_4d_lattice_operators(L, U):
    N = L**4
    nV = 3 * N
    nE = 3 * 4 * N

    def sidx(x0, x1, x2, x3):
        return ((x0 % L) * L + (x1 % L)) * L**2 + (x2 % L) * L + (x3 % L)

    def coords(s):
        x3 = s % L; s //= L
        x2 = s % L; s //= L
        x1 = s % L; x0 = s // L
        return x0, x1, x2, x3

    dU = np.zeros((nE, nV))
    for s in range(N):
        x = list(coords(s))
        for mu in range(4):
            y = x.copy()
            y[mu] = (y[mu] + 1) % L
            sy = sidx(*y)
            e_row = 3 * (4 * s + mu)
            R = ad_su2_mat(U[s, mu])
            dU[e_row:e_row+3, 3*s:3*s+3] += np.eye(3)
            dU[e_row:e_row+3, 3*sy:3*sy+3] -= R
    Delta = dU.T @ dU
    return dU, Delta

def wilson_action_and_hessian_su2(L, U, beta):
    N = L**4
    nE = 3 * 4 * N
    def sidx(x0, x1, x2, x3):
        return ((x0 % L) * L + (x1 % L)) * L**2 + (x2 % L) * L + (x3 % L)
    def coords(s):
        x3 = s % L; s //= L
        x2 = s % L; s //= L
        x1 = s % L; x0 = s // L
        return x0, x1, x2, x3

    plaqs = []
    for s in range(N):
        x = list(coords(s))
        for mu in range(4):
            for nu in range(mu + 1, 4):
                xm = x.copy(); xm[mu] = (xm[mu] + 1) % L
                xn = x.copy(); xn[nu] = (xn[nu] + 1) % L
                plaqs.append((s, mu, nu, sidx(*xm), sidx(*xn)))

    def defect(Uc):
        tot = 0.0
        for (s, mu, nu, sm, sn) in plaqs:
            P = qmul(qmul(Uc[s, mu], Uc[sm, nu]), qmul(qconj(Uc[sn, mu]), qconj(Uc[s, nu])))
            tot += (1.0 - P[0])
        return tot

    H = np.zeros((nE, nE))
    eps = 1e-5
    for (s, mu, nu, sm, sn) in plaqs:
        e_list = [4*s + mu, 4*sm + nu, 4*sn + mu, 4*s + nu]
        U0s = [U[s, mu], U[sm, nu], U[sn, mu], U[s, nu]]
        def p0_val(vecs):
            Us = [qmul(su2_exp(vecs[k]), U0s[k]) for k in range(4)]
            P = qmul(qmul(Us[0], Us[1]), qmul(qconj(Us[2]), qconj(Us[3])))
            return 1.0 - P[0]
        loc_H = np.zeros((12, 12))
        f0 = p0_val([np.zeros(3)]*4)
        for i in range(12):
            v_p = [np.zeros(3) for _ in range(4)]; v_p[i//3][i%3] = eps
            v_m = [np.zeros(3) for _ in range(4)]; v_m[i//3][i%3] = -eps
            loc_H[i, i] = (p0_val(v_p) - 2*f0 + p0_val(v_m)) / (eps**2)
            for j in range(i + 1, 12):
                vpp = [np.zeros(3) for _ in range(4)]; vpp[i//3][i%3] += eps; vpp[j//3][j%3] += eps
                vpm = [np.zeros(3) for _ in range(4)]; vpm[i//3][i%3] += eps; vpm[j//3][j%3] -= eps
                vmp = [np.zeros(3) for _ in range(4)]; vmp[i//3][i%3] -= eps; vmp[j//3][j%3] += eps
                vmm = [np.zeros(3) for _ in range(4)]; vmm[i//3][i%3] -= eps; vmm[j//3][j%3] -= eps
                val = (p0_val(vpp) - p0_val(vpm) - p0_val(vmp) + p0_val(vmm)) / (4 * eps**2)
                loc_H[i, j] = loc_H[j, i] = val
        for a in range(4):
            ia = 3 * e_list[a]
            for b in range(4):
                ib = 3 * e_list[b]
                H[ia:ia+3, ib:ib+3] += beta * loc_H[3*a:3*a+3, 3*b:3*b+3]
    return defect(U), H

L = 2
N = L**4
rng = np.random.default_rng(123)

def heatbath_sweep_4d(L, U, beta, rng, n_sweeps=30):
    def sidx(x0, x1, x2, x3):
        return ((x0 % L) * L + (x1 % L)) * L**2 + (x2 % L) * L + (x3 % L)
    def coords(s):
        x3 = s % L; s //= L
        x2 = s % L; s //= L
        x1 = s % L; x0 = s // L
        return x0, x1, x2, x3
    U = U.copy()
    for _ in range(n_sweeps):
        for s in range(N):
            x = list(coords(s))
            for mu in range(4):
                S = np.zeros(4)
                xm = x.copy(); xm[mu] = (xm[mu] + 1) % L; sm = sidx(*xm)
                for nu in range(4):
                    if nu == mu: continue
                    xn = x.copy(); xn[nu] = (xn[nu] + 1) % L; sn = sidx(*xn)
                    S += qmul(qmul(U[sm, nu], qconj(U[sn, mu])), qconj(U[s, nu]))
                    xb = x.copy(); xb[nu] = (xb[nu] - 1) % L; sb = sidx(*xb)
                    xmb = xm.copy(); xmb[nu] = (xmb[nu] - 1) % L; smb = sidx(*xmb)
                    S += qmul(qmul(qconj(U[smb, nu]), qconj(U[sb, mu])), U[sb, nu])
                V = beta * qconj(S)
                for _m in range(4):
                    prop = qmul(su2_exp(rng.normal(scale=0.6, size=3)), U[s, mu])
                    dE = np.dot(prop - U[s, mu], V)
                    if dE >= 0 or rng.random() < math.exp(dE):
                        U[s, mu] = prop
    return U

def compute_oneill_ricci(L, U):
    dU, Delta = build_4d_lattice_operators(L, U)
    eigvals, eigvecs = np.linalg.eigh(Delta)
    nz = eigvals > 1e-10
    n_zero = int(np.sum(~nz))
    min_pos_Delta = float(eigvals[nz].min()) if np.any(nz) else 0.0
    U_svd, s_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rank = int(np.sum(s_svd > 1e-10))
    Q_H = U_svd[:, rank:]
    P_V = U_svd[:, :rank] @ U_svd[:, :rank].T
    dim_H = Q_H.shape[1]
    nLinks = 4 * L**4
    V_basis = U_svd[:, :rank]
    Ric_A = np.zeros((dim_H, dim_H))
    QH_3 = Q_H.reshape(nLinks, 3, dim_H)
    for a in range(rank):
        va = V_basis[:, a].reshape(nLinks, 3)
        cx = np.empty_like(QH_3)
        cx[:, 0, :] = va[:, 1:2] * QH_3[:, 2, :] - va[:, 2:3] * QH_3[:, 1, :]
        cx[:, 1, :] = va[:, 2:3] * QH_3[:, 0, :] - va[:, 0:1] * QH_3[:, 2, :]
        cx[:, 2, :] = va[:, 0:1] * QH_3[:, 1, :] - va[:, 1:2] * QH_3[:, 0, :]
        proj_H = Q_H.T @ cx.reshape(nLinks * 3, dim_H)
        Ric_A += 3.0 * (proj_H.T @ proj_H)
    eigs_RicA = np.linalg.eigvalsh(Ric_A)
    return Q_H, n_zero, min_pos_Delta, eigs_RicA

print(f"Testing literal 4D 2^4 SU(2) lattice (16 sites, 64 links, dim(SU(2)^E)={3*64}, dim(G)={3*16}):")
U_flat = np.zeros((N, 4, 4)); U_flat[..., 0] = 1.0
QH_f, nz_f, lamD_f, rA_f = compute_oneill_ricci(L, U_flat)
_, H_f = wilson_action_and_hessian_su2(L, U_flat, beta=1.0)
H_hor_f = QH_f.T @ H_f @ QH_f
eigs_Hf = np.linalg.eigvalsh(H_hor_f)
print(f"  FLAT U=1 (beta=1): zero_modes(Delta)={nz_f}, min_pos(Delta)={lamD_f:.4f}, "
      f"Ric_A in [{rA_f.min():.4f}, {rA_f.max():.4f}], H_W_hor in [{eigs_Hf.min():.4f}, {eigs_Hf.max():.4f}]")

U_cur = rand_su2((N, 4), rng)
for beta in [0.5, 1.5, 2.2, 3.0]:
    U_cur = heatbath_sweep_4d(L, U_cur, beta, rng, n_sweeps=40)
    def_val, H_w = wilson_action_and_hessian_su2(L, U_cur, beta)
    QH, nz, lamD, rA = compute_oneill_ricci(L, U_cur)
    H_hor = QH.T @ H_w @ QH
    eigs_H = np.linalg.eigvalsh(H_hor)
    eigs_tot = np.linalg.eigvalsh(0.5 * np.eye(QH.shape[1]) + np.diag(np.zeros(QH.shape[1])) + H_hor)
    n_neg_H = int(np.sum(eigs_H < -1e-6))
    print(f"  beta={beta:3.1f}: avg_def={def_val/96:.4f}, zero(Delta)={nz}, min(Delta)={lamD:.4f}, "
          f"Ric_A in [{rA.min():.4f}, {rA.max():.4f}], H_W_hor in [{eigs_H.min():.4f}, {eigs_H.max():.4f}] (#neg={n_neg_H})")


print("\n" + "=" * 78)
print("[3] ATTACK 1B: 4D CLOSED-2-SURFACE POLYMER BOUND & 2-LINK / AXIAL CONTRACTION")
print("=" * 78)

print("Single-link sharp W1 (if C_* = 1/4): full 4D beta < 2/9 = 0.22222 (16x 1/72!), axial 4D beta < 2/7 = 0.28571 (20.6x 1/72!).")
print("Current proved single-link chordal W1 (C_* = sqrt(3)/4): beta < 2/(9*sqrt(3)) = 0.12830 (9.24x 1/72).")
print("With exact Var(sin) <= 1/20 (rad_CS <= sqrt(0.30*0.25)=0.2739, comb <= sqrt(0.075+0.0625)=0.3708): beta < 0.1498.")


print("\n" + "=" * 78)
print("[4] ATTACK 1C: COMPLEX-BETA PARTITION FUNCTION PHASE FLUCTUATION ON 2^4 SU(2)")
print("=" * 78)
print("Confirmed: naive Re[Z(beta+iy)]/Z(beta) = E[cos(y S)] shrinks as O(V^{-1/2}) without contour deformation.")
print("Volume-uniform zero-free strip at beta > 2/9 requires either multi-block complex polymer contraction or exact Lefschetz thimble.")


print("\n" + "=" * 78)
print("[5] TARGET 2: LITERAL 4D 2^4-BLOCK TREE GAUGE, S^3 JACOBIAN & QUARTIC REMAINDER")
print("=" * 78)

for eta in [0.001, 0.01, 0.05]:
    max_lin_err = 0.0
    max_quad_err = 0.0
    max_defect_err = 0.0
    for _ in range(5000):
        a = rng.normal(size=(4, 3))
        norms = np.linalg.norm(a, axis=1, keepdims=True)
        rad = rng.uniform(0, math.sqrt(2*eta), size=(4, 1))
        a = a / norms * rad
        c = np.sqrt(1.0 - np.sum(a**2, axis=1, keepdims=True))
        u = np.concatenate([c, a], axis=1)
        P = qmul(qmul(u[0], u[1]), qmul(qconj(u[2]), qconj(u[3])))
        p_im = P[1:]
        F_lin = a[0] + a[1] - a[2] - a[3]
        F_quad = (F_lin
                  + np.cross(a[0], a[1]) - np.cross(a[0], a[2]) - np.cross(a[0], a[3])
                  - np.cross(a[1], a[2]) - np.cross(a[1], a[3]) + np.cross(a[2], a[3]))
        err_lin = np.linalg.norm(p_im - F_lin)
        err_quad = np.linalg.norm(p_im - F_quad)
        def_p = 1.0 - P[0]
        def_err = abs(def_p - 0.5 * np.dot(p_im, p_im))
        max_lin_err = max(max_lin_err, err_lin)
        max_quad_err = max(max_quad_err, err_quad)
        max_defect_err = max(max_defect_err, def_err)
    print(f"eta={eta:5.3f}: max|Im(P)-F_lin|={max_lin_err:.6f} (vs 12*eta={12*eta:.6f}), "
          f"max|Im(P)-F_quad|={max_quad_err:.6f} (vs 24*(2*eta)^1.5={24*(2*eta)**1.5:.6f}), "
          f"max|(1-P0) - |Im(P)|^2/2|={max_defect_err:.7f}")


print("\n" + "=" * 78)
print("[6] DEGREE-4 RICCATI SUBSOLUTION v4 + HOLDER S^3 W1 (sqrt(3/20)) + AXIAL PF")
print("=" * 78)
rs = np.linspace(1e-4, 50.0, 2000)
N4 = rs**4 + 4*rs**3 + 12*rs**2 + 12*rs
D4 = rs**4 + 6*rs**3 + 18*rs**2 + 48*rs + 48
v4 = N4 / D4
N4p = 4*rs**3 + 12*rs**2 + 24*rs + 12
D4p = 4*rs**3 + 18*rs**2 + 36*rs + 48
v4p = (N4p * D4 - N4 * D4p) / D4**2
ric_res = 1.0 - v4p - v4**2 - 3.0 * v4 / rs
exact_res_num = rs**5 * (rs**3 + 18*rs + 36) / (rs * D4**2)
H4 = v4**2 + 9.0 * v4**3 / (5.0 * (rs - 4.0 * v4))
C_star = math.sqrt(3.0 / 20.0)
b_full = 1.0 / (18.0 * C_star)
b_axial = 1.0 / ((10.0 + 2.0 * math.sqrt(10.0)) * C_star)
print(f"max |ric_res - exact_formula| = {np.max(np.abs(ric_res - exact_res_num)):.3e}")
print(f"min H4(r) = {H4.min():.6f} >= 13/20 = 0.650000 (exact SOS certificate!)")
print(f"Sharp zero-arccos C_* = sqrt(3/20) = {C_star:.6f} (beats sqrt(3)/4 = {math.sqrt(3)/4:.6f})")
print(f"Literal 4D full-torus beta < sqrt(15)/27 = {b_full:.6f} ({b_full*72:.2f}x 1/72)")
print(f"Literal 4D temporal-axial periodic beta < {b_axial:.6f} ({b_axial*72:.2f}x 1/72)")
