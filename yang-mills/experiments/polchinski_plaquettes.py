import numpy as np
from scipy.special import iv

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

print("\n" + "=" * 78)
print("[PART 2] EXACT 2-PLAQUETTE (SHARED LINK) POLCHINSKI HESSIAN vs. INDEPENDENT SUM!")
print("=" * 78)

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
], axis=-1).reshape(-1, 4)
H_inv = H_pts.copy(); H_inv[:, 1:] = -H_inv[:, 1:]
A_flat = A_g.reshape(-1)
print(f"  S^3 quadrature check: sum(W) = {np.sum(W_g):.12f}, E[h0^2] = {np.sum(W_g * H_pts[:,0]**2):.12f} (exact 0.25)")

ns_char = np.arange(1, 35)
def eval_f_tau(q0, beta, tau):
    th = np.arccos(np.clip(q0, -1.0, 1.0))
    c_n = 2.0 * ns_char * iv(ns_char, beta) / beta * np.exp(-tau * (ns_char**2 - 1))
    s = np.sin(th)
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
    Xh0 = X[0]*H_pts[:,0] - X[1]*H_pts[:,1] - X[2]*H_pts[:,2] - X[3]*H_pts[:,3]
    hY0 = H_pts[:,0]*Y[0] + H_pts[:,1]*Y[1] + H_pts[:,2]*Y[2] + H_pts[:,3]*Y[3]
    val = np.sum(W_g * pt_grid * eval_f_tau(Xh0, beta, 3.0*t) * eval_f_tau(hY0, beta, 3.0*t))
    return -np.log(max(val, 1e-300))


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

print("\n" + "=" * 78)
print("[PART 3] EXACT 4D CLOSED-SURFACE PROLIFERATION / KP THRESHOLD FOR P_t e^{-beta S_W}")
print("=" * 78)
for beta in [0.22, 0.5, 1.0, 1.5, 2.2, 3.0]:
    u_half = float(iv(2, beta) / iv(1, beta))
    u_one  = float(iv(3, beta) / iv(1, beta))
    cube_wt = 4.0 * (u_half ** 6)
    print(f"  beta={beta:4.2f}: u_(1/2)={u_half:.5f}, u_1={u_one:.5f}, 6-plaq cube wt=4*u^6={cube_wt:.3e}, (4*u^6)*4cubes={4*cube_wt:.3e}")
