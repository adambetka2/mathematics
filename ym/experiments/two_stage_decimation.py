#!/usr/bin/env -S uv run python
import math
import numpy as np
from scipy.special import iv

np.set_printoptions(precision=6, suppress=True)


def bessel_Z(r):
    if r < 1e-5: return 1.0 + r*r/8.0 + r**4/192.0
    return float(2.0 * iv(1, r) / r)

def bessel_u(r):
    if r < 1e-6: return r/4.0 - r**3/96.0
    return float(iv(2, r) / iv(1, r))

def bessel_g(r):
    if r < 1e-5: return 0.25 - r*r/96.0
    return float(iv(2, r) / (r * iv(1, r)))


print("=" * 78)
print("[1] RIGOROUS LINEAR-SPLIT + HOLLEY-STROOCK DECIMATED 4D SU(2) DOBRUSHIN BOUND")
print("=" * 78)


def single_R_bound(beta, Rmax=5.0):
    max_osc = 0.0
    max_C_oth = 0.0
    max_C_same = 0.0
    for rho in np.linspace(0.0, Rmax, 120):
        s_lo = (rho - 1.0)**2
        s_hi = (rho + 1.0)**2
        s_mid = 1.0 + rho*rho
        g0 = bessel_g(beta * math.sqrt(s_mid))
        m = 0.5 * beta**2 * g0
        rem_mid = math.log(bessel_Z(beta * math.sqrt(s_mid))) - m * s_mid
        rem_lo = math.log(bessel_Z(beta * math.sqrt(s_lo))) - m * s_lo
        rem_hi = math.log(bessel_Z(beta * math.sqrt(s_hi))) - m * s_hi
        max_osc = max(max_osc, rem_mid - min(rem_lo, rem_hi))

        ss = np.linspace(abs(rho - 1.0), rho + 1.0, 50)
        M_rem = max(beta**2 * abs(bessel_g(beta * s) - g0) * s for s in ss)
        std_bound = 0.5 * beta**2 * g0 + M_rem
        max_C_oth = max(max_C_oth, std_bound)
        max_C_same = max(max_C_same, rho * std_bound)
    return max_osc, max_C_oth, max_C_same

print(f"{'beta':>5} | {'osc6':>7} | {'C_oth':>8} | {'C_same':>8} | {'Row(1/3)':>9} | {'Row(1/4)':>9} | {'Ax(1/3)':>9}")
for beta in [0.22, 0.25, 0.27, 0.28, 0.29, 0.30, 0.31, 0.32, 0.33, 0.35]:
    osc1, C_oth, C_same = single_R_bound(beta, 5.0)
    osc6 = 6.0 * osc1
    raw = 12.0 * C_same + 90.0 * C_oth
    row_13 = math.exp(osc6) * (1.0 / math.sqrt(3.0)) * raw
    row_14 = math.exp(osc6) * 0.5 * raw
    raw_ax1 = 2.0 * (beta / 2.0) + 4.0 * (2.0 * C_same + 11.0 * C_oth)
    row_ax1 = math.exp(4.0 * osc1) * (1.0 / math.sqrt(3.0)) * raw_ax1
    print(f"{beta:5.2f} | {osc6:7.5f} | {C_oth:8.5f} | {C_same:8.5f} | {row_13:9.5f} | {row_14:9.5f} | {row_ax1:9.5f}")


print("\n" + "=" * 78)
print("[2] ADVERSARIAL TEST: MAX Var_0(f) OVER CHORDAL 1-LIP f ON S^1 (d=2) AND S^2 (d=3)")
print("=" * 78)
N1 = 120
ang = np.linspace(0, 2*math.pi, N1, endpoint=False)
pts1 = np.stack([np.cos(ang), np.sin(ang)], axis=1)
C1 = np.linalg.norm(pts1[:, None, :] - pts1[None, :, :], axis=-1)

def max_var_lip(Cmat, w, trials=15):
    n = len(w)
    rng = np.random.default_rng(123)
    best = 0.0
    best_f = None
    for t in range(trials):
        if t == 0:
            f = np.cos(ang) if n == N1 else rng.normal(size=n)
        elif t == 1:
            f = np.sign(rng.normal(size=n)) * 2.0
        else:
            f = rng.normal(size=n) * 3.0
        for _ in range(300):
            m = np.sum(w * f)
            f = f + 3.0 * (f - m)
            f = np.min(f[None, :] + Cmat, axis=1)
            f -= np.sum(w * f)
        v = float(np.sum(w * f**2))
        if v > best:
            best = v; best_f = f.copy()
    return best, best_f

v_s1, f_s1 = max_var_lip(C1, np.ones(N1)/N1, trials=20)
print(f"S^1 (d=2): max Var_0(chordal 1-Lip f) = {v_s1:.6f} (vs 1/2 = 0.500000, f range [{f_s1.min():.4f}, {f_s1.max():.4f}])")

for r in [0.5, 1.0, 2.0]:
    w = np.exp(r * np.cos(ang)); w /= w.sum()
    vr, _ = max_var_lip(C1, w, trials=15)
    print(f"S^1 vMF r={r:3.1f}: max Var_r(chordal 1-Lip f) = {vr:.6f} (vs Var(cos)={np.sum(w*(np.cos(ang)-np.sum(w*np.cos(ang)))**2):.6f}, Var(sin)={np.sum(w*np.sin(ang)**2):.6f})")

rng = np.random.default_rng(555)
U3 = rng.normal(size=(300, 4)); U3 /= np.linalg.norm(U3, axis=1, keepdims=True)
C3 = np.linalg.norm(U3[:, None, :] - U3[None, :, :], axis=-1)
v_s3, _ = max_var_lip(C3, np.ones(300)/300, trials=15)
print(f"S^3 (d=4, 300 pts): max Var_0(chordal 1-Lip f) = {v_s3:.6f} (vs sample max coordinate Var = {max(np.var(U3[:,k]) for k in range(4)):.6f})")


print("\n" + "=" * 78)
print("[3] FULL-SPECTRUM ATTACK 1A: EXACT MIN EIGENVALUE OF Ric_{S^3} + Ric_A + H_W + H_FP")
print("=" * 78)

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
    out = a.copy(); out[..., 1:] *= -1.0; return out

def su2_exp_unit(v):
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    c = np.cos(n)
    s = np.where(n > 1e-12, np.sin(n) / np.where(n > 1e-12, n, 1.0), 1.0 - n**2 / 6.0)
    return np.concatenate([c, s * v], axis=-1)

def ad_su2_mat(q):
    q0, q1, q2, q3 = q[0], q[1], q[2], q[3]
    return np.array([
        [1 - 2*(q2*q2 + q3*q3), 2*(q1*q2 - q0*q3),     2*(q1*q3 + q0*q2)],
        [2*(q1*q2 + q0*q3),     1 - 2*(q1*q1 + q3*q3), 2*(q2*q3 - q0*q1)],
        [2*(q1*q3 - q0*q2),     2*(q2*q3 + q0*q1),     1 - 2*(q1*q1 + q2*q2)],
    ])

N = 16
def sidx2(x0, x1, x2, x3): return ((x0 % 2)*2 + (x1 % 2))*4 + (x2 % 2)*2 + (x3 % 2)
def coords2(s):
    x3 = s % 2; s //= 2; x2 = s % 2; s //= 2; x1 = s % 2; x0 = s // 2
    return x0, x1, x2, x3

plaqs2 = []
for s in range(N):
    x = list(coords2(s))
    for mu in range(4):
        for nu in range(mu + 1, 4):
            xm = x.copy(); xm[mu] = (xm[mu] + 1) % 2
            xn = x.copy(); xn[nu] = (xn[nu] + 1) % 2
            plaqs2.append((s, mu, nu, sidx2(*xm), sidx2(*xn)))

def full_hess_wilson_unit(U, beta):
    nE = 3 * 64
    H = np.zeros((nE, nE))
    eps = 1e-5
    for (s, mu, nu, sm, sn) in plaqs2:
        e_list = [4*s + mu, 4*sm + nu, 4*sn + mu, 4*s + nu]
        U0s = [U[s, mu], U[sm, nu], U[sn, mu], U[s, nu]]
        def p0(vecs):
            Us = [qmul(su2_exp_unit(vecs[k]), U0s[k]) for k in range(4)]
            P = qmul(qmul(Us[0], Us[1]), qmul(qconj(Us[2]), qconj(Us[3])))
            return 1.0 - P[0]
        f0 = p0([np.zeros(3)]*4)
        loc = np.zeros((12, 12))
        for i in range(12):
            vp = [np.zeros(3) for _ in range(4)]; vp[i//3][i%3] = eps
            vm = [np.zeros(3) for _ in range(4)]; vm[i//3][i%3] = -eps
            loc[i, i] = (p0(vp) - 2*f0 + p0(vm)) / (eps**2)
            for j in range(i+1, 12):
                vpp = [np.zeros(3) for _ in range(4)]; vpp[i//3][i%3] += eps; vpp[j//3][j%3] += eps
                vpm = [np.zeros(3) for _ in range(4)]; vpm[i//3][i%3] += eps; vpm[j//3][j%3] -= eps
                vmp = [np.zeros(3) for _ in range(4)]; vmp[i//3][i%3] -= eps; vmp[j//3][j%3] += eps
                vmm = [np.zeros(3) for _ in range(4)]; vmm[i//3][i%3] -= eps; vmm[j//3][j%3] -= eps
                loc[i, j] = loc[j, i] = (p0(vpp) - p0(vpm) - p0(vmp) + p0(vmm)) / (4 * eps**2)
        for a in range(4):
            ia = 3*e_list[a]
            for b in range(4):
                ib = 3*e_list[b]
                H[ia:ia+3, ib:ib+3] += beta * loc[3*a:3*a+3, 3*b:3*b+3]
    return H

def full_ricA_unit(U):
    nV, nE = 48, 192
    dU = np.zeros((nE, nV))
    for s in range(N):
        x = list(coords2(s))
        for mu in range(4):
            y = x.copy(); y[mu] = (y[mu] + 1) % 2; sy = sidx2(*y)
            er = 3*(4*s + mu)
            dU[er:er+3, 3*s:3*s+3] += np.eye(3)
            dU[er:er+3, 3*sy:3*sy+3] -= ad_su2_mat(U[s, mu])
    U_svd, s_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rank = int(np.sum(s_svd > 1e-9))
    Q_H = U_svd[:, rank:]
    V_b = U_svd[:, :rank]
    dim_H = Q_H.shape[1]
    QH_3 = Q_H.reshape(64, 3, dim_H)
    Ric_A = np.zeros((dim_H, dim_H))
    for a in range(rank):
        va = V_b[:, a].reshape(64, 3)
        cx = np.empty_like(QH_3)
        cx[:, 0, :] = va[:, 1:2]*QH_3[:, 2, :] - va[:, 2:3]*QH_3[:, 1, :]
        cx[:, 1, :] = va[:, 2:3]*QH_3[:, 0, :] - va[:, 0:1]*QH_3[:, 2, :]
        cx[:, 2, :] = va[:, 0:1]*QH_3[:, 1, :] - va[:, 1:2]*QH_3[:, 0, :]
        pH = Q_H.T @ cx.reshape(192, dim_H)
        Ric_A += 3.0 * (pH.T @ pH)
    return Q_H, Ric_A

def mc_sweep2(U, beta, rng, sweeps=25):
    U = U.copy()
    for _ in range(sweeps):
        for s in range(N):
            x = list(coords2(s))
            for mu in range(4):
                xm = x.copy(); xm[mu] = (xm[mu] + 1) % 2; sm = sidx2(*xm)
                S = np.zeros(4)
                for nu in range(4):
                    if nu == mu: continue
                    xn = x.copy(); xn[nu] = (xn[nu] + 1) % 2; sn = sidx2(*xn)
                    S += qmul(qmul(U[sm, nu], qconj(U[sn, mu])), qconj(U[s, nu]))
                    xb = x.copy(); xb[nu] = (xb[nu] - 1) % 2; sb = sidx2(*xb)
                    xmb = xm.copy(); xmb[nu] = (xmb[nu] - 1) % 2; smb = sidx2(*xmb)
                    S += qmul(qmul(qconj(U[smb, nu]), qconj(U[sb, mu])), U[sb, nu])
                V = beta * qconj(S)
                for _m in range(3):
                    prop = qmul(su2_exp_unit(rng.normal(scale=0.35, size=3)), U[s, mu])
                    dE = np.dot(prop - U[s, mu], V)
                    if dE >= 0 or rng.random() < math.exp(dE):
                        U[s, mu] = prop
    return U

U_c = rng.normal(size=(N, 4, 4)); U_c /= np.linalg.norm(U_c, axis=-1, keepdims=True)
print(f"{'beta':>5} | {'min(H_W_hor)':>13} | {'min(2+H_W)':>11} | {'min(2+RicA+H_W)':>16} | {'#neg(2+RicA+H_W)':>16}")
for beta in [0.1, 0.2, 0.3, 0.5, 1.0, 1.5, 2.2]:
    U_c = mc_sweep2(U_c, beta, rng, sweeps=30)
    H = full_hess_wilson_unit(U_c, beta)
    QH, RicA = full_ricA_unit(U_c)
    H_hor = QH.T @ H @ QH
    dim_H = QH.shape[1]
    eW = np.linalg.eigvalsh(H_hor)
    e2W = 2.0 + eW
    eTot = np.linalg.eigvalsh(2.0 * np.eye(dim_H) + RicA + H_hor)
    print(f"{beta:5.1f} | {eW.min():+13.4f} | {e2W.min():+11.4f} | {eTot.min():+16.4f} | {int(np.sum(eTot < 0)):16d}")
