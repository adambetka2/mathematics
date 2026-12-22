#!/usr/bin/env -S uv run python
import math
import numpy as np
from scipy.special import iv

np.set_printoptions(precision=6, suppress=True)


def bessel_Z(r):
    r = np.asarray(r, dtype=float)
    out = np.empty_like(r)
    small = r < 1e-4
    rs = r[small]
    out[small] = 1.0 + rs**2 / 8.0 + rs**4 / 192.0
    rb = r[~small]
    out[~small] = 2.0 * iv(1, rb) / rb
    return out


print("=" * 78)
print("[1] FALSIFICATION TEST: SPECTRAL GAP lambda_1(mu_f) OF DECIMATED SINGLE-LINK MEASURE")
print("=" * 78)


def radial_lambda1_s3(Phi_func, N=250):
    h = math.pi / N
    th = (np.arange(N) + 0.5) * h
    th_half = np.arange(1, N) * h
    w_c = np.sin(th)**2 * np.exp(Phi_func(th) - np.max(Phi_func(th)))
    w_e = np.sin(th_half)**2 * np.exp(Phi_func(th_half) - np.max(Phi_func(th)))
    inv_sq = 1.0 / np.sqrt(w_c * h)
    diag = np.zeros(N)
    off = np.zeros(N - 1)
    for i in range(N - 1):
        c = w_e[i] / h
        diag[i] += c * inv_sq[i]**2
        diag[i + 1] += c * inv_sq[i + 1]**2
        off[i] = -c * inv_sq[i] * inv_sq[i + 1]
    from scipy.linalg import eigh_tridiagonal
    eigs = eigh_tridiagonal(diag, off, eigvals_only=True)
    return float(eigs[1])

def trans_lambda1_s3(Phi_func, N=250):
    h = math.pi / N
    th = (np.arange(N) + 0.5) * h
    th_half = np.arange(1, N) * h
    w_c = np.sin(th)**2 * np.exp(Phi_func(th) - np.max(Phi_func(th)))
    w_e = np.sin(th_half)**2 * np.exp(Phi_func(th_half) - np.max(Phi_func(th)))
    inv_sq = 1.0 / np.sqrt(w_c * h)
    diag = 2.0 / (np.sin(th)**2)
    off = np.zeros(N - 1)
    for i in range(N - 1):
        c = w_e[i] / h
        diag[i] += c * inv_sq[i]**2
        diag[i + 1] += c * inv_sq[i + 1]**2
        off[i] = -c * inv_sq[i] * inv_sq[i + 1]
    from scipy.linalg import eigh_tridiagonal
    eigs = eigh_tridiagonal(diag, off, eigvals_only=True)
    return float(eigs[0])

print("Checking exact radial & transverse lambda_1 on S^3 for extreme decimated potentials:")
print(f"  Free Haar (beta=0): rad={radial_lambda1_s3(lambda t: np.zeros_like(t)):.5f}, "
      f"trans={trans_lambda1_s3(lambda t: np.zeros_like(t)):.5f} (exact = 3.00000)")

for beta in [0.25, 0.30, 0.35, 0.50, 1.00]:
    phi_A = lambda t, b=beta: 6.0 * np.log(bessel_Z(b * np.sqrt(26.0 + 10.0 * np.cos(t))))
    phi_B = lambda t, b=beta: (3.0 * np.log(bessel_Z(b * np.sqrt(26.0 + 10.0 * np.cos(t)))) +
                               3.0 * np.log(bessel_Z(b * np.sqrt(26.0 - 10.0 * np.cos(t)))))
    phi_C = lambda t, b=beta: (3.0 * np.log(bessel_Z(b * np.sqrt(2.0 + 2.0 * np.cos(t)))) +
                               3.0 * np.log(bessel_Z(b * np.sqrt(2.0 - 2.0 * np.cos(t)))))
    rA, tA = radial_lambda1_s3(phi_A), trans_lambda1_s3(phi_A)
    rB, tB = radial_lambda1_s3(phi_B), trans_lambda1_s3(phi_B)
    rC, tC = radial_lambda1_s3(phi_C), trans_lambda1_s3(phi_C)
    print(f"  beta={beta:4.2f}: All+5 (rad={rA:.4f}, tr={tA:.4f}) | "
          f"3(+5)+3(-5) (rad={rB:.4f}, tr={tB:.4f}) | 3(+1)+3(-1) (rad={rC:.4f}, tr={tC:.4f})")



print("\n--- BREAKTHROUGH CHECK: LINEAR vMF EXTRACTION + HOLLEY-STROOCK ON O(beta^4) REMAINDER! ---")
print(f"{'beta':>5} | {'osc_naive(6)':>12} | {'osc_mid(6)':>10} | {'HS_lam1':>8} | {'BE_lam1':>8} | {'RowSum(HS)':>10} | {'RowSum(BE)':>10}")

def bessel_u_s(r):
    if r < 1e-6: return r/4.0 - r**3/96.0
    return float(iv(2, r) / iv(1, r))

def bessel_g_s(r):
    if r < 1e-5: return 0.25 - r*r/96.0
    return float(iv(2, r) / (r * iv(1, r)))

def bessel_gp_s(r):
    if r < 1e-4: return -r / 48.0
    u = bessel_u_s(r)
    return (1.0 - u*u - 4.0*u/r) / r

def exact_M_same_s(beta, Rmax=5.0):
    best = 0.0
    for rho in np.linspace(0.0, Rmax, 60):
        for cos_t in np.linspace(-1.0, 1.0, 41):
            a = rho * cos_t
            b = rho * math.sqrt(max(0.0, 1.0 - cos_t*cos_t))
            s = math.sqrt(max(1e-12, (1.0 + a)**2 + b*b))
            r = beta * s
            c1 = beta**2 * bessel_g_s(r)
            c2 = beta**3 * bessel_gp_s(r) / s
            best = max(best, abs(-c1 * a + c2 * b * b), c1 * rho)
    return best

for beta in [0.22, 0.24, 0.25, 0.26, 0.27, 0.28, 0.29, 0.30, 0.32]:
    max_osc_naive = 0.0
    max_osc_mid = 0.0
    for rho in np.linspace(0.0, 5.0, 100):
        s_lo = (rho - 1.0)**2
        s_hi = (rho + 1.0)**2
        s_mid = 1.0 + rho*rho
        h_lo = (beta**2 / 8.0) * s_lo - math.log(float(bessel_Z(beta * math.sqrt(s_lo))))
        h_hi = (beta**2 / 8.0) * s_hi - math.log(float(bessel_Z(beta * math.sqrt(s_hi))))
        max_osc_naive = max(max_osc_naive, h_hi - h_lo)
        m = (beta**2 / 2.0) * bessel_g_s(beta * math.sqrt(s_mid))
        rem_mid = math.log(float(bessel_Z(beta * math.sqrt(s_mid)))) - m * s_mid
        rem_lo = math.log(float(bessel_Z(beta * math.sqrt(s_lo)))) - m * s_lo
        rem_hi = math.log(float(bessel_Z(beta * math.sqrt(s_hi)))) - m * s_hi
        max_osc_mid = max(max_osc_mid, rem_mid - min(rem_lo, rem_hi))
    osc_n6 = 6.0 * max_osc_naive
    osc_m6 = 6.0 * max_osc_mid
    hs_lam1 = 3.0 * math.exp(-osc_m6)
    h_min = 6.0 * min(beta**2 * bessel_g_s(beta * abs(rho - 1.0)) * (-rho)
                      for rho in np.linspace(0.0, 5.0, 100))
    be_lam1 = 1.5 * (2.0 + h_min)
    M_oth = beta**2 / 4.0
    M_sam = exact_M_same_s(beta, 5.0)
    num = 12.0 * M_sam + 90.0 * M_oth
    print(f"{beta:5.2f} | {osc_n6:12.5f} | {osc_m6:10.5f} | {hs_lam1:8.4f} | {be_lam1:8.4f} | "
          f"{num/hs_lam1:10.5f} | {num/be_lam1:10.5f}")



print("\n" + "=" * 78)
print("[2] ATTACK 1A: FULL O'NEILL + FADDEEV-POPOV (1/2 log det Delta_U) HESSIAN ON 2^4 SU(2)")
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

def build_delta_and_logdet(L, U):
    N = L**4
    nV, nE = 3 * N, 3 * 4 * N
    def sidx(x0, x1, x2, x3):
        return ((x0 % L) * L + (x1 % L)) * L**2 + (x2 % L) * L + (x3 % L)
    def coords(s):
        x3 = s % L; s //= L; x2 = s % L; s //= L; x1 = s % L; x0 = s // L
        return x0, x1, x2, x3
    dU = np.zeros((nE, nV))
    for s in range(N):
        x = list(coords(s))
        for mu in range(4):
            y = x.copy(); y[mu] = (y[mu] + 1) % L; sy = sidx(*y)
            e_row = 3 * (4 * s + mu)
            dU[e_row:e_row+3, 3*s:3*s+3] += np.eye(3)
            dU[e_row:e_row+3, 3*sy:3*sy+3] -= ad_su2_mat(U[s, mu])
    Delta = dU.T @ dU
    eigs = np.linalg.eigvalsh(Delta)
    nz = eigs > 1e-9
    return dU, Delta, float(0.5 * np.sum(np.log(eigs[nz])))

L = 2; N = 16
rng = np.random.default_rng(77)

def sidx2(x0, x1, x2, x3):
    return ((x0 % 2) * 2 + (x1 % 2)) * 4 + (x2 % 2) * 2 + (x3 % 2)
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

def defect2(U):
    tot = 0.0
    for (s, mu, nu, sm, sn) in plaqs2:
        P = qmul(qmul(U[s, mu], U[sm, nu]), qmul(qconj(U[sn, mu]), qconj(U[s, nu])))
        tot += (1.0 - P[0])
    return tot

def mc_sweep2(U, beta, rng, sweeps=30):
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
print(f"{'beta':>5} | {'d2_W min..max':>19} | {'d2_FP min..max':>19} | {'2 + d2_W + d2_FP min':>20}")
for beta in [0.1, 0.2, 0.3, 0.5, 1.0, 2.2, 3.0]:
    U_c = mc_sweep2(U_c, beta, rng, sweeps=25)
    dU, Delta, ld0 = build_delta_and_logdet(L, U_c)
    U_svd, s_svd, _ = np.linalg.svd(dU, full_matrices=True)
    rank = int(np.sum(s_svd > 1e-9))
    Q_H = U_svd[:, rank:]
    def0 = defect2(U_c)
    eps = 1e-4
    d2_Ws, d2_FPs, tots = [], [], []
    for _ in range(30):
        c = rng.normal(size=Q_H.shape[1]); c /= np.linalg.norm(c)
        X = (Q_H @ c).reshape(N, 4, 3)
        Up = qmul(su2_exp_unit(eps * X), U_c)
        Um = qmul(su2_exp_unit(-eps * X), U_c)
        d2W = beta * (defect2(Up) - 2*def0 + defect2(Um)) / (eps**2)
        _, _, ldp = build_delta_and_logdet(L, Up)
        _, _, ldm = build_delta_and_logdet(L, Um)
        d2FP = -(ldp - 2*ld0 + ldm) / (eps**2)
        d2_Ws.append(d2W); d2_FPs.append(d2FP); tots.append(2.0 + d2W + d2FP)
    print(f"{beta:5.1f} | [{min(d2_Ws):+7.3f}, {max(d2_Ws):+7.3f}] | "
          f"[{min(d2_FPs):+7.3f}, {max(d2_FPs):+7.3f}] | {min(tots):+20.4f}")
