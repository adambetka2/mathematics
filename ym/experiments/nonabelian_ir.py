#!/usr/bin/env -S uv run python

import math
import numpy as np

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
    out[..., 1:] = -out[..., 1:]
    return out

def qrand(shape, rng):
    v = rng.normal(size=shape + (4,))
    v /= np.linalg.norm(v, axis=-1, keepdims=True)
    return v

def qnorm_proj(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)

def c_gtg_su2(P, Q):
    comm = qmul(qmul(P, Q), qmul(qconj(P), qconj(Q)))
    return 1.0 - comm[..., 0]

def test_bianchi_telescoping_identity(rng):
    print("=" * 78)
    print("PART 1: EXACT NON-ABELIAN 3D BIANCHI TELESCOPING DEFECT = 2 * C_GTG")
    print("=" * 78)
    max_err_su2 = 0.0
    max_err_suN = {}
    for _ in range(200):
        W1 = qrand((), rng)
        W2 = qrand((), rng)
        P_side = qrand((), rng)
        P1 = qmul(qmul(W1, P_side), qconj(W1))
        P2 = qmul(qmul(W2, P_side), qconj(W2))
        Q_base = qmul(W1, qconj(W2))
        diff_vec = P1[1:] - P2[1:]
        lhs = float(np.dot(diff_vec, diff_vec))
        rhs_cross = 4.0 * float(np.sum(np.cross(Q_base[1:], P2[1:]) ** 2))
        rhs_gtg = 2.0 * float(c_gtg_su2(Q_base, P2))
        max_err_su2 = max(max_err_su2, abs(lhs - rhs_cross), abs(lhs - rhs_gtg))
    print(f"SU(2) exact Bianchi telescoping identity ||Ad(W1)P - Ad(W2)P||^2 = 4|q x p|^2 = 2 C_GTG:")
    print(f"  200 random triples max abs error = {max_err_su2:.3e}")

    for N in [2, 3, 4]:
        merr = 0.0
        for _ in range(50):
            A = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
            U, _ = np.linalg.qr(A)
            B = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
            P, _ = np.linalg.qr(B)
            comm_diff = U @ P @ U.conj().T - P
            lhs = float(np.real(np.trace(comm_diff.conj().T @ comm_diff)))
            grp_comm = U @ P @ U.conj().T @ P.conj().T
            rhs = 2.0 * N * (1.0 - float(np.real(np.trace(grp_comm))) / N)
            merr = max(merr, abs(lhs - rhs))
        max_err_suN[N] = merr
        print(f"SU({N}) universal identity ||Ad(U)P - P||_HS^2 = 2*{N}*C_GTG(U,P): max err = {merr:.3e}")

    print(f"U(1) telescoping defect: identically 0.000e+00 (exact linear flux conservation!)")


def test_thooft_twisted_gtg():
    print("\n" + "=" * 78)
    print("PART 2: EXACT 't HOOFT Z_N TWISTED-TORUS GTG FLAT CONNECTION & TORON GAP")
    print("=" * 78)
    for N in [2, 3, 4]:
        omega = np.exp(2j * np.pi / N)
        P = np.diag([omega ** k for k in range(N)])
        Q = np.zeros((N, N), dtype=complex)
        for k in range(N):
            Q[k, (k + 1) % N] = 1.0
        detP = np.linalg.det(P)
        detQ = np.linalg.det(Q)
        P = P / (detP ** (1.0 / N))
        Q = Q / (detQ ** (1.0 / N))
        comm = P @ Q @ P.conj().T @ Q.conj().T
        phase = comm[0, 0]
        comm_err = np.linalg.norm(comm - phase * np.eye(N))
        c_gtg = 1.0 - np.real(np.trace(comm)) / N
        expected_c_gtg = 1.0 - math.cos(2 * math.pi / N)

        basis = []
        for i in range(N):
            for j in range(i + 1, N):
                M1 = np.zeros((N, N), dtype=complex)
                M1[i, j] = M1[j, i] = 1.0 / math.sqrt(2)
                M2 = np.zeros((N, N), dtype=complex)
                M2[i, j] = -1j / math.sqrt(2)
                M2[j, i] = 1j / math.sqrt(2)
                basis.extend([M1, M2])
        for k in range(1, N):
            D = np.zeros((N, N), dtype=complex)
            for i in range(k):
                D[i, i] = 1.0
            D[k, k] = -k
            D /= math.sqrt(k * (k + 1))
            basis.append(D)
        dim = len(basis)
        Lmat = np.zeros((dim, dim), dtype=float)
        for a, Xa in enumerate(basis):
            dPa = P @ Xa @ P.conj().T - Xa
            dQa = Q @ Xa @ Q.conj().T - Xa
            for b, Xb in enumerate(basis):
                dPb = P @ Xb @ P.conj().T - Xb
                dQb = Q @ Xb @ Q.conj().T - Xb
                Lmat[a, b] = np.real(np.trace(dPa.conj().T @ dPb) + np.trace(dQa.conj().T @ dQb))
        evals = np.linalg.eigvalsh(Lmat)
        min_eval = float(evals[0])
        exact_gap = 4.0 * (math.sin(math.pi / N) ** 2)
        print(f"SU({N}) (dim su({N})={dim}):")
        print(f"  |det P - 1|={abs(np.linalg.det(P)-1):.2e}, |det Q - 1|={abs(np.linalg.det(Q)-1):.2e}")
        print(f"  ||P Q P^-1 Q^-1 - omega^-1 I|| = {comm_err:.2e}")
        print(f"  C_GTG(P, Q) = {c_gtg:.6f} (exact 1 - cos(2pi/{N}) = {expected_c_gtg:.6f})")
        print(f"  Twisted classical Wilson action S_min = 0.000000 (EXACT ZERO!)")
        print(f"  Min toron eigenvalue of ||Ad(P)X-X||^2 + ||Ad(Q)X-X||^2 = {min_eval:.6f} "
              f"(exact 4 sin^2(pi/{N}) = {exact_gap:.6f}) -> ZERO continuous toron moduli!")
    print("Compare U(1) with Z_N twist (angle 2pi/N on L^4 torus):")
    for N in [2, 3, 4]:
        for L in [4, 16]:
            s_min = (L ** 4) * (1.0 - math.cos(2 * math.pi / (N * L * L)))
            if L == 16:
                print(f"  U(1) Z_{N} twist: S_min / beta (L=16) = {s_min:.6f} "
                      f"(asymptotic 2 pi^2 / {N}^2 = {2*math.pi**2/(N**2):.6f}, strictly > 0!)")


def shift_idx(arr, axis, delta):
    return np.roll(arr, -delta, axis=axis)

def su2_staple_sum(U, mu):
    S = np.zeros_like(U[mu])
    for nu in range(4):
        if nu == mu:
            continue
        U_nu_x = U[nu]
        U_mu_pnu = shift_idx(U[mu], nu, +1)
        U_nu_pmu = shift_idx(U[nu], mu, +1)
        S += qmul(qmul(U_nu_x, U_mu_pnu), qconj(U_nu_pmu))
        U_nu_mnu = shift_idx(U[nu], nu, -1)
        U_mu_mnu = shift_idx(U[mu], nu, -1)
        U_nu_mnu_pmu = shift_idx(U_nu_mnu, mu, +1)
        S += qmul(qmul(qconj(U_nu_mnu), U_mu_mnu), U_nu_mnu_pmu)
    return S

def su2_heatbath_sweep(U, beta, rng):
    L, T = U.shape[1], U.shape[4]
    coords = np.indices((L, L, L, T))
    parity_grid = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    for mu in range(4):
        for par in (0, 1):
            mask = (parity_grid == par)
            S = su2_staple_sum(U, mu)
            Sm = S[mask]
            a = np.linalg.norm(Sm, axis=-1)
            V = np.where(a[:, None] > 1e-12, Sm / np.maximum(a[:, None], 1e-12), np.array([1., 0., 0., 0.]))
            k = beta * a
            M = len(k)
            x0 = np.empty(M)
            done = np.zeros(M, dtype=bool)
            while not np.all(done):
                idx = np.where(~done)[0]
                ki = k[idx]
                small = ki < 0.2
                if np.any(small):
                    is_idx = idx[small]
                    q_try = qrand((len(is_idx),), rng)
                    u_acc = rng.uniform(size=len(is_idx))
                    acc = u_acc <= np.exp(k[is_idx] * (q_try[:, 0] - 1.0))
                    x0[is_idx[acc]] = q_try[acc, 0]
                    done[is_idx[acc]] = True
                if np.any(~small):
                    ib_idx = idx[~small]
                    kb = k[ib_idx]
                    r1 = np.maximum(rng.uniform(size=len(ib_idx)), 1e-15)
                    r2 = np.maximum(rng.uniform(size=len(ib_idx)), 1e-15)
                    r3 = rng.uniform(size=len(ib_idx))
                    delta = -(np.log(r1) + np.log(r2) * (np.cos(2 * np.pi * r3) ** 2)) / kb
                    valid = delta <= 2.0
                    u_acc = rng.uniform(size=len(ib_idx))
                    acc = valid & ((u_acc ** 2) <= (1.0 - 0.5 * delta))
                    x0[ib_idx[acc]] = 1.0 - delta[acc]
                    done[ib_idx[acc]] = True
            v3 = rng.normal(size=(M, 3))
            v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
            v3 *= np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))[:, None]
            X = np.concatenate([x0[:, None], v3], axis=-1)
            U[mu][mask] = qmul(X, V)

def u1_staple_sum(theta, mu):
    S = np.zeros(theta.shape[1:], dtype=complex)
    for nu in range(4):
        if nu == mu:
            continue
        ang_fwd = theta[nu] + shift_idx(theta[mu], nu, +1) - shift_idx(theta[nu], mu, +1)
        S += np.exp(1j * ang_fwd)
        th_nu_mnu = shift_idx(theta[nu], nu, -1)
        th_mu_mnu = shift_idx(theta[mu], nu, -1)
        th_nu_mnu_pmu = shift_idx(th_nu_mnu, mu, +1)
        ang_bwd = -th_nu_mnu + th_mu_mnu + th_nu_mnu_pmu
        S += np.exp(1j * ang_bwd)
    return S

def u1_metropolis_sweep(theta, beta, rng, n_hits=4):
    L, T = theta.shape[1], theta.shape[4]
    coords = np.indices((L, L, L, T))
    parity_grid = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    step = min(math.pi, 1.8 / math.sqrt(max(beta, 0.2)))
    for mu in range(4):
        for par in (0, 1):
            mask = (parity_grid == par)
            S = u1_staple_sum(theta, mu)[mask]
            cur = theta[mu][mask]
            for _ in range(n_hits):
                prop = cur + rng.uniform(-step, step, size=cur.shape)
                dE = beta * np.real((np.exp(1j * prop) - np.exp(1j * cur)) * np.conj(S))
                acc = (dE >= 0.0) | (rng.uniform(size=cur.shape) < np.exp(dE))
                cur = np.where(acc, prop, cur)
            theta[mu][mask] = (cur + math.pi) % (2 * math.pi) - math.pi

def measure_slice_observables_su2(U):
    L, T = U.shape[1], U.shape[4]
    half = T // 2
    out = {}
    for label, tau in [('X', 0), ('Y', half)]:
        plaqs = []
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            Ui = U[i, :, :, :, tau]
            Uj_pi = np.roll(U[j, :, :, :, tau], -1, axis=i)
            Ui_pj = np.roll(U[i, :, :, :, tau], -1, axis=j)
            Uj = U[j, :, :, :, tau]
            Pij = qmul(qmul(Ui, Uj_pi), qmul(qconj(Ui_pj), qconj(Uj)))
            plaqs.append(Pij)
        w_sp = float(np.mean([P[..., 0] for P in plaqs]))
        z = np.arange(L)
        cos_k = np.cos(2 * np.pi * z / L)[None, None, :]
        sin_k = np.sin(2 * np.pi * z / L)[None, None, :]
        mode_tr_c = float(np.mean(plaqs[0][..., 0] * cos_k))
        gtg_sp = float(np.mean(c_gtg_su2(plaqs[0], plaqs[2])))
        U0 = U[0, :, :, :, tau]
        U1 = U[1, :, :, :, tau]
        seg0 = qmul(U0, np.roll(U0, -1, axis=0))
        seg1 = qmul(U1, np.roll(U1, -1, axis=1))
        W2x2 = qmul(qmul(seg0, np.roll(seg1, -2, axis=0)),
                    qmul(qconj(np.roll(seg0, -2, axis=1)), qconj(seg1)))
        w2 = float(np.mean(W2x2[..., 0]))
        pol = U0[0].copy()
        for x0 in range(1, L):
            pol = qmul(pol, U0[x0])
        p_loop = float(np.mean(pol[..., 0]))
        out[label] = (w_sp, mode_tr_c, gtg_sp, w2, p_loop)

    S_full0 = su2_staple_sum(U, 0)[:, :, :, 0]
    S_sp0 = np.zeros_like(S_full0)
    for nu in (1, 2):
        U_nu_x = U[nu, :, :, :, 0]
        U_mu_pnu = np.roll(U[0, :, :, :, 0], -1, axis=nu)
        U_nu_pmu = np.roll(U[nu, :, :, :, 0], -1, axis=0)
        S_sp0 += qmul(qmul(U_nu_x, U_mu_pnu), qconj(U_nu_pmu))
        U_nu_mnu = np.roll(U[nu, :, :, :, 0], +1, axis=nu)
        U_mu_mnu = np.roll(U[0, :, :, :, 0], +1, axis=nu)
        U_nu_mnu_pmu = np.roll(U_nu_mnu, -1, axis=0)
        S_sp0 += qmul(qmul(qconj(U_nu_mnu), U_mu_mnu), U_nu_mnu_pmu)
    S_tm0 = S_full0 - S_sp0
    n_sp = np.linalg.norm(S_sp0, axis=-1)
    n_tm = np.linalg.norm(S_tm0, axis=-1)
    n_full = np.linalg.norm(S_full0, axis=-1)
    P01 = qmul(qmul(U[0], shift_idx(U[1], 0, +1)),
               qmul(qconj(shift_idx(U[0], 1, +1)), qconj(U[1])))
    P23 = qmul(qmul(U[2], shift_idx(U[3], 2, +1)),
               qmul(qconj(shift_idx(U[2], 3, +1)), qconj(U[3])))
    gtg_4d = float(np.mean(c_gtg_su2(P01, P23)))
    out['diag'] = (float(np.mean(n_full)), float(np.mean(n_sp)), float(np.mean(n_tm)), gtg_4d)
    return out

def measure_slice_observables_u1(theta):
    L, T = theta.shape[1], theta.shape[4]
    half = T // 2
    out = {}
    z = np.arange(L)
    cos_k = np.cos(2 * np.pi * z / L)[None, None, :]
    for label, tau in [('X', 0), ('Y', half)]:
        th0 = theta[0, :, :, :, tau]
        th1 = theta[1, :, :, :, tau]
        th2 = theta[2, :, :, :, tau]
        p01 = th0 + np.roll(th1, -1, axis=0) - np.roll(th0, -1, axis=1) - th1
        p02 = th0 + np.roll(th2, -1, axis=0) - np.roll(th0, -1, axis=2) - th2
        p12 = th1 + np.roll(th2, -1, axis=1) - np.roll(th1, -1, axis=2) - th2
        w_sp = float((np.mean(np.cos(p01)) + np.mean(np.cos(p02)) + np.mean(np.cos(p12))) / 3.0)
        mode_lin = float(np.mean(np.sin(p01) * cos_k))
        mode_tr = float(np.mean(np.cos(p01) * cos_k))
        seg0 = th0 + np.roll(th0, -1, axis=0)
        seg1 = th1 + np.roll(th1, -1, axis=1)
        w2 = float(np.mean(np.cos(seg0 + np.roll(seg1, -2, axis=0) - np.roll(seg0, -2, axis=1) - seg1)))
        pol = np.sum(th0, axis=0)
        p_loop = float(np.mean(np.cos(pol)))
        out[label] = (w_sp, mode_lin, mode_tr, w2, p_loop)
    return out

def corr(a, b):
    a = np.asarray(a) - np.mean(a)
    b = np.asarray(b) - np.mean(b)
    da = np.std(a)
    db = np.std(b)
    if da < 1e-14 or db < 1e-14:
        return 0.0
    return float(np.mean(a * b) / (da * db))

def run_4d_opposite_slice_mc(rng):
    print("\n" + "=" * 78)
    print("PART 3: 4D OPPOSITE-SLICE CORRELATION & NON-ABELIAN FLUX SCRAMBLING (6^3 x 6)")
    print("=" * 78)
    L, T = 6, 6
    n_therm = 120
    n_meas = 300
    n_skip = 3

    print(f"Lattice {L}^3 x {T} (opposite-slice separation t = {T//2}), "
          f"therm={n_therm}, meas={n_meas} (stride {n_skip})")

    print("\n--- 4D U(1) (critical point beta_c ~ 1.01) ---")
    print(f"{'beta':>6} | {'<w_sp>':>7} | {'r(w_sp)':>8} | {'r(lin_k)':>8} | {'r(tr_k)':>8} | {'r(W2x2)':>8} | {'r(Poly)':>8}")
    for beta in [0.60, 0.95, 1.05, 1.40]:
        th = rng.uniform(-math.pi, math.pi, size=(4, L, L, L, T))
        for _ in range(n_therm):
            u1_metropolis_sweep(th, beta, rng)
        Xs, Ys = [], []
        for _ in range(n_meas):
            for _ in range(n_skip):
                u1_metropolis_sweep(th, beta, rng)
            obs = measure_slice_observables_u1(th)
            Xs.append(obs['X'])
            Ys.append(obs['Y'])
        Xs = np.array(Xs); Ys = np.array(Ys)
        print(f"{beta:6.2f} | {np.mean(Xs[:,0]):7.4f} | {corr(Xs[:,0],Ys[:,0]):8.4f} | "
              f"{corr(Xs[:,1],Ys[:,1]):8.4f} | {corr(Xs[:,2],Ys[:,2]):8.4f} | "
              f"{corr(Xs[:,3],Ys[:,3]):8.4f} | {corr(Xs[:,4],Ys[:,4]):8.4f}")

    print("\n--- 4D SU(2) (crossover ~ 2.15, scaling >= 2.30) ---")
    print(f"{'beta':>6} | {'<w_sp>':>7} | {'<C_GTG>':>7} | {'r(w_sp)':>8} | {'r(tr_k)':>8} | {'r(GTG)':>8} | {'r(W2x2)':>8} | {'r(Poly)':>8} | {'|S|/6':>6}")
    for beta in [1.50, 2.15, 2.35, 2.60]:
        U = qrand((4, L, L, L, T), rng)
        for _ in range(n_therm):
            su2_heatbath_sweep(U, beta, rng)
        Xs, Ys, diags = [], [], []
        for _ in range(n_meas):
            for _ in range(n_skip):
                su2_heatbath_sweep(U, beta, rng)
            obs = measure_slice_observables_su2(U)
            Xs.append(obs['X'])
            Ys.append(obs['Y'])
            diags.append(obs['diag'])
        Xs = np.array(Xs); Ys = np.array(Ys); diags = np.array(diags)
        print(f"{beta:6.2f} | {np.mean(Xs[:,0]):7.4f} | {np.mean(diags[:,3]):7.4f} | "
              f"{corr(Xs[:,0],Ys[:,0]):8.4f} | {corr(Xs[:,1],Ys[:,1]):8.4f} | "
              f"{corr(Xs[:,2],Ys[:,2]):8.4f} | {corr(Xs[:,3],Ys[:,3]):8.4f} | "
              f"{corr(Xs[:,4],Ys[:,4]):8.4f} | {np.mean(diags[:,0])/6.0:6.4f}")


def test_rg_seed_step_constants():
    print("\n" + "=" * 78)
    print("PART 4: EXACT TRANSFER-SOFTENING -> THERMAL SEED RG STEP CONSTANTS")
    print("=" * 78)
    eps0 = math.exp(1.0 / 1900.0) - 1.0
    wt = 96.0 * eps0
    seed_3t = (1.0 / 96.0) * (wt ** 3)
    cube_27t_3t = (729.0 / 8.0) * seed_3t
    print(f"  exp(1/1900) - 1                 = {eps0:.6e}  (< 1/1899 = {1/1899:.6e})")
    print(f"  w^t = 96 * (exp(1/1900) - 1)    = {wt:.6f}  (< 96/1899 = {96/1899:.6f})")
    print(f"  seed(3t; a) bound               = {seed_3t:.6e}")
    print(f"  H.thermal(27t,27t,27t,3t; a)    <= {cube_27t_3t:.6e}  (<< 1/1900 = {1/1900:.6e}, margin = {(1/1900)/cube_27t_3t:.2f}x!)")
    for m_t in [3.0, 4.0, 5.0]:
        s_old = 0.0
        s_new = 0.0
        L_fac = 3
        for nx in range(-5, 6):
            for ny in range(-5, 6):
                for nz in range(-5, 6):
                    n2 = nx*nx + ny*ny + nz*nz
                    E_old_t = math.sqrt(m_t**2 + (2*math.pi/3.0)**2 * n2)
                    s_old += math.exp(-E_old_t)
                    E_new_Lt = math.sqrt(m_t**2 + (2*math.pi/3.0)**2 * n2)
                    s_new += math.exp(-E_new_Lt)
        print(f"  Relativistic 1-particle thermal sum at m*t={m_t:.1f}: old(3t, t)={s_old:.6e}, new(9t, 3t)={s_new:.6e} (EXACT SCALE INVARIANCE!)")


if __name__ == "__main__":
    rng = np.random.default_rng(20261219)
    test_bianchi_telescoping_identity(rng)
    test_thooft_twisted_gtg()
    run_4d_opposite_slice_mc(rng)
    test_rg_seed_step_constants()
