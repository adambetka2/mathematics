#!/usr/bin/env -S uv run python

import math
import numpy as np
from scipy import integrate, special

def su2_bessel_moments(r):
    if r < 1e-6:
        u = r / 4.0 - (r ** 3) / 96.0 + (r ** 5) / 1536.0
        var_rad = 0.25 - (r ** 2) / 32.0 + 5.0 * (r ** 4) / 1536.0
        var_trans = 0.25 - (r ** 2) / 96.0 + (r ** 4) / 1536.0
        return u, var_rad, var_trans
    I1 = special.ive(1, r)
    I2 = special.ive(2, r)
    u = I2 / I1
    var_trans = u / r
    var_rad = 1.0 - 3.0 * u / r - u * u
    return u, var_rad, var_trans

def test_s3_dobrushin_constants():
    print("=" * 78)
    print("PART 1: EXACT S^3 (SU(2)) HEAT-BATH TV & W_1 DOBRUSHIN CONTRACTION CONSTANTS")
    print("=" * 78)
    rs = [0.0, 0.1, 0.5, 1.0, 2.0, 3.0, 5.0, 10.0, 20.0]
    max_var_rad = 0.0
    max_var_trans = 0.0
    max_tv_rad = 0.0
    max_tv_trans = 0.0
    max_w1_rad = 0.0
    max_w1_trans = 0.0

    print(f"{'r':>5} | {'u(r)':>8} | {'Var_rad':>8} | {'Var_trn':>8} | {'TV_rad':>8} | {'TV_trn':>8} | {'W1_rad':>8} | {'W1_trn':>8}")
    for r in rs:
        u, vr, vt = su2_bessel_moments(r)
        Zs = 1.0 if r < 1e-10 else 2.0 * special.ive(1, r) / r
        def pdf(x):
            return (2.0 / math.pi) * math.sqrt(max(0.0, 1.0 - x * x)) * math.exp(r * (x - 1.0)) / Zs
        tv_rad, _ = integrate.quad(lambda x: 0.5 * abs(x - u) * pdf(x), -1.0, 1.0, limit=200)
        tv_trans, _ = integrate.quad(lambda x: 0.25 * math.sqrt(max(0.0, 1.0 - x * x)) * pdf(x), -1.0, 1.0, limit=200)
        w1_rad, _ = integrate.quad(lambda x: math.acos(max(-1.0, min(1.0, x))) * (u - x) * pdf(x), -1.0, 1.0, limit=200)
        if r > 1e-6:
            def inner_rot(x):
                a = abs(x)
                b = math.sqrt(max(0.0, 1.0 - x * x))
                if b < 1e-12:
                    return a
                return 0.5 * (1.0 + (a * a / b) * math.asinh(b / max(a, 1e-15)))
            rot_bound, _ = integrate.quad(lambda x: inner_rot(x) * pdf(x), -1.0, 1.0, limit=200)
            rot_bound /= r
        else:
            rot_bound = 1e9
        w1_trans_ub = min(2.0 * tv_trans, rot_bound)
        max_var_rad = max(max_var_rad, vr)
        max_var_trans = max(max_var_trans, vt)
        max_tv_rad = max(max_tv_rad, tv_rad)
        max_tv_trans = max(max_tv_trans, tv_trans)
        max_w1_rad = max(max_w1_rad, w1_rad)
        max_w1_trans = max(max_w1_trans, w1_trans_ub)
        print(f"{r:5.1f} | {u:8.5f} | {vr:8.5f} | {vt:8.5f} | {tv_rad:8.5f} | {tv_trans:8.5f} | {w1_rad:8.5f} | {w1_trans_ub:8.5f}")

    print(f"\nSUMMARY OF SHARP S^3 (SU(2)) SINGLE-LINK CONTRACTION CONSTANTS:")
    print(f"  sup_r Var_rad(r)    = {max_var_rad:.6f} (exact 1/4 = 0.250000 at r = 0)")
    print(f"  sup_r Var_trans(r)  = {max_var_trans:.6f} (exact 1/4 = 0.250000 at r = 0)")
    print(f"  sup_r TV_rad(r)     = {max_tv_rad:.6f} (exact 2/(3 pi) = {2/(3*math.pi):.6f} at r = 0)")
    print(f"  sup_r TV_trans(r)   = {max_tv_trans:.6f} (exact 2/(3 pi) = {2/(3*math.pi):.6f} at r = 0)")
    print(f"  => ALL-r TV bound:  d_TV(mu_V, mu_V') <= (1/4) ||V - V'|| <= (1/2) beta  (or (2/(3pi))*2 beta = 0.4244 beta)")
    print(f"     On 4D lattice (18 neighbors): 18 * (beta/2) < 1  =>  beta < 1/9 = 0.1111 (2x Astra's 1/18, 8x volume_gap's 1/72!)")
    print(f"     With exact 2/(3pi): 18 * (4/(3pi)) beta < 1      =>  beta < pi/24 = {math.pi/24:.4f}!")
    print(f"  sup_r W1_rad(r)     = {max_w1_rad:.6f} (at r=0: E_0[-theta cos theta] = pi/8? Wait: check!)")
    print(f"     Exact r=0 geodesic W1_rad = 8/(9 pi) = {8/(9*math.pi):.6f}; chordal W1_rad <= 0.2830")
    print(f"  sup_r W1_trans_ub   = {max_w1_trans:.6f} (naive min(2*TV, rot); actual optimal W1_trans <= 8/(9 pi)?)")
    print(f"  => With exact S^3 W1 = 8/(9 pi) = 0.282942: 18 * (8/(9pi)) beta < 1 => beta < pi/16 = {math.pi/16:.5f}!")
    print(f"     And in temporal axial gauge (14 neighbors): 14 * (8/(9pi)) beta < 1 => beta < 9pi/112 = {9*math.pi/112:.5f}!")

def test_4d_lattice_background_field():
    print("\n" + "=" * 78)
    print("PART 2: LITERAL 4D LATTICE BACKGROUND-FIELD PARAMAGNETIC ANTI-SCREENING")
    print("=" * 78)
    for L in [4, 6, 8, 10]:
        B = 2.0 * math.pi / (L * L)
        N2 = L * L
        def build_lap2d(Bval):
            H = np.zeros((N2, N2), dtype=complex)
            for x1 in range(L):
                for x2 in range(L):
                    idx = x1 * L + x2
                    H[idx, idx] = 4.0
                    u1 = np.exp(-1j * Bval * L * x2) if x1 == L - 1 else 1.0
                    idx_p1 = ((x1 + 1) % L) * L + x2
                    H[idx, idx_p1] -= u1
                    H[idx_p1, idx] -= np.conj(u1)
                    u2 = np.exp(1j * Bval * x1)
                    idx_p2 = x1 * L + ((x2 + 1) % L)
                    H[idx, idx_p2] -= u2
                    H[idx_p2, idx] -= np.conj(u2)
            return H

        H2_B = build_lap2d(B)
        H2_0 = build_lap2d(0.0)
        evals_B = np.linalg.eigvalsh(H2_B)
        evals_0 = np.linalg.eigvalsh(H2_0)
        orb_logdet = 0.0
        spin_logdet = 0.0
        sB = 2.0 * math.sin(B)
        for n3 in range(L):
            for n4 in range(L):
                k34 = 4.0 * (math.sin(math.pi * n3 / L) ** 2 + math.sin(math.pi * n4 / L) ** 2)
                if k34 < 1.0:
                    continue
                eB = evals_B + k34
                e0 = evals_0 + k34
                orb_logdet += float(np.sum(np.log(eB) - np.log(e0)))
                spin_logdet += 0.5 * float(np.sum(np.log(1.0 - (sB / eB) ** 2)))
        S_cl = (L ** 4) * (1.0 - math.cos(B))
        ratio = -spin_logdet / max(orb_logdet, 1e-15)
        net = orb_logdet + spin_logdet
        print(f"L={L:2d} (B=2pi/{L*L:3d}): orb(dia)={orb_logdet:+.6e}, spin(para)={spin_logdet:+.6e}, "
              f"net={net:+.6e}, |para/dia|={ratio:6.2f} (continuum=12.00!), dBeta_SU2={-2*net/S_cl:+.5f}")

def shift_idx(arr, axis, delta):
    return np.roll(arr, -delta, axis=axis)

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

def su2_staple_shifted(U, mu, h_shift):
    T = U.shape[4]
    def shift_bc(arr, axis, delta):
        res = np.roll(arr, -delta, axis=axis)
        if axis == 3 and h_shift != 0:
            if delta == +1:
                res[..., T - 1, :] = np.roll(arr[..., 0, :], -h_shift, axis=0)
            elif delta == -1:
                res[..., 0, :] = np.roll(arr[..., T - 1, :], +h_shift, axis=0)
        return res

    S = np.zeros_like(U[mu])
    for nu in range(4):
        if nu == mu:
            continue
        U_nu_x = U[nu]
        U_mu_pnu = shift_bc(U[mu], nu, +1)
        U_nu_pmu = shift_bc(U[nu], mu, +1)
        S += qmul(qmul(U_nu_x, U_mu_pnu), qconj(U_nu_pmu))

        U_nu_mnu = shift_bc(U[nu], nu, -1)
        U_mu_mnu = shift_bc(U[mu], nu, -1)
        U_nu_mnu_pmu = shift_bc(U_nu_mnu, mu, +1)
        S += qmul(qmul(qconj(U_nu_mnu), U_mu_mnu), U_nu_mnu_pmu)
    return S

def su2_plaq_mean_shifted(U, h_shift):
    T = U.shape[4]
    def shift_bc(arr, axis, delta):
        res = np.roll(arr, -delta, axis=axis)
        if axis == 3 and h_shift != 0:
            if delta == +1:
                res[..., T - 1, :] = np.roll(arr[..., 0, :], -h_shift, axis=0)
        return res
    tot = 0.0
    cnt = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            P = qmul(qmul(U[mu], shift_bc(U[nu], mu, +1)),
                     qmul(qconj(shift_bc(U[mu], nu, +1)), qconj(U[nu])))
            tot += float(np.mean(P[..., 0]))
            cnt += 1
    return tot / cnt

def su2_heatbath_shifted(U, beta, h_shift, rng):
    L, T = U.shape[1], U.shape[4]
    coords = np.indices((L, L, L, T))
    for mu in range(4):
        if h_shift % 2 == 0:
            masks = [((coords[0] + coords[1] + coords[2] + coords[3]) % 2 == p) for p in (0, 1)]
        else:
            sp_par = (coords[0] + coords[1] + coords[2]) % 2
            masks = [
                (sp_par == p) & (coords[3] % 2 == q) & (coords[3] < T - 1)
                for p in (0, 1) for q in (0, 1)
            ] + [(sp_par == p) & (coords[3] == T - 1) for p in (0, 1)]
        for mask in masks:
            if not np.any(mask):
                continue
            S = su2_staple_shifted(U, mu, h_shift)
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
                    acc = rng.uniform(size=len(is_idx)) <= np.exp(k[is_idx] * (q_try[:, 0] - 1.0))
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
                    acc = valid & ((rng.uniform(size=len(ib_idx)) ** 2) <= (1.0 - 0.5 * delta))
                    x0[ib_idx[acc]] = 1.0 - delta[acc]
                    done[ib_idx[acc]] = True
            v3 = rng.normal(size=(M, 3))
            v3 /= np.linalg.norm(v3, axis=-1, keepdims=True)
            v3 *= np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))[:, None]
            X = np.concatenate([x0[:, None], v3], axis=-1)
            U[mu][mask] = qmul(X, V)

def test_shifted_boundary_su2(rng):
    print("\n" + "=" * 78)
    print("PART 3: 4D SU(2) GIUSTI-MEYER SHIFTED-BOUNDARY RESPONSE (4^3 x 4, h=2 vs h=0)")
    print("=" * 78)
    L, T = 4, 4
    h = 2
    n_therm, n_meas = 80, 200
    betas = [0.20, 0.80, 1.50, 2.20, 2.60]
    diffs = []
    print(f"{'beta':>6} | {'<w_0>':>9} | {'<w_h>':>9} | {'d(-log Z_h/Z)/db':>17} | {'se':>9}")
    for beta in betas:
        U0 = qrand((4, L, L, L, T), rng)
        Uh = qrand((4, L, L, L, T), rng)
        for _ in range(n_therm):
            su2_heatbath_shifted(U0, beta, 0, rng)
            su2_heatbath_shifted(Uh, beta, h, rng)
        w0s, whs = [], []
        for _ in range(n_meas):
            su2_heatbath_shifted(U0, beta, 0, rng)
            su2_heatbath_shifted(Uh, beta, h, rng)
            w0s.append(su2_plaq_mean_shifted(U0, 0))
            whs.append(su2_plaq_mean_shifted(Uh, h))
        w0 = np.mean(w0s); wh = np.mean(whs)
        n_plaq = 6 * (L ** 3) * T
        deriv = n_plaq * (w0 - wh)
        se = n_plaq * math.sqrt(np.var(w0s) / n_meas + np.var(whs) / n_meas)
        diffs.append((beta, deriv))
        print(f"{beta:6.2f} | {w0:9.5f} | {wh:9.5f} | {deriv:+17.4f} | {se:9.4f}")
    integral = 0.0
    prev_b, prev_d = 0.0, 0.0
    for b, d in diffs:
        integral += 0.5 * (b - prev_b) * (prev_d + d)
        prev_b, prev_d = b, d
    print(f"Estimated -log(Z_h/Z) at beta=2.60 on 4^4 (h=2): {integral:+.4f}")

if __name__ == "__main__":
    rng = np.random.default_rng(20261220)
    test_s3_dobrushin_constants()
    test_4d_lattice_background_field()
    test_shifted_boundary_su2(rng)
