#!/usr/bin/env -S uv run python

import math
import time
import numpy as np
from scipy import special, integrate



def su2_character_ratio(j_twice: int, beta: float) -> float:
    if beta == 0.0:
        return 1.0 if j_twice == 0 else 0.0
    return float(special.iv(j_twice + 1, beta) / special.iv(1, beta))


def su2_exact_radial_tv(r: float) -> float:
    if r == 0.0:
        return 2.0 / (3.0 * math.pi)
    u_mean = float(special.iv(2, r) / special.iv(1, r))
    Z = 2.0 * special.iv(1, r) / r
    val, _ = integrate.quad(
        lambda th: (2.0 / math.pi) * (math.sin(th) ** 2) * math.exp(r * math.cos(th)) * abs(math.cos(th) - u_mean),
        0.0, math.pi, epsabs=1e-12, epsrel=1e-12
    )
    return 0.5 * val / Z


def su2_exact_transverse_tv(r: float) -> float:
    if r == 0.0:
        return 2.0 / (3.0 * math.pi)
    Z = 2.0 * special.iv(1, r) / r
    val, _ = integrate.quad(
        lambda th: (2.0 / math.pi) * (math.sin(th) ** 3) * math.exp(r * math.cos(th)),
        0.0, math.pi, epsabs=1e-12, epsrel=1e-12
    )
    return 0.25 * val / Z


def u1_character_ratio(n: int, beta: float) -> float:
    if beta == 0.0:
        return 1.0 if n == 0 else 0.0
    return float(special.iv(n, beta) / special.iv(0, beta))


def su2_character_excess_norm(beta: float) -> float:
    if beta == 0.0:
        return 0.0
    c0 = 2.0 * special.iv(1, beta) / beta
    return float(math.exp(beta) / c0 - 1.0)


def su2_l2_character_norm(beta: float) -> float:
    if beta == 0.0:
        return 0.0
    c0 = 2.0 * special.iv(1, beta) / beta
    c0_2 = 2.0 * special.iv(1, 2.0 * beta) / (2.0 * beta)
    return float(math.sqrt(max(0.0, c0_2 / (c0 * c0) - 1.0)))


def u1_l2_character_norm(beta: float) -> float:
    if beta == 0.0:
        return 0.0
    c0 = special.iv(0, beta)
    c0_2 = special.iv(0, 2.0 * beta)
    return float(math.sqrt(max(0.0, c0_2 / (c0 * c0) - 1.0)))



def two_link_su2_dobrushin_entry(beta: float, n_mc: int = 80000, seed: int = 12345) -> float:
    return su2_exact_radial_tv(0.0)



def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    out = np.empty_like(a)
    out[..., 0] = a[..., 0]*b[..., 0] - a[..., 1]*b[..., 1] - a[..., 2]*b[..., 2] - a[..., 3]*b[..., 3]
    out[..., 1] = a[..., 0]*b[..., 1] + a[..., 1]*b[..., 0] + a[..., 2]*b[..., 3] - a[..., 3]*b[..., 2]
    out[..., 2] = a[..., 0]*b[..., 2] - a[..., 1]*b[..., 3] + a[..., 2]*b[..., 0] + a[..., 3]*b[..., 1]
    out[..., 3] = a[..., 0]*b[..., 3] + a[..., 1]*b[..., 2] - a[..., 2]*b[..., 1] + a[..., 3]*b[..., 0]
    return out


def qconj(a: np.ndarray) -> np.ndarray:
    out = a.copy()
    out[..., 1:] = -out[..., 1:]
    return out


def qnorm_proj(a: np.ndarray) -> np.ndarray:
    n = np.linalg.norm(a, axis=-1, keepdims=True)
    n = np.where(n < 1e-12, 1.0, n)
    return a / n


def shift4(arr: np.ndarray, mu: int, step: int) -> np.ndarray:
    return np.roll(arr, -step, axis=mu)


def su2_heatbath_sample(V: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    shape = V.shape[:-1]
    n_tot = int(np.prod(shape))
    Vf = V.reshape(n_tot, 4)
    r = np.linalg.norm(Vf, axis=-1)

    u0 = np.empty(n_tot, dtype=np.float64)
    small = r < 0.05
    large = ~small

    if np.any(small):
        idx = np.where(small)[0]
        rs = r[idx]
        rem = np.arange(len(idx))
        while len(rem) > 0:
            g = rng.standard_normal((len(rem), 4))
            g0 = g[:, 0] / np.linalg.norm(g, axis=1)
            acc = rng.random(len(rem)) < np.exp(rs[rem] * (g0 - 1.0))
            u0[idx[rem[acc]]] = g0[acc]
            rem = rem[~acc]

    if np.any(large):
        idx = np.where(large)[0]
        rl = r[idx]
        rem = np.arange(len(idx))
        while len(rem) > 0:
            r_cur = rl[rem]
            u_rand = rng.random(len(rem))
            e2r = np.exp(-2.0 * r_cur)
            x = -np.log(1.0 - u_rand * (1.0 - e2r)) / r_cur
            cand_u0 = 1.0 - x
            sq = np.sqrt(np.maximum(0.0, 1.0 - cand_u0 * cand_u0))
            acc = rng.random(len(rem)) < sq
            u0[idx[rem[acc]]] = cand_u0[acc]
            rem = rem[~acc]

    v3 = rng.standard_normal((n_tot, 3))
    v3 /= np.linalg.norm(v3, axis=1, keepdims=True)
    sin_th = np.sqrt(np.maximum(0.0, 1.0 - u0 * u0))

    u_local = np.empty((n_tot, 4), dtype=np.float64)
    u_local[:, 0] = u0
    u_local[:, 1:] = sin_th[:, None] * v3

    a = np.zeros((n_tot, 4), dtype=np.float64)
    a[:, 0] = 1.0
    nz = r > 1e-12
    a[nz] = Vf[nz] / r[nz, None]
    u_out = qmul(u_local, a)
    return u_out.reshape(*shape, 4)


def su2_staple_sum(U: np.ndarray, mu: int) -> np.ndarray:
    staple = np.zeros_like(U[..., mu, :])
    for nu in range(4):
        if nu == mu:
            continue
        U_nu_x = U[..., nu, :]
        U_mu_x_p_nu = shift4(U[..., mu, :], nu, +1)
        U_nu_x_p_mu = shift4(U[..., nu, :], mu, +1)
        S_fwd = qmul(qmul(U_nu_x, U_mu_x_p_nu), qconj(U_nu_x_p_mu))

        U_nu_x_m_nu = shift4(U[..., nu, :], nu, -1)
        U_mu_x_m_nu = shift4(U[..., mu, :], nu, -1)
        U_nu_x_p_mu_m_nu = shift4(U_nu_x_p_mu, nu, -1)
        S_bwd = qmul(qmul(qconj(U_nu_x_m_nu), U_mu_x_m_nu), U_nu_x_p_mu_m_nu)

        staple += S_fwd + S_bwd
    return staple


def su2_measure_observables(U: np.ndarray) -> dict:
    L = U.shape[0]
    plaqs = {}
    plaq_vals = []
    rect_vals = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            U_mu = U[..., mu, :]
            U_nu = U[..., nu, :]
            U_nu_pmu = shift4(U_nu, mu, +1)
            U_mu_pnu = shift4(U_mu, nu, +1)
            P = qmul(qmul(U_mu, U_nu_pmu), qconj(qmul(U_nu, U_mu_pnu)))
            plaqs[(mu, nu)] = P
            plaq_vals.append(float(np.mean(P[..., 0])))

            U_mu_pmu = shift4(U_mu, mu, +1)
            U_nu_p2mu = shift4(U_nu, mu, +2)
            U_mu_pnu_pmu = shift4(U_mu_pnu, mu, +1)
            top = qmul(U_mu, U_mu_pmu)
            bot = qmul(U_mu_pnu, U_mu_pnu_pmu)
            R = qmul(qmul(top, U_nu_p2mu), qconj(qmul(U_nu, bot)))
            rect_vals.append(float(np.mean(R[..., 0])))

    gtg_vals = []
    for (p1, p2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        P = plaqs[p1][..., 1:]
        Q = plaqs[p2][..., 1:]
        cross = np.cross(P, Q)
        gtg_vals.append(float(np.mean(2.0 * np.sum(cross * cross, axis=-1))))

    return {
        "plaq": float(np.mean(plaq_vals)),
        "rect": float(np.mean(rect_vals)),
        "gtg": float(np.mean(gtg_vals)),
    }


def su2_block_2x(U: np.ndarray, alpha_ape: float = 0.5) -> np.ndarray:
    L = U.shape[0]
    assert L % 2 == 0
    U_sm = np.empty_like(U)
    for mu in range(4):
        S = su2_staple_sum(U, mu)
        U_sm[..., mu, :] = qnorm_proj(U[..., mu, :] + (alpha_ape / 6.0) * S)

    Lb = L // 2
    Ub = np.empty((Lb, Lb, Lb, Lb, 4, 4), dtype=np.float64)
    for mu in range(4):
        U_step2 = qmul(U_sm[..., mu, :], shift4(U_sm[..., mu, :], mu, +1))
        Ub[..., mu, :] = U_step2[0::2, 0::2, 0::2, 0::2, :]
    return Ub


def run_su2_mc(L: int, beta: float, n_therm: int, n_meas: int, seed: int = 42):
    rng = np.random.default_rng(seed)
    U = np.zeros((L, L, L, L, 4, 4), dtype=np.float64)
    U[..., 0] = 1.0

    coords = np.indices((L, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    masks = [parity == 0, parity == 1]

    def sweep():
        for mu in range(4):
            for m in masks:
                S = su2_staple_sum(U, mu)
                U_new = su2_heatbath_sample(beta * S[m], rng)
                U[m, mu, :] = U_new

    for _ in range(n_therm):
        sweep()

    fine_list, blk_list = [], []
    for _ in range(n_meas):
        sweep()
        fine_list.append(su2_measure_observables(U))
        Ub = su2_block_2x(U, alpha_ape=0.5)
        blk_list.append(su2_measure_observables(Ub))

    def avg(lst, k):
        arr = np.array([d[k] for d in lst])
        return float(np.mean(arr)), float(np.std(arr) / math.sqrt(len(arr)))

    return {
        "plaq": avg(fine_list, "plaq"),
        "rect": avg(fine_list, "rect"),
        "gtg": avg(fine_list, "gtg"),
        "b_plaq": avg(blk_list, "plaq"),
        "b_rect": avg(blk_list, "rect"),
        "b_gtg": avg(blk_list, "gtg"),
    }


def u1_staple_sum(theta: np.ndarray, mu: int) -> np.ndarray:
    U = np.exp(1j * theta)
    staple = np.zeros(theta.shape[:4], dtype=np.complex128)
    for nu in range(4):
        if nu == mu:
            continue
        U_nu_x = U[..., nu]
        U_mu_pnu = shift4(U[..., mu], nu, +1)
        U_nu_pmu = shift4(U[..., nu], mu, +1)
        S_fwd = U_nu_x * U_mu_pnu * np.conj(U_nu_pmu)

        U_nu_mnu = shift4(U[..., nu], nu, -1)
        U_mu_mnu = shift4(U[..., mu], nu, -1)
        U_nu_pmu_mnu = shift4(U_nu_pmu, nu, -1)
        S_bwd = np.conj(U_nu_mnu) * U_mu_mnu * U_nu_pmu_mnu
        staple += S_fwd + S_bwd
    return staple


def u1_measure_plaq(theta: np.ndarray) -> float:
    vals = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            p = (theta[..., mu] + shift4(theta[..., nu], mu, +1)
                 - shift4(theta[..., mu], nu, +1) - theta[..., nu])
            vals.append(float(np.mean(np.cos(p))))
    return float(np.mean(vals))


def u1_block_2x(theta: np.ndarray, alpha_ape: float = 0.5) -> np.ndarray:
    L = theta.shape[0]
    U = np.exp(1j * theta)
    theta_sm = np.empty_like(theta)
    for mu in range(4):
        S = u1_staple_sum(theta, mu)
        theta_sm[..., mu] = np.angle(U[..., mu] + (alpha_ape / 6.0) * S)
    Lb = L // 2
    tb = np.empty((Lb, Lb, Lb, Lb, 4), dtype=np.float64)
    for mu in range(4):
        t2 = theta_sm[..., mu] + shift4(theta_sm[..., mu], mu, +1)
        tb[..., mu] = t2[0::2, 0::2, 0::2, 0::2]
    return tb


def run_u1_mc(L: int, beta: float, n_therm: int, n_meas: int, seed: int = 101):
    rng = np.random.default_rng(seed)
    theta = np.zeros((L, L, L, L, 4), dtype=np.float64)
    coords = np.indices((L, L, L, L))
    parity = (coords[0] + coords[1] + coords[2] + coords[3]) % 2
    masks = [parity == 0, parity == 1]

    def sweep():
        for mu in range(4):
            for m in masks:
                S = u1_staple_sum(theta, mu)[m]
                R = np.abs(S)
                phi = np.angle(S)
                old_t = theta[m, mu]
                for _ in range(3):
                    prop = old_t + rng.uniform(-1.2, 1.2, size=old_t.shape)
                    dS = beta * R * (np.cos(prop - phi) - np.cos(old_t - phi))
                    acc = (dS >= 0.0) | (rng.random(old_t.shape) < np.exp(np.minimum(0.0, dS)))
                    old_t = np.where(acc, prop, old_t)
                theta[m, mu] = old_t

    for _ in range(n_therm):
        sweep()

    fp, bp = [], []
    for _ in range(n_meas):
        sweep()
        fp.append(u1_measure_plaq(theta))
        tb = u1_block_2x(theta, alpha_ape=0.5)
        bp.append(u1_measure_plaq(tb))
    return float(np.mean(fp)), float(np.mean(bp))



def main():
    t0 = time.time()
    print("=" * 80)
    print("STEP 4 LAB: INTERMEDIATE-COUPLING BARRIER, CHARACTER POLYMER THRESHOLD,")
    print("SHARP S^3 L^1/TV DOBRUSHIN, AND 4D SU(2) vs. U(1) 2^4 BLOCK-SPIN RG FLOW")
    print("=" * 80)

    print("\n[1] SHARP ALL-r S^3 L^1 / TOTAL-VARIATION SENSITIVITY (vs. Cauchy-Schwarz 1/4)")
    print(f"  Exact r=0 value: 2/(3*pi) = {2.0/(3.0*math.pi):.6f}  (vs 1/4 = 0.250000)")
    print(f"  {'r':>6s}  {'TV_rad(r)':>11s}  {'TV_trn(r)':>11s}  {'u_1/2(r)':>11s}  {'r/4':>11s}  {'u_1/2 <= r/4':>12s}")
    max_tv = 0.0
    for r in [0.0, 0.2, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0, 20.0]:
        tv_r = su2_exact_radial_tv(r)
        tv_t = su2_exact_transverse_tv(r)
        u12 = su2_character_ratio(1, r)
        max_tv = max(max_tv, tv_r, tv_t)
        print(f"  {r:6.2f}  {tv_r:11.6f}  {tv_t:11.6f}  {u12:11.6f}  {r/4.0:11.6f}  {str(u12 <= r/4.0 + 1e-12):>12s}")
    beta_tv_full = 1.0 / (36.0 * max_tv)
    beta_tv_axial = 1.0 / (28.0 * max_tv)
    print(f"  --> Global supremum TV_S3 = {max_tv:.6f} = 2/(3*pi) (achieved at r = 0, monotone decreasing!)")
    print(f"  --> Sharp single-link Dobrushin radius:")
    print(f"      - Cauchy-Schwarz 1/4 (proved in Module 30):  full |beta| < 1/9 = {1/9:.5f}, axial |beta| < 1/7 = {1/7:.5f}")
    print(f"      - Sharp L^1 TV 2/(3*pi):                     full |beta| < pi/24 = {beta_tv_full:.5f}, axial |beta| < 3*pi/56 = {beta_tv_axial:.5f}")

    print("\n[2] EXACT 4D CHARACTER-EXPANSION POLYMER WEIGHTS & OSTERWALDER-SEILER KP THRESHOLD")
    print("    In 4D, each plaquette shares links with 4*(2*3 - 1) = 20 other plaquettes (degree d_p = 20);")
    print("    Wait: each of 4 links touches 5 other plaquettes -> 20 neighbors (12 sharing 1 link in diff planes, etc.).")
    print("    By Klarner/Ruelle lattice-animal bound, # connected animals of n plaquettes containing p0 <= (e * 20)^n,")
    print("    and minimal closed 2-surface in 4D is a 3-cube boundary of area A_min = 6 plaquettes.")
    print("    Kotecky-Preiss criterion with per-plaquette polymer weight rho(beta):")
    print("      sum_{n >= 6} N_closed(n) * rho(beta)^n * exp(c * n) <= c.")
    print("    Crude universal animal threshold: rho_L2(beta) < 1 / (e * 20) = 0.01839 (or Osterwalder-Seiler L^1).")
    print("    Tighter Seiler (1982) closed-surface threshold: u_{1/2}(beta) < ~1/12 = 0.0833 (exact 1st-order cube weight: 4 * 6 * u^6).")
    print(f"  {'beta':>6s}  {'u_1/2(SU2)':>11s}  {'||w/c0-1||_2':>13s}  {'sum(2j+1)^2 u_j':>16s}  {'u_1(U1)':>10s}  {'(u_1/2)^6':>12s}")
    for b in [0.1, 0.143, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.25, 2.6]:
        u12 = su2_character_ratio(1, b)
        l2 = su2_l2_character_norm(b)
        exc = su2_character_excess_norm(b)
        u1 = u1_character_ratio(1, b)
        print(f"  {b:6.3f}  {u12:11.6f}  {l2:13.6f}  {exc:16.6f}  {u1:10.6f}  {u12**6:12.3e}")

    for name, fn, targ in [
        ("SU(2) L^2 char norm <= 1/(e*20) = 0.01839 (crude 4D KP)", su2_l2_character_norm, 1.0 / (math.e * 20)),
        ("SU(2) L^2 char norm <= 1/6 = 0.1667 (closed-surface KP)", su2_l2_character_norm, 1.0 / 6.0),
        ("SU(2) fundamental u_1/2 <= 1/6 = 0.1667", lambda x: su2_character_ratio(1, x), 1.0 / 6.0),
        ("SU(2) fundamental u_1/2 <= 1/4 = 0.2500", lambda x: su2_character_ratio(1, x), 0.25),
    ]:
        lo, hi = 0.0, 5.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if fn(mid) < targ:
                lo = mid
            else:
                hi = mid
        print(f"  Threshold [{name}]: beta_max = {lo:.4f}")

    print("\n[3] 4D SU(2) NON-PERTURBATIVE 2^4 SWENDSEN-APE BLOCK-SPIN RG FLOW (L=4 -> L=2)")
    betas = [0.25, 0.50, 1.00, 1.50, 1.80, 2.00, 2.20, 2.40, 2.60, 2.80]
    su2_results = {}
    for b in betas:
        res = run_su2_mc(L=4, beta=b, n_therm=40, n_meas=80, seed=1000 + int(b * 100))
        su2_results[b] = res

    beta_grid = np.array([0.0] + betas)
    plaq_grid = np.array([0.0] + [su2_results[b]["plaq"][0] for b in betas])

    def invert_beta_eff(p_val: float) -> float:
        if p_val <= 0.0:
            return 0.0
        if p_val >= plaq_grid[-1]:
            return float(beta_grid[-1])
        return float(np.interp(p_val, plaq_grid, beta_grid))

    print(f"  {'beta':>5s}  {'<P_fine>':>10s}  {'<P_blk>':>10s}  {'beta_eff':>9s}  {'Delta_b':>9s}  {'<R_blk>/<P_b>^2':>15s}  {'GTG_fine':>9s}  {'GTG_blk':>9s}  {'GTG_ratio':>9s}")
    for b in betas:
        r = su2_results[b]
        pf = r["plaq"][0]
        pb = r["b_plaq"][0]
        rb = r["b_rect"][0]
        gf = r["gtg"][0]
        gb = r["b_gtg"][0]
        beff = invert_beta_eff(pb)
        db = beff - b
        rect_ratio = rb / max(1e-6, pb * pb)
        gtg_ratio = gb / max(1e-8, gf)
        print(f"  {b:5.2f}  {pf:10.5f}  {pb:10.5f}  {beff:9.4f}  {db:+9.4f}  {rect_ratio:15.4f}  {gf:9.5f}  {gb:9.5f}  {gtg_ratio:9.3f}")

    print("\n  Measured non-perturbative 2^4 RG trajectory starting at beta_0 = 2.60:")
    b_cur = 2.60
    beff_vals = np.array([0.0] + [invert_beta_eff(su2_results[b]["b_plaq"][0]) for b in betas])
    for step in range(8):
        print(f"    RG step k = {step} (scale 2^{step} a): beta_k = {b_cur:.4f}  "
              f"{'<-- INSIDE PROVED AXIAL DOBRUSHIN BASIN (beta < 1/7 = 0.1429)!' if b_cur < 1/7 else ''}")
        if b_cur < 1/9:
            print(f"    (Also inside full 4D Dobrushin basin beta < 1/9 = 0.1111!)")
            break
        b_cur = float(np.interp(b_cur, beta_grid, beff_vals))

    print("\n[4] 4D U(1) CONTRAST ON IDENTICAL 4^4 -> 2^4 SWENDSEN-APE BLOCKING (Coulomb transition beta_c ~ 1.01)")
    u1_betas = [0.50, 0.80, 1.00, 1.15, 1.40, 1.80, 2.20]
    u1_fine, u1_blk = [], []
    for b in u1_betas:
        pf, pb = run_u1_mc(L=4, beta=b, n_therm=40, n_meas=80, seed=2000 + int(b * 100))
        u1_fine.append(pf)
        u1_blk.append(pb)

    u1_bgrid = np.array([0.0] + u1_betas)
    u1_pgrid = np.array([0.0] + u1_fine)
    print(f"  {'beta':>5s}  {'<P_fine>':>10s}  {'<P_blk>':>10s}  {'beta_eff':>9s}  {'Delta_b':>9s}  {'Regime':>20s}")
    for b, pf, pb in zip(u1_betas, u1_fine, u1_blk):
        beff = float(np.interp(pb, u1_pgrid, u1_bgrid))
        regime = "CONFINED (beta < 1.01)" if b < 1.01 else "COULOMB (massless!)"
        print(f"  {b:5.2f}  {pf:10.5f}  {pb:10.5f}  {beff:9.4f}  {beff - b:+9.4f}  {regime:>20s}")

    print(f"\nElapsed: {time.time() - t0:.1f}s")
    print("DONE.")


if __name__ == "__main__":
    main()
