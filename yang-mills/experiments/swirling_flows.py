#!/usr/bin/env python3

import math
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.linalg import eigh

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "yang-mills" / "experiments"))
import nonlocal_strain as nc

OUT_PATH = ROOT / "yang-mills" / "data" / "swirling_flows.txt"


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)



def su2_iwf_grad(U, T, n_steps, beta):
    dt = T / n_steps
    traj = [U.copy()]
    cur = U.copy()
    for _ in range(n_steps):
        _, g, _ = nc.su2_plaq_val_and_grad(cur)
        cur = nc.qmul(cur, nc.qexp_im(dt * g))
        cur /= np.linalg.norm(cur, axis=-1, keepdims=True)
        traj.append(cur)

    P_T, g_T, _ = nc.su2_plaq_val_and_grad(traj[n_steps])
    P_0, g_0, _ = nc.su2_plaq_val_and_grad(traj[0])

    w_term = g_T.copy()
    w_int = (0.5 * dt) * g_T.copy()

    def step_vjp(U_k, w_next):
        wn = float(np.linalg.norm(w_next))
        if wn < 1e-18:
            return np.zeros_like(w_next)
        return None

    return None


def su2_single_step_adjoint(U_k, g_k, dt, w_next):
    E = nc.qexp_im(dt * g_k)
    w_q = np.concatenate([np.zeros(w_next.shape[:-1] + (1,)), w_next], axis=-1)
    ad_w = nc.qmul(nc.qmul(E, w_q), nc.qconj(E))[..., 1:]

    v = dt * g_k
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    n2 = n ** 2
    v_dot_w = np.sum(v * w_next, axis=-1, keepdims=True)
    w_par = np.where(n > 1e-7, (v_dot_w / np.where(n > 1e-7, n2, 1.0)) * v, 0.0)
    w_perp = w_next - w_par
    c1 = np.where(n > 1e-5, np.sin(n) * np.cos(n) / np.where(n > 1e-5, n, 1.0),
                  1.0 - (2.0 / 3.0) * n2 + (2.0 / 15.0) * (n2 ** 2))
    c2 = np.where(n > 1e-5, (np.sin(n) ** 2) / np.where(n > 1e-5, n2, 1.0),
                  1.0 - (1.0 / 3.0) * n2 + (2.0 / 45.0) * (n2 ** 2))
    psi = dt * (w_par + c1 * w_perp + c2 * np.cross(v, w_next))

    pnorm = float(np.linalg.norm(psi))
    if pnorm < 1e-18:
        hvp = np.zeros_like(psi)
    else:
        eps = 1e-5 / pnorm
        _, gp, _ = nc.su2_plaq_val_and_grad(nc.qmul(U_k, nc.qexp_im(eps * psi)))
        _, gm, _ = nc.su2_plaq_val_and_grad(nc.qmul(U_k, nc.qexp_im(-eps * psi)))
        Dpsi_g = (gp - gm) / (2.0 * eps)
        hvp = Dpsi_g + 2.0 * np.cross(psi, g_k)
    return ad_w + hvp


def su2_iwf_fast_exact(U, T_list, dt_target=0.05, beta=1.0):
    T_max = max(T_list)
    n_total = max(1, int(round(T_max / dt_target)))
    dt = T_max / n_total
    step_map = {T: int(round(T / dt)) for T in T_list}

    traj_U = [U.copy()]
    traj_P = []
    traj_g = []
    cur = U.copy()
    for k in range(n_total):
        Pk, gk, _ = nc.su2_plaq_val_and_grad(cur)
        traj_P.append(Pk)
        traj_g.append(gk)
        cur = nc.qmul(cur, nc.qexp_im(dt * gk))
        cur /= np.linalg.norm(cur, axis=-1, keepdims=True)
        traj_U.append(cur)
    P_end, g_end, _ = nc.su2_plaq_val_and_grad(traj_U[n_total])
    traj_P.append(P_end)
    traj_g.append(g_end)

    out = {}
    for T in sorted(T_list):
        nT = step_map[T]
        w_term = traj_g[nT].copy()
        w_int = (0.5 * dt) * traj_g[nT].copy()
        for k in range(nT - 1, -1, -1):
            w_term = su2_single_step_adjoint(traj_U[k], traj_g[k], dt, w_term)
            w_int = su2_single_step_adjoint(traj_U[k], traj_g[k], dt, w_int)
            wt = 0.5 * dt if k == 0 else dt
            w_int += wt * traj_g[k]
        out[T] = {
            "P_T": traj_P[nT],
            "grad_P_T": w_term,
            "v_T": w_int / beta,
            "u_T": (0.5 * traj_P[0] + sum(traj_P[1:nT]) + 0.5 * traj_P[nT]) * dt / beta,
        }
    return traj_P[0], traj_g[0], out


def su2_gauge_project_horizontal(U, a):
    L = U.shape[0]
    def apply_D(phi):
        out = np.empty((L, L, L, L, 4, 3), dtype=np.float64)
        phi_q = np.concatenate([np.zeros((L, L, L, L, 1)), phi], axis=-1)
        for mu in range(4):
            Umu = U[..., mu, :]
            ad_inv = nc.qmul(nc.qmul(nc.qconj(Umu), phi_q), Umu)[..., 1:]
            out[..., mu, :] = ad_inv - np.roll(phi, -1, axis=mu)
        return out

    def apply_Dstar(v):
        out = np.zeros((L, L, L, L, 3), dtype=np.float64)
        for mu in range(4):
            Umu = U[..., mu, :]
            v_q = np.concatenate([np.zeros((L, L, L, L, 1)), v[..., mu, :]], axis=-1)
            ad_v = nc.qmul(nc.qmul(Umu, v_q), nc.qconj(Umu))[..., 1:]
            out += ad_v - np.roll(v[..., mu, :], +1, axis=mu)
        return out

    rhs = apply_Dstar(a)
    if float(np.linalg.norm(rhs)) < 1e-12:
        return a.copy()
    phi = np.zeros_like(rhs)
    r = rhs.copy()
    p = r.copy()
    rr = float(np.sum(r * r))
    for _ in range(40):
        Ap = apply_Dstar(apply_D(p))
        pAp = float(np.sum(p * Ap))
        if pAp < 1e-18:
            break
        alpha = rr / pAp
        phi += alpha * p
        r -= alpha * Ap
        rr_new = float(np.sum(r * r))
        if rr_new < 1e-20:
            break
        p = r + (rr_new / rr) * p
        rr = rr_new
    return a - apply_D(phi)


def su2_strain_apply(U, field_fn, a, eps=1e-5):
    an = float(np.linalg.norm(a))
    if an < 1e-18:
        return 0.0
    h = eps / an
    vp = field_fn(nc.qmul(U, nc.qexp_im(h * a)))
    vm = field_fn(nc.qmul(U, nc.qexp_im(-h * a)))
    Da_v = (vp - vm) / (2.0 * h)
    return float(np.sum(a * Da_v))


def su2_swirl_lie_bracket_field(U, grad_f_fn):
    _, gP, _ = nc.su2_plaq_val_and_grad(U)
    gf = grad_f_fn(U)
    return np.cross(gf, gP)


def su2_exact_div_nu(U, field_fn, beta, n_rademacher=0):
    L = U.shape[0]
    v0 = field_fn(U)
    _, gP, _ = nc.su2_plaq_val_and_grad(U)
    drift = beta * float(np.sum(gP * v0))
    eps = 1e-5
    if n_rademacher == 0:
        div_h = 0.0
        for x0 in range(L):
            for x1 in range(L):
                for x2 in range(L):
                    for x3 in range(L):
                        for mu in range(4):
                            for c in range(3):
                                d = np.zeros((L, L, L, L, 4, 3))
                                d[x0, x1, x2, x3, mu, c] = eps
                                vp = field_fn(nc.qmul(U, nc.qexp_im(d)))
                                vm = field_fn(nc.qmul(U, nc.qexp_im(-d)))
                                div_h += (vp[x0, x1, x2, x3, mu, c] - vm[x0, x1, x2, x3, mu, c]) / (2.0 * eps)
        return div_h + drift, div_h, drift
    else:
        rng = np.random.default_rng(12345)
        div_h = 0.0
        for _ in range(n_rademacher):
            xi = rng.choice([-1.0, 1.0], size=(L, L, L, L, 4, 3))
            vp = field_fn(nc.qmul(U, nc.qexp_im(eps * xi)))
            vm = field_fn(nc.qmul(U, nc.qexp_im(-eps * xi)))
            div_h += float(np.sum(xi * (vp - vm))) / (2.0 * eps)
        div_h /= n_rademacher
        return div_h + drift, div_h, drift



def u1_iwf_fast_exact(theta, T_list, dt_target=0.05, beta=1.0):
    T_max = max(T_list)
    n_total = max(1, int(round(T_max / dt_target)))
    dt = T_max / n_total
    step_map = {T: int(round(T / dt)) for T in T_list}

    traj_th = [theta.copy()]
    traj_P = []
    traj_g = []
    cur = theta.copy()
    for _ in range(n_total):
        Pk, gk, _ = nc.u1_plaq_val_and_grad(cur)
        traj_P.append(Pk)
        traj_g.append(gk)
        cur = cur + dt * gk
        traj_th.append(cur)
    P_end, g_end, _ = nc.u1_plaq_val_and_grad(traj_th[n_total])
    traj_P.append(P_end)
    traj_g.append(g_end)

    def step_vjp(th_k, w_next):
        wn = float(np.linalg.norm(w_next))
        if wn < 1e-18:
            return np.zeros_like(w_next)
        eps = 1e-5 / wn
        _, gp, _ = nc.u1_plaq_val_and_grad(th_k + eps * w_next)
        _, gm, _ = nc.u1_plaq_val_and_grad(th_k - eps * w_next)
        return w_next + dt * (gp - gm) / (2.0 * eps)

    out = {}
    for T in sorted(T_list):
        nT = step_map[T]
        w_term = traj_g[nT].copy()
        w_int = (0.5 * dt) * traj_g[nT].copy()
        for k in range(nT - 1, -1, -1):
            w_term = step_vjp(traj_th[k], w_term)
            w_int = step_vjp(traj_th[k], w_int)
            wt = 0.5 * dt if k == 0 else dt
            w_int += wt * traj_g[k]
        out[T] = {
            "P_T": traj_P[nT],
            "grad_P_T": w_term,
            "v_T": w_int / beta,
            "u_T": (0.5 * traj_P[0] + sum(traj_P[1:nT]) + 0.5 * traj_P[nT]) * dt / beta,
        }
    return traj_P[0], traj_g[0], out



def run_self_tests(lines):
    log(lines, "=" * 84)
    log(lines, "SECTION 1: EXACT SELF-TESTS (NON-ABELIAN SWIRL DIV_NU = 0 & FAST IWF ADJOINT)")
    log(lines, "=" * 84)
    rng = np.random.default_rng(20261221)
    U2 = rng.standard_normal((2, 2, 2, 2, 4, 4))
    U2 /= np.linalg.norm(U2, axis=-1, keepdims=True)
    beta = 2.3

    _, _, res = su2_iwf_fast_exact(U2, [0.20], dt_target=0.04, beta=beta)
    d = rng.standard_normal((2, 2, 2, 2, 4, 3))
    d /= np.linalg.norm(d)
    eps = 1e-5
    _, _, rp = su2_iwf_fast_exact(nc.qmul(U2, nc.qexp_im(eps * d)), [0.20], dt_target=0.04, beta=beta)
    _, _, rm = su2_iwf_fast_exact(nc.qmul(U2, nc.qexp_im(-eps * d)), [0.20], dt_target=0.04, beta=beta)
    nd_PT = (rp[0.20]["P_T"] - rm[0.20]["P_T"]) / (2.0 * eps)
    ad_PT = float(np.sum(res[0.20]["grad_P_T"] * d))
    err_PT = abs(nd_PT - ad_PT) / max(abs(ad_PT), 1.0)
    nd_uT = (rp[0.20]["u_T"] - rm[0.20]["u_T"]) / (2.0 * eps)
    ad_uT = float(np.sum(res[0.20]["v_T"] * d))
    err_uT = abs(nd_uT - ad_uT) / max(abs(ad_uT), 1.0)
    log(lines, f"  [SU(2) 2^4] Fast exact reverse-mode grad P(Phi_0.20) rel err = {err_PT:.3e}")
    log(lines, f"  [SU(2) 2^4] Fast exact reverse-mode grad u_T(T=0.20) rel err = {err_uT:.3e}")
    assert err_PT < 1e-8 and err_uT < 1e-8

    for name, gf_fn, tol in [
        ("f = Polyakov^2 ", lambda V: nc.su2_polyakov_sq_val_and_grad(V)[1], 1e-8),
        ("f = sq2x2      ", lambda V: nc.su2_sq2x2_val_and_grad(V)[1], 1e-8),
        ("f = P(Phi_0.16)", lambda V: su2_iwf_fast_exact(V, [0.16], dt_target=0.04, beta=beta)[2][0.16]["grad_P_T"], 1e-5),
    ]:
        w_fn = lambda V, fn=gf_fn: su2_swirl_lie_bracket_field(V, fn)
        w0 = w_fn(U2)
        wnorm = float(np.linalg.norm(w0))
        div_nu, div_h, drift = su2_exact_div_nu(U2, w_fn, beta, n_rademacher=0)
        log(lines, f"  [SU(2) 2^4] Exact div_nu([grad({name}), grad P]) = {div_nu:+.3e} "
                   f"(div_Haar={div_h:+.3e}, drift={drift:+.3e}, |w|={wnorm:.2f})")
        assert abs(div_nu) / max(wnorm, 1.0) < tol
        assert abs(drift) / max(wnorm, 1.0) < 1e-13

    a_rand = rng.standard_normal((2, 2, 2, 2, 4, 3))
    a_hor = su2_gauge_project_horizontal(U2, a_rand)
    phi = rng.standard_normal((2, 2, 2, 2, 3))
    Dphi = np.empty_like(a_hor)
    phi_q = np.concatenate([np.zeros((2, 2, 2, 2, 1)), phi], axis=-1)
    for mu in range(4):
        Umu = U2[..., mu, :]
        Dphi[..., mu, :] = nc.qmul(nc.qmul(nc.qconj(Umu), phi_q), Umu)[..., 1:] - np.roll(phi, -1, axis=mu)
    err_hor = abs(float(np.sum(a_hor * Dphi))) / (float(np.linalg.norm(a_hor)) * float(np.linalg.norm(Dphi)))
    log(lines, f"  [SU(2) 2^4] Exact horizontal projection orthogonality err    = {err_hor:.3e}")
    assert err_hor < 1e-10
    th2 = rng.uniform(-math.pi, math.pi, size=(2, 2, 2, 2, 4))
    _, _, ru = u1_iwf_fast_exact(th2, [0.20], dt_target=0.04, beta=1.1)
    du = rng.standard_normal((2, 2, 2, 2, 4)); du /= np.linalg.norm(du)
    _, _, rup = u1_iwf_fast_exact(th2 + eps * du, [0.20], dt_target=0.04, beta=1.1)
    _, _, rum = u1_iwf_fast_exact(th2 - eps * du, [0.20], dt_target=0.04, beta=1.1)
    err_u1 = abs((rup[0.20]["u_T"] - rum[0.20]["u_T"]) / (2.0 * eps) - float(np.sum(ru[0.20]["v_T"] * du)))
    log(lines, f"  [U(1)  2^4] Fast exact reverse-mode grad u_T(T=0.20) abs err = {err_u1:.3e}")
    assert err_u1 < 1e-8
    log(lines, "  [PASS] ALL Phase 1 & Phase 2 exact swirling & adjoint self-tests passed!\n")



def run_single_job(args):
    theory, beta, L, n_therm, n_meas, n_skip, T_list, seed = args
    lines = []
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")
    t0 = time.time()

    if is_su2:
        cfg = np.zeros((L, L, L, L, 4, 4))
        cfg[..., 0] = 1.0
        for _ in range(n_therm):
            nc.su2_heatbath_sweep(cfg, beta, rng)
    else:
        cfg = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
        eps_mc = min(math.pi, 1.6 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm):
            nc.u1_metropolis_sweep(cfg, beta, eps_mc, rng)

    n_ops = 5
    O_vals = np.empty((n_meas, n_ops))
    P_vals = np.empty(n_meas)
    P_T_vals = {T: np.empty(n_meas) for T in T_list}
    K_mat = np.zeros((n_ops, n_ops))
    S_iwf_per_cfg = {T: np.empty((n_meas, n_ops, n_ops)) for T in T_list}
    S_bdry_flow_per_cfg = {T: np.empty((n_meas, n_ops, n_ops)) for T in [0.64, 1.28]}
    S_swirl_per_cfg = np.empty((n_meas, 3, n_ops, n_ops)) if is_su2 else None
    G_grad_per_cfg = np.empty((n_meas, n_ops, n_ops))
    lap_uT_est = {T: np.empty(n_meas) for T in [0.64, 1.28]}
    swirl_l2_norms = np.zeros(3) if is_su2 else None
    iwf06_l2_norm = 0.0

    n_hor_probe = min(16, n_meas)
    hor_probes = []

    for m in range(n_meas):
        for _ in range(n_skip):
            if is_su2:
                nc.su2_heatbath_sweep(cfg, beta, rng)
            else:
                nc.u1_metropolis_sweep(cfg, beta, eps_mc, rng)

        if is_su2:
            P0, g0, iwf = su2_iwf_fast_exact(cfg, T_list, dt_target=0.08, beta=beta)
            Op, gp = nc.su2_polyakov_sq_val_and_grad(cfg)
            ops_v = [P0, iwf[0.24]["P_T"], iwf[0.64]["P_T"], iwf[1.28]["P_T"], Op]
            ops_g = [g0, iwf[0.24]["grad_P_T"], iwf[0.64]["grad_P_T"], iwf[1.28]["grad_P_T"], gp]
            O_vals[m] = ops_v
            P_vals[m] = P0
            for T in T_list:
                P_T_vals[T][m] = iwf[T]["P_T"]
            Gmat = np.stack([g.ravel() for g in ops_g], axis=0)
            G_grad_per_cfg[m] = Gmat @ Gmat.T
            K_mat += G_grad_per_cfg[m]

            iwf06_l2_norm += float(np.sum(iwf[0.64]["v_T"] ** 2))
            w_swirls = [
                np.cross(iwf[0.24]["grad_P_T"], g0),
                np.cross(iwf[0.64]["grad_P_T"], g0),
                np.cross(iwf[0.64]["v_T"], g0),
            ]
            for s in range(3):
                swirl_l2_norms[s] += float(np.sum(w_swirls[s] ** 2))

            for b in range(n_ops):
                gb = ops_g[b]
                gn = float(np.linalg.norm(gb))
                if gn < 1e-16:
                    for T in T_list:
                        S_iwf_per_cfg[T][m, :, b] = 0.0
                    for T in [0.64, 1.28]:
                        S_bdry_flow_per_cfg[T][m, :, b] = 0.0
                    S_swirl_per_cfg[m, :, :, b] = 0.0
                    continue
                eps = 1e-5 / gn
                Up = nc.qmul(cfg, nc.qexp_im(eps * gb))
                Um = nc.qmul(cfg, nc.qexp_im(-eps * gb))
                _, g0p, iwfp = su2_iwf_fast_exact(Up, T_list, dt_target=0.08, beta=beta)
                _, g0m, iwfm = su2_iwf_fast_exact(Um, T_list, dt_target=0.08, beta=beta)
                for T in T_list:
                    dv = (iwfp[T]["v_T"] - iwfm[T]["v_T"]) / (2.0 * eps)
                    S_iwf_per_cfg[T][m, :, b] = Gmat @ dv.ravel()
                for T in [0.64, 1.28]:
                    dv_b = (iwfp[T]["grad_P_T"] - iwfm[T]["grad_P_T"]) / (2.0 * eps)
                    S_bdry_flow_per_cfg[T][m, :, b] = Gmat @ dv_b.ravel()
                w_p = [
                    np.cross(iwfp[0.24]["grad_P_T"], g0p),
                    np.cross(iwfp[0.64]["grad_P_T"], g0p),
                    np.cross(iwfp[0.64]["v_T"], g0p),
                ]
                w_m = [
                    np.cross(iwfm[0.24]["grad_P_T"], g0m),
                    np.cross(iwfm[0.64]["grad_P_T"], g0m),
                    np.cross(iwfm[0.64]["v_T"], g0m),
                ]
                for s in range(3):
                    dw = (w_p[s] - w_m[s]) / (2.0 * eps)
                    S_swirl_per_cfg[m, s, :, b] = Gmat @ dw.ravel()

            for T in T_list:
                S_iwf_per_cfg[T][m] = 0.5 * (S_iwf_per_cfg[T][m] + S_iwf_per_cfg[T][m].T)
            for T in [0.64, 1.28]:
                S_bdry_flow_per_cfg[T][m] = 0.5 * (S_bdry_flow_per_cfg[T][m] + S_bdry_flow_per_cfg[T][m].T)
            for s in range(3):
                S_swirl_per_cfg[m, s] = 0.5 * (S_swirl_per_cfg[m, s] + S_swirl_per_cfg[m, s].T)

            for T in [0.64, 1.28]:
                lap_uT_est[T][m] = 0.0
            for _ in range(2):
                xi = rng.choice([-1.0, 1.0], size=(L, L, L, L, 4, 3))
                eps_h = 1e-5 / math.sqrt(xi.size)
                _, _, iwp = su2_iwf_fast_exact(nc.qmul(cfg, nc.qexp_im(eps_h * xi)), [0.64, 1.28], dt_target=0.08, beta=beta)
                _, _, iwm = su2_iwf_fast_exact(nc.qmul(cfg, nc.qexp_im(-eps_h * xi)), [0.64, 1.28], dt_target=0.08, beta=beta)
                for T in [0.64, 1.28]:
                    lap_uT_est[T][m] += 0.5 * float(np.sum(xi * (iwp[T]["v_T"] - iwm[T]["v_T"]))) / (2.0 * eps_h)

            if m < n_hor_probe:
                for _ in range(2):
                    a = su2_gauge_project_horizontal(cfg, rng.standard_normal((L, L, L, L, 4, 3)))
                    a /= max(float(np.linalg.norm(a)), 1e-12)
                    eps_a = 1e-5
                    Up = nc.qmul(cfg, nc.qexp_im(eps_a * a))
                    Um = nc.qmul(cfg, nc.qexp_im(-eps_a * a))
                    _, g0p, iwfp = su2_iwf_fast_exact(Up, [0.24, 0.64], dt_target=0.08, beta=beta)
                    _, g0m, iwfm = su2_iwf_fast_exact(Um, [0.24, 0.64], dt_target=0.08, beta=beta)
                    s_v06 = float(np.sum(a * (iwfp[0.64]["v_T"] - iwfm[0.64]["v_T"]))) / (2.0 * eps_a)
                    s_w = [
                        float(np.sum(a * (np.cross(iwfp[0.24]["grad_P_T"], g0p) - np.cross(iwfm[0.24]["grad_P_T"], g0m)))) / (2.0 * eps_a),
                        float(np.sum(a * (np.cross(iwfp[0.64]["grad_P_T"], g0p) - np.cross(iwfm[0.64]["grad_P_T"], g0m)))) / (2.0 * eps_a),
                        float(np.sum(a * (np.cross(iwfp[0.64]["v_T"], g0p) - np.cross(iwfm[0.64]["v_T"], g0m)))) / (2.0 * eps_a),
                    ]
                    hor_probes.append((s_v06, s_w))
        else:
            P0, g0, iwf = u1_iwf_fast_exact(cfg, T_list, dt_target=0.08, beta=beta)
            Op, gp = nc.u1_polyakov_sq_val_and_grad(cfg)
            ops_v = [P0, iwf[0.24]["P_T"], iwf[0.64]["P_T"], iwf[1.28]["P_T"], Op]
            ops_g = [g0, iwf[0.24]["grad_P_T"], iwf[0.64]["grad_P_T"], iwf[1.28]["grad_P_T"], gp]
            O_vals[m] = ops_v
            P_vals[m] = P0
            for T in T_list:
                P_T_vals[T][m] = iwf[T]["P_T"]
            Gmat = np.stack([g.ravel() for g in ops_g], axis=0)
            G_grad_per_cfg[m] = Gmat @ Gmat.T
            K_mat += G_grad_per_cfg[m]
            iwf06_l2_norm += float(np.sum(iwf[0.64]["v_T"] ** 2))
            for b in range(n_ops):
                gb = ops_g[b]
                gn = float(np.linalg.norm(gb))
                if gn < 1e-16:
                    for T in T_list:
                        S_iwf_per_cfg[T][m, :, b] = 0.0
                    for T in [0.64, 1.28]:
                        S_bdry_flow_per_cfg[T][m, :, b] = 0.0
                    continue
                eps = 1e-5 / gn
                _, _, iwfp = u1_iwf_fast_exact(cfg + eps * gb, T_list, dt_target=0.08, beta=beta)
                _, _, iwfm = u1_iwf_fast_exact(cfg - eps * gb, T_list, dt_target=0.08, beta=beta)
                for T in T_list:
                    dv = (iwfp[T]["v_T"] - iwfm[T]["v_T"]) / (2.0 * eps)
                    S_iwf_per_cfg[T][m, :, b] = Gmat @ dv.ravel()
                for T in [0.64, 1.28]:
                    dv_b = (iwfp[T]["grad_P_T"] - iwfm[T]["grad_P_T"]) / (2.0 * eps)
                    S_bdry_flow_per_cfg[T][m, :, b] = Gmat @ dv_b.ravel()
            for T in T_list:
                S_iwf_per_cfg[T][m] = 0.5 * (S_iwf_per_cfg[T][m] + S_iwf_per_cfg[T][m].T)
            for T in [0.64, 1.28]:
                S_bdry_flow_per_cfg[T][m] = 0.5 * (S_bdry_flow_per_cfg[T][m] + S_bdry_flow_per_cfg[T][m].T)
            for T in [0.64, 1.28]:
                lap_uT_est[T][m] = 0.0
            for _ in range(2):
                xi = rng.choice([-1.0, 1.0], size=(L, L, L, L, 4))
                eps_h = 1e-5 / math.sqrt(xi.size)
                _, _, iwp = u1_iwf_fast_exact(cfg + eps_h * xi, [0.64, 1.28], dt_target=0.08, beta=beta)
                _, _, iwm = u1_iwf_fast_exact(cfg - eps_h * xi, [0.64, 1.28], dt_target=0.08, beta=beta)
                for T in [0.64, 1.28]:
                    lap_uT_est[T][m] += 0.5 * float(np.sum(xi * (iwp[T]["v_T"] - iwm[T]["v_T"]))) / (2.0 * eps_h)

    K_mat /= n_meas
    Oc = O_vals - np.mean(O_vals, axis=0, keepdims=True)
    M_mat = (Oc.T @ Oc) / n_meas
    M_reg = 0.5 * (M_mat + M_mat.T) + 1e-10 * np.trace(M_mat) * np.eye(n_ops)
    K_sym = 0.5 * (K_mat + K_mat.T)
    evals, evecs = eigh(K_sym, M_reg)
    f_var = float(evals[0])
    c_min = evecs[:, 0]
    h_vals = Oc @ c_min
    h_std = float(np.sqrt(np.mean(h_vals ** 2)))
    c_min = c_min / h_std
    h_vals = h_vals / h_std
    grad_h_sq = np.einsum("a,mab,b->m", c_min, G_grad_per_cfg, c_min)
    E_grad_sq = float(np.mean(grad_h_sq))
    E_obs = grad_h_sq - E_grad_sq * (h_vals ** 2)
    P_c = P_vals - np.mean(P_vals)
    var_P = float(np.mean(P_c ** 2))

    def hf_cov(X):
        Xc = X - np.mean(X)
        prod = E_obs * Xc / (2.0 * E_grad_sq)
        return float(np.mean(prod)), float(np.std(prod, ddof=1) / math.sqrt(n_meas))

    sig_HF, sig_HF_se = hf_cov(P_vals)

    elapsed = time.time() - t0
    lines.append(f"\n  4D {theory} L={L}^4 beta={beta:.2f}  ({elapsed:.1f}s, f_var={E_grad_sq:.4f}, "
                 f"sigma_HF={sig_HF:+.3f}+/-{sig_HF_se:.3f}, Gauss_free={-0.5/beta:+.3f}):")

    lines.append("    [PHASE 2] Exact 3-Way Non-Perturbative IWF Split across flow time T:")
    lines.append(f"    {'T':>5} | {'Var(PT)/VarP':>12} | {'sig_IWF +/- SE':>16} | {'sig_bdry +/- SE':>16} | {'sig_lap(exact)':>15} | {'sig_lap(Hutch)':>16} | {'R2_full':>8}")
    lines.append("    " + "-" * 102)
    for T in T_list:
        PT_c = P_T_vals[T] - np.mean(P_T_vals[T])
        var_ratio = float(np.mean(PT_c ** 2)) / max(var_P, 1e-18)
        s_iwf_m = np.einsum("a,mab,b->m", c_min, S_iwf_per_cfg[T], c_min) / E_grad_sq
        sig_iwf = float(np.mean(s_iwf_m))
        sig_iwf_se = float(np.std(s_iwf_m, ddof=1) / math.sqrt(n_meas))
        sig_bdry, sig_bdry_se = hf_cov(P_T_vals[T])
        sig_true = -sig_HF
        sig_b = -sig_bdry
        sig_lap_exact = sig_true - sig_iwf - sig_b
        if T in lap_uT_est:
            sl_h, sl_h_se = hf_cov(lap_uT_est[T])
            sl_h_str = f"{-sl_h:+7.3f}+/-{sl_h_se:5.3f}"
            res_full = PT_c + (lap_uT_est[T] - np.mean(lap_uT_est[T]))
            r2_full = 1.0 - float(np.mean(res_full ** 2)) / max(var_P, 1e-18)
            r2_str = f"{r2_full:+8.4f}"
        else:
            sl_h_str = f"{'---':>16}"
            r2_str = f"{'---':>8}"
        lines.append(
            f"    {T:5.2f} | {var_ratio:12.5f} | {sig_iwf:+7.3f}+/-{sig_iwf_se:5.3f} | "
            f"{sig_b:+7.3f}+/-{sig_bdry_se:5.3f} | {sig_lap_exact:+15.3f} | {sl_h_str} | {r2_str}"
        )

    lines.append("    [PHASE 2] Stage-2 Coarse Boundary Flow v_coarse = c_b * grad P(Phi_T):")
    for T in [0.64, 1.28]:
        s_bf_m = np.einsum("a,mab,b->m", c_min, S_bdry_flow_per_cfg[T], c_min) / E_grad_sq
        sig_bf = float(np.mean(s_bf_m)) / beta
        sig_bf_se = float(np.std(s_bf_m, ddof=1) / math.sqrt(n_meas)) / beta
        lines.append(f"      T={T:.2f}: coarse boundary flow strain (1/beta)*<S(grad P_T)> = {sig_bf:+.4f} +/- {sig_bf_se:.4f}")

    if is_su2:
        s06_m = np.einsum("a,mab,b->m", c_min, S_iwf_per_cfg[0.64], c_min) / grad_h_sq
        sw_m = np.stack([
            np.einsum("a,mab,b->m", c_min, S_swirl_per_cfg[:, s], c_min) / grad_h_sq
            for s in range(3)
        ], axis=1)
        sw_names = ["[grad P_0.24, grad P]", "[grad P_0.64, grad P]", "[v_IWF_0.64, grad P]"]
        lines.append("    [PHASE 1] Exact Non-Abelian Swirling Flows w_f = [grad f, grad P] (div_nu w_f == 0):")
        for s in range(3):
            w_eig_mean = float(np.mean(np.einsum("a,mab,b->m", c_min, S_swirl_per_cfg[:, s], c_min) / E_grad_sq))
            w_eig_se = float(np.std(np.einsum("a,mab,b->m", c_min, S_swirl_per_cfg[:, s], c_min) / E_grad_sq, ddof=1) / math.sqrt(n_meas))
            corr_s06 = float(np.corrcoef(s06_m, sw_m[:, s])[0, 1])
            lines.append(f"      Swirl {s} {sw_names[s]:>22}: mode_mean={w_eig_mean:+.4f}+/-{w_eig_se:.4f} (0 on exact eig), "
                         f"corr_with_s06(U)={corr_s06:+.3f}, |w|/|v06|={math.sqrt(swirl_l2_norms[s]/max(iwf06_l2_norm,1e-18)):.2f}")

        half = n_meas // 2
        A_tr = sw_m[:half] - np.mean(sw_m[:half], axis=0, keepdims=True)
        y_tr = -(s06_m[:half] - np.mean(s06_m[:half]))
        alpha_opt, _, _, _ = np.linalg.lstsq(A_tr, y_tr, rcond=None)
        s_raw_te = s06_m[half:]
        s_sw_te = s06_m[half:] + sw_m[half:] @ alpha_opt
        lines.append(
            f"      Out-of-sample h_min(U) stretching (v_0.60 -> v_0.60 + alpha*w): "
            f"std {np.std(s_raw_te):.4f}->{np.std(s_sw_te):.4f} ({np.std(s_sw_te)/max(np.std(s_raw_te),1e-12):.3f}x), "
            f"p95 {np.percentile(s_raw_te,95):+.4f}->{np.percentile(s_sw_te,95):+.4f}, "
            f"max {np.max(s_raw_te):+.4f}->{np.max(s_sw_te):+.4f}"
        )

        hv = np.array([x[0] for x in hor_probes])
        hw = np.array([x[1] for x in hor_probes])
        nh = len(hv) // 2
        a_h, _, _, _ = np.linalg.lstsq(hw[:nh], -hv[:nh], rcond=None)
        hv_te = hv[nh:]
        hv_sw = hv[nh:] + hw[nh:] @ a_h
        lines.append(
            f"      Out-of-sample random-horizontal stretching <a,S a> (v_0.60 -> +swirl): "
            f"std {np.std(hv_te):.4f}->{np.std(hv_sw):.4f} ({np.std(hv_sw)/max(np.std(hv_te),1e-12):.3f}x), "
            f"max {np.max(hv_te):+.4f}->{np.max(hv_sw):+.4f}"
        )
    else:
        lines.append("    [PHASE 1] 4D U(1) control: [grad f, grad P]_g == 0 IDENTICALLY (purely non-Abelian).")

    return theory, L, beta, lines


def main():
    t_all = time.time()
    lines = []
    run_self_tests(lines)

    T_list = [0.24, 0.64, 1.28]
    tasks = [
        ("SU(2)", 2.15, 3, 60, 40, 2, T_list, 20261251),
        ("SU(2)", 2.15, 4, 80, 40, 2, T_list, 20261252),
        ("SU(2)", 2.35, 4, 80, 40, 2, T_list, 20261253),
        ("SU(2)", 2.55, 4, 80, 40, 2, T_list, 20261254),
        ("U(1)",  0.98, 4, 100, 40, 3, T_list, 20261255),
        ("U(1)",  1.02, 4, 100, 40, 3, T_list, 20261256),
        ("U(1)",  1.25, 4, 100, 40, 3, T_list, 20261257),
    ]

    with ProcessPoolExecutor(max_workers=7) as ex:
        results = list(ex.map(run_single_job, tasks))

    log(lines, "=" * 102)
    log(lines, "SECTION 2: PHASE 1 (SWIRLING FLOWS) & PHASE 2 (MULTI-T TWO-SCALE IWF BOUNDARY SPLIT)")
    log(lines, "=" * 102)
    for _th, _L, _b, blk in results:
        for ln in blk:
            log(lines, ln)

    log(lines, f"\nCompleted Phase 1 & Phase 2 probe in {time.time() - t_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}")


if __name__ == "__main__":
    main()
