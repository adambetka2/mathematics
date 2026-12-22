#!/usr/bin/env python3

from __future__ import annotations
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import numpy as np
from scipy.linalg import eigh

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import langevin_semigroup as lss

OUT_PATH = Path(__file__).resolve().parent.parent / "data" / "weak-coupling-limit.txt"
SIG_CRIT_SU2 = 3.0 * (math.pi ** 2) / 11.0


def log(lines: list[str], msg: str = "") -> None:
    print(msg, flush=True)
    lines.append(msg)



def section1_polarized_bochner_to_infinity(lines: list[str]) -> None:
    log(lines, "=" * 106)
    log(lines, "SECTION 1: 16-DIGIT EXACT POLARIZED BOCHNER-STRAIN 3-TERM ANATOMY AS beta -> 100 (S^1 vs S^3)")
    log(lines, "  Exact Lean theorem: strain(u_T)/f = B_T (Hess-Hess) + R_T (c_A/4 Ricci) - M_T (Action-Hessian)")
    log(lines, "=" * 106)

    from numpy.polynomial.legendre import leggauss
    N_quad = 240
    z, wz = leggauss(N_quad)
    phi = 0.5 * math.pi * (z + 1.0)
    dphi = 0.5 * math.pi * wz
    sinp = np.sin(phi)
    cosp = np.cos(phi)


    K = 55
    n_arr = np.arange(K)
    Phi = np.cos(np.outer(phi, n_arr))
    dPhi = -np.sin(np.outer(phi, n_arr)) * n_arr
    d2Phi = -Phi * (n_arr ** 2)

    for geom, name, ric_coeff in [("S1", "S^1 (U(1), Ric=0)", 0.0), ("S3", "S^3 (SU(2), Ric=2)", 2.0)]:
        log(lines, f"\n  --- {name} ---")
        log(lines, f"  {'beta':>6} | {'f_gap':>9} | {'sig_HF':>10} | {'beta*sig':>9} | {'B_T(Hess)':>10} | "
                   f"{'R_T(Ric)':>10} | {'-M_T(Act)':>10} | {'pol_err':>8} | {'<(h2-1)Pc>/f':>12}")
        log(lines, "  " + "-" * 102)
        for beta in [0.5, 1.0, 2.0, 5.0, 10.0, 25.0, 50.0, 100.0]:
            logw = beta * cosp
            logw -= np.max(logw)
            jac = (sinp ** 2) if geom == "S3" else np.ones_like(phi)
            w = jac * np.exp(logw) * dphi
            w /= np.sum(w)

            M = (Phi.T * w) @ Phi
            Kmat = (dPhi.T * w) @ dPhi
            M = 0.5 * (M + M.T); Kmat = 0.5 * (Kmat + Kmat.T)
            mev, mvc = eigh(M)
            keep = mev > 1e-13 * np.max(mev)
            W = mvc[:, keep] / np.sqrt(mev[keep])[None, :]
            evals, evecs = eigh(0.5 * (W.T @ Kmat @ W + (W.T @ Kmat @ W).T))
            C = W @ evecs

            f = float(evals[1])
            c_h = C[:, 1]
            h = Phi @ c_h
            dh = dPhi @ c_h
            d2h = d2Phi @ c_h

            P_c = cosp - float(np.sum(w * cosp))
            Efn = Phi @ C[:, 1:]
            p_coeff = (Efn.T * w) @ P_c
            u_coeff = p_coeff / evals[1:]
            c_u = C[:, 1:] @ u_coeff
            u = Phi @ c_u
            du = dPhi @ c_u
            d2u = d2Phi @ c_u

            sig_HF = float(np.sum(w * (f * (h ** 2) - dh ** 2) * P_c)) / (2.0 * f)
            sig_strain = float(np.sum(w * d2u * (dh ** 2))) / f

            cotp = cosp / np.maximum(sinp, 1e-12)
            B_rad = float(np.sum(w * h * d2h * d2u)) / f
            B_ang = (2.0 * float(np.sum(w * (cotp ** 2) * h * dh * du)) / f) if geom == "S3" else 0.0
            B_T = B_rad + B_ang
            corr_h2P = float(np.sum(w * (h ** 2 - 1.0) * P_c)) / f
            R_T = 0.5 * ric_coeff * corr_h2P
            neg_M_T = (beta / f) * float(np.sum(w * cosp * h * dh * du))
            pol_err = abs((B_T + R_T + neg_M_T) - sig_HF)
            log(lines, f"  {beta:6.1f} | {f:9.5f} | {sig_HF:+10.6f} | {beta*sig_HF:+9.5f} | {B_T:+10.5f} | "
                       f"{R_T:+10.5f} | {neg_M_T:+10.5f} | {pol_err:8.1e} | {corr_h2P:+12.6f}")
    log(lines, "")



def run_high_beta_4d_job(args):
    theory, L, beta, n_therm, n_meas, n_skip, n_rep, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)
    is_su2 = (theory == "SU(2)")

    if is_su2:
        cfg = np.zeros((L, L, L, L, 4, 4)); cfg[..., 0] = 1.0
        for _ in range(n_therm): lss.su2_heatbath_sweep(cfg, beta, rng)
    else:
        cfg = np.zeros((L, L, L, L, 4)) if beta >= 1.5 else rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
        eps_mc = min(math.pi, 1.5 / math.sqrt(max(beta, 0.25)))
        for _ in range(n_therm): lss.u1_metropolis_sweep(cfg, beta, eps_mc, rng)

    cfgs = []
    for _ in range(n_meas):
        for _ in range(n_skip):
            if is_su2: lss.su2_heatbath_sweep(cfg, beta, rng)
            else: lss.u1_metropolis_sweep(cfg, beta, eps_mc, rng)
        cfgs.append(cfg.copy())
    U = np.stack(cfgs, axis=0)
    plaq_fn = lss.su2_plaq_batch if is_su2 else lss.u1_plaq_batch

    P0, gP0 = plaq_fn(U)
    vp, gp = lss.poly2_batch(U, is_su2)
    w1, gw1 = lss.wf_smear_batch_val_grad(U, 0.15, 6, is_su2)
    w2, gw2 = lss.wf_smear_batch_val_grad(U, 0.50, 16, is_su2)
    Vmat = np.stack([P0, vp, w1, w2], axis=1)
    Glist = [gP0, gp, gw1, gw2]
    Gflat = np.stack([g.reshape(n_meas, -1) for g in Glist], axis=1)
    K_mat = np.einsum('bid,bjd->ij', Gflat, Gflat) / n_meas
    Vc = Vmat - Vmat.mean(axis=0, keepdims=True)
    M_mat = (Vc.T @ Vc) / n_meas
    stds = np.sqrt(np.maximum(np.diag(M_mat), 1e-18))
    Kn = 0.5 * (K_mat / np.outer(stds, stds) + (K_mat / np.outer(stds, stds)).T)
    Mn = 0.5 * (M_mat / np.outer(stds, stds) + (M_mat / np.outer(stds, stds)).T)
    mev, mvc = eigh(Mn); keep = mev > 1e-4 * np.max(mev)
    W = mvc[:, keep] / np.sqrt(mev[keep])[None, :]
    _, fvc = eigh(0.5 * (W.T @ Kn @ W + (W.T @ Kn @ W).T))
    c_var = (W @ fvc[:, 0]) / stds
    h_vals = Vc @ c_var; hs = math.sqrt(float(np.mean(h_vals ** 2)))
    c_var /= hs; h_vals /= hs
    gh = sum(c_var[j] * Glist[j] for j in range(4))
    g2_h = np.sum(gh ** 2, axis=tuple(range(1, gh.ndim)))
    f_gap = float(np.mean(g2_h))
    M4 = float(np.mean(h_vals ** 4))
    A_mode = f_gap * (h_vals ** 2) - g2_h
    P_c = P0 - P0.mean()
    plaq_avg = float(P0.mean()) / (6.0 * (L ** 4))
    sig_HF = float(np.mean(A_mode * P_c)) / (2.0 * f_gap)
    sig_HF_se = float(np.std(A_mode * P_c) / math.sqrt(n_meas)) / (2.0 * f_gap)

    dtau = 0.025
    dtL = dtau / beta
    tau_marks = [0.10, 0.25, 0.50, 1.00, 2.00]
    max_s = int(round(max(tau_marks) / dtau))
    idxs = [int(round(tm / dtau)) for tm in tau_marks]
    sq2 = math.sqrt(2.0 * dtL)

    if is_su2:
        amax = np.max(np.linalg.norm(gh, axis=-1), axis=(1, 2, 3, 4, 5))
        eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None, None]
        eh_s = eh[:, 0, 0, 0, 0, 0, 0]
    else:
        amax = np.max(np.abs(gh), axis=(1, 2, 3, 4, 5))
        eh = (1e-3 / np.maximum(amax, 1e-15))[:, None, None, None, None, None]
        eh_s = eh[:, 0, 0, 0, 0, 0]

    PL = np.zeros((len(tau_marks), n_meas))
    hess_acc = np.zeros((max_s + 1, n_meas))
    for _ in range(n_rep):
        uL = U.copy()
        if is_su2:
            up = lss.qmul(U, lss.qexp_im(eh * gh)); um = lss.qmul(U, lss.qexp_im(-eh * gh))
        else:
            up = U + eh * gh; um = U - eh * gh
        pc, gL = plaq_fn(uL); pp, gp = plaq_fn(up); pm, gm = plaq_fn(um)
        hess_acc[0] += (pp - 2.0 * pc + pm) / (eh_s ** 2)
        for st in range(1, max_s + 1):
            xi = rng.standard_normal(gh.shape)
            if is_su2:
                uL = lss.qmul(uL, lss.qexp_im(dtL * beta * gL + sq2 * xi))
                uL /= np.linalg.norm(uL, axis=-1, keepdims=True)
                up = lss.qmul(up, lss.qexp_im(dtL * beta * gp + sq2 * xi))
                up /= np.linalg.norm(up, axis=-1, keepdims=True)
                um = lss.qmul(um, lss.qexp_im(dtL * beta * gm + sq2 * xi))
                um /= np.linalg.norm(um, axis=-1, keepdims=True)
            else:
                uL = uL + dtL * beta * gL + sq2 * xi
                up = up + dtL * beta * gp + sq2 * xi
                um = um + dtL * beta * gm + sq2 * xi
            pc, gL = plaq_fn(uL); pp, gp = plaq_fn(up); pm, gm = plaq_fn(um)
            hess_acc[st] += (pp - 2.0 * pc + pm) / (eh_s ** 2)
            if st in idxs:
                PL[idxs.index(st)] += pc
    PL /= n_rep; hess_acc /= n_rep

    ric_half = 1.0 if is_su2 else 0.0
    crn_vals, crn_ses, crn_maxs, ric_vals = [], [], [], []
    for j, tm in enumerate(tau_marks):
        si = idxs[j]
        hi = dtL * (0.5 * hess_acc[0] + np.sum(hess_acc[1:si], axis=0) + 0.5 * hess_acc[si]) / f_gap
        crn_vals.append(float(np.mean(hi)))
        crn_ses.append(float(np.std(hi) / math.sqrt(n_meas)))
        crn_maxs.append(float(np.max(np.abs(hi))))
        dL = (P0 - PL[j]) - np.mean(P0 - PL[j])
        ric_vals.append(ric_half * float(np.mean((h_vals ** 2 - 1.0) * dL)) / f_gap)

    out = [
        f"  4D {theory:<5} L={L}^4 beta={beta:5.2f} ({time.time()-t0:5.1f}s) | <P>/6V={plaq_avg:.4f} | "
        f"f={f_gap:6.3f} (f/b={f_gap/beta:.3f}) | M4={M4:4.2f} | sig_HF={sig_HF:+6.3f}+/-{sig_HF_se:5.3f}",
        "    tau=b*t: " + " | ".join(f"{tm:12.2f}" for tm in tau_marks),
        "    CRN H  : " + " | ".join(f"{v:+5.3f}+/-{e:4.3f}" for v, e in zip(crn_vals, crn_ses)) +
        f"  (max={crn_maxs[-1]:.2f}, b*H(2)={beta*crn_vals[-1]:+.3f})",
        "    Ric(cA): " + " | ".join(f"{r:+12.3f}" for r in ric_vals),
    ]
    return (theory, beta), out


def main():
    part = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else "all"
    append = ("--append" in sys.argv)
    t0 = time.time()
    lines: list[str] = []
    if part in ("all", "sec1", "su2", "su2_a"):
        section1_polarized_bochner_to_infinity(lines)
        log(lines, "=" * 106)
        log(lines, "SECTION 2: 4D SU(2) vs 4D U(1) WEAK-COUPLING PUSH TOWARDS beta -> infinity (L=4^4, tau = beta * t)")
        log(lines, f"  Adaptive step dt = 0.025/beta (stable for ALL beta -> inf); SU(2) AF ceiling = {SIG_CRIT_SU2:.4f}; free = -0.5/beta")
        log(lines, "=" * 106)
    su2_a = [
        ("SU(2)", 4, 2.20, 40, 28, 2, 2, 501),
        ("SU(2)", 4, 2.60, 40, 28, 2, 2, 502),
        ("SU(2)", 4, 3.00, 40, 28, 2, 2, 503),
    ]
    su2_b = [
        ("SU(2)", 4, 4.00, 40, 28, 2, 2, 504),
        ("SU(2)", 4, 6.00, 40, 28, 2, 2, 505),
        ("SU(2)", 4, 10.0, 40, 28, 2, 2, 506),
    ]
    u1_jobs = [
        ("U(1)",  4, 1.01, 50, 32, 3, 2, 601),
        ("U(1)",  4, 1.25, 50, 32, 3, 2, 602),
        ("U(1)",  4, 2.50, 50, 32, 3, 2, 603),
        ("U(1)",  4, 6.00, 50, 32, 3, 2, 604),
        ("U(1)",  4, 10.0, 50, 32, 3, 2, 605),
    ]
    job_map = {"su2_a": su2_a, "su2_b": su2_b, "su2": su2_a + su2_b, "u1": u1_jobs, "sec1": []}
    jobs = job_map.get(part, su2_a + su2_b + u1_jobs)
    if jobs:
        res = {}
        with ProcessPoolExecutor(max_workers=2) as ex:
            for fut in as_completed([ex.submit(run_high_beta_4d_job, jb) for jb in jobs]):
                k, blk = fut.result()
                res[k] = blk
                for ln in blk:
                    print(ln, flush=True)
        for jb in jobs:
            lines.extend(res[(jb[0], jb[2])])

    log(lines, f"\nCompleted beta -> infinity probe (part={part}) in {time.time() - t0:.1f}s.")
    mode = "a" if append else "w"
    with OUT_PATH.open(mode) as fh:
        fh.write("\n".join(lines) + "\n")
    print(f"Saved report part={part} ({'append' if append else 'overwrite'}) to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
