#!/usr/bin/env python3

import cmath
import math
import pathlib
import numpy as np

OUT_PATH = pathlib.Path(__file__).resolve().parents[2] / "yang-mills" / "data" / "floquet_spectrum.txt"


def build_unit_cell_operators(k4, ape_steps=0, ape_alpha=0.0):
    def shift_up(s, mu):
        b = [(s >> (3 - d)) & 1 for d in range(4)]
        b[mu] ^= 1
        sp = (b[0] << 3) | (b[1] << 2) | (b[2] << 1) | b[3]
        return sp, cmath.exp(1j * k4[mu])

    def shift_dn(s, mu):
        b = [(s >> (3 - d)) & 1 for d in range(4)]
        b[mu] ^= 1
        sp = (b[0] << 3) | (b[1] << 2) | (b[2] << 1) | b[3]
        return sp, cmath.exp(-1j * k4[mu])

    d_curl = np.zeros((96, 64), dtype=np.complex128)
    p = 0
    for s in range(16):
        for mu in range(4):
            smu, ph_mu = shift_up(s, mu)
            for nu in range(mu + 1, 4):
                snu, ph_nu = shift_up(s, nu)
                d_curl[p, s * 4 + mu] += 1.0
                d_curl[p, smu * 4 + nu] += ph_mu
                d_curl[p, snu * 4 + mu] -= ph_nu
                d_curl[p, s * 4 + nu] -= 1.0
                p += 1

    D_star = np.zeros((16, 64), dtype=np.complex128)
    for s in range(16):
        for mu in range(4):
            sm, ph_m = shift_dn(s, mu)
            D_star[s, s * 4 + mu] += 1.0
            D_star[s, sm * 4 + mu] -= ph_m
    D_nc = D_star[1:, :]

    S_tot = np.eye(64, dtype=np.complex128)
    if ape_steps > 0 and ape_alpha > 0.0:
        S_one = np.zeros((64, 64), dtype=np.complex128)
        w0 = 1.0 - ape_alpha
        w1 = ape_alpha / 6.0
        for s in range(16):
            for mu in range(4):
                e = s * 4 + mu
                smu, ph_mu = shift_up(s, mu)
                S_one[e, e] += w0
                for nu in range(4):
                    if nu == mu:
                        continue
                    spn, ph_pnu = shift_up(s, nu)
                    smn, ph_mnu = shift_dn(s, nu)
                    smu_mn, ph_mnu2 = shift_dn(smu, nu)
                    S_one[e, s * 4 + nu] += w1
                    S_one[e, spn * 4 + mu] += w1 * ph_pnu
                    S_one[e, smu * 4 + nu] -= w1 * ph_mu
                    S_one[e, smn * 4 + nu] -= w1 * ph_mnu
                    S_one[e, smn * 4 + mu] += w1 * ph_mnu
                    S_one[e, smu_mn * 4 + nu] += w1 * ph_mu * ph_mnu2
        for _ in range(ape_steps):
            S_tot = S_one @ S_tot

    B_straight = np.zeros((4, 64), dtype=np.complex128)
    for mu in range(4):
        smu, ph_mu = shift_up(0, mu)
        B_straight[mu, 0 * 4 + mu] = 1.0
        B_straight[mu, smu * 4 + mu] = ph_mu
    B_k = B_straight @ S_tot

    return d_curl, D_star, D_nc, B_k


def main():
    lines = []
    def log(s=""):
        print(s, flush=True)
        lines.append(s)

    log("=" * 110)
    log("EXACT 4D INFINITE-VOLUME FLOQUET-BLOCH UV SPECTRUM (beta -> infinity, L -> infinity EXACT!)")
    log("=" * 110)

    grid_1d = [0.0, 1e-4, 0.15, 0.35, 0.65, 1.05, math.pi / 2]
    k_pts = []
    rng = np.random.default_rng(12345)
    for a in grid_1d:
        k_pts.append((a, 0.0, 0.0, 0.0))
        k_pts.append((a, a, 0.0, 0.0))
        k_pts.append((a, a, a, 0.0))
        k_pts.append((a, a, a, a))
    for _ in range(300):
        k_pts.append(tuple(rng.uniform(-math.pi / 2, math.pi / 2, size=4)))

    log("\n--- PART 1: EXACT INFINITE-VOLUME HARD-BLOCKING JACOBIAN theta_hard(B) AT beta = inf (U = 1) ---")
    log(f"  {'Kernel':>14s} | {'lam_min(BB*)':>13s} {'lam_max(BB*)':>13s} | {'EXACT theta_max (L->inf)':>24s}")
    log("  " + "-" * 74)
    for name, stp, alp in [("Straight(0)", 0, 0.0), ("APE1(0.25)", 1, 0.25), ("APE1(0.45)", 1, 0.45),
                           ("APE2(0.25)", 2, 0.25), ("APE2(0.28)", 2, 0.28), ("APE2(0.30)", 2, 0.30),
                           ("APE2(0.32)", 2, 0.32), ("APE2(0.35)", 2, 0.35)]:
        lmin_all, lmax_all = 1e9, 0.0
        for k4 in k_pts:
            _, _, _, Bk = build_unit_cell_operators(k4, stp, alp)
            ev = np.linalg.eigvalsh(Bk @ Bk.conj().T)
            lmin_all = min(lmin_all, float(ev[0]))
            lmax_all = max(lmax_all, float(ev[-1]))
        log(f"  {name:>14s} | {lmin_all:13.6f} {lmax_all:13.6f} | {1.0/lmin_all:24.6f}")

    log("\n--- PART 2: EXACT INFINITE-VOLUME CONDITIONAL HESSIAN FLOOR c_0(lam) & SOFT DIRICHLET theta_soft(lam) ---")
    log("  c_0(lam) = inf_k lam_min( d^* d + D_nc^* D_nc + lam * B^* B )  [Hess(-S_cond) >= c_0(lam) * beta!]")
    log("  theta_soft_full(lam) = sup_k || lam * B * (d^* d + lam * B^* B)^{-1} ||_{op, gauge-inv}^2")
    log("  (Note: on gauge-invariant F, grad F is orthogonal to ALL 16 gauge modes ker(d^*d) = Im(D)!)")
    log("")
    for kname, stp, alp in [("Straight 2-link", 0, 0.0), ("APE1(0.35)", 1, 0.35), ("APE2(0.30)", 2, 0.30)]:
        log(f"  === Kernel: {kname} ===")
        log(f"  {'lam':>6s} | {'c_0(lam) [Hess floor]':>22s} {'c_0_hor(lam)':>14s} | "
            f"{'theta_soft(k->0)':>17s} {'theta_soft(MAX BZ)':>19s} {'theta_soft_unres':>17s}")
        log("  " + "-" * 102)
        for lam in [0.25, 0.50, 1.00, 2.00, 3.00, 5.00, 8.00, 15.0]:
            c0_min = 1e9
            c0_hor_min = 1e9
            th_k0 = 0.0
            th_max_gi = 0.0
            th_max_un = 0.0
            for idx_k, k4 in enumerate(k_pts):
                d_c, D_st, D_nc, Bk = build_unit_cell_operators(k4, stp, alp)
                H_curl = d_c.conj().T @ d_c
                H_pin  = lam * (Bk.conj().T @ Bk)
                H_gfix = D_nc.conj().T @ D_nc
                H_tot  = H_curl + H_gfix + H_pin

                ev_tot = np.linalg.eigvalsh(H_tot)
                c0_min = min(c0_min, float(ev_tot[0]))

                _, s_nc, vh_nc = np.linalg.svd(D_nc, full_matrices=True)
                rank_nc = int(np.sum(s_nc > 1e-10))
                Q_hor = vh_nc[rank_nc:, :].conj().T
                H_hor = Q_hor.conj().T @ (H_curl + H_pin) @ Q_hor
                ev_hor = np.linalg.eigvalsh(H_hor)
                c0_hor_min = min(c0_hor_min, float(ev_hor[0]))

                _, s_st, vh_st = np.linalg.svd(D_st, full_matrices=True)
                rank_st = int(np.sum(s_st > 1e-10))
                Q_gi = vh_st[rank_st:, :].conj().T

                invH_Q = np.linalg.solve(H_hor, Q_hor.conj().T @ Q_gi)
                T_gi = lam * (Bk @ Q_hor @ invH_Q)
                smax_gi = float(np.linalg.svd(T_gi, compute_uv=False)[0]) ** 2
                invH_all = np.linalg.inv(H_hor)
                T_un = lam * (Bk @ Q_hor @ invH_all)
                smax_un = float(np.linalg.svd(T_un, compute_uv=False)[0]) ** 2

                if idx_k == 0:
                    th_k0 = smax_gi
                th_max_gi = max(th_max_gi, smax_gi)
                th_max_un = max(th_max_un, smax_un)
            log(f"  {lam:6.2f} | {c0_min:22.6f} {c0_hor_min:14.6f} | "
                f"{th_k0:17.6f} {th_max_gi:19.6f} {th_max_un:17.6f}")
        log("")

    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
