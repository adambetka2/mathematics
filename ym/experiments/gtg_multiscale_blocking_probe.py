#!/usr/bin/env -S uv run python
"""
Multi-Scale Blocking Probe for Gauge Tensor Geometry (GTG) on Real 3D & 4D Wilson Lattices.

Measures exact surface-ordered R x R x R blocked-cube Bianchi holonomies
  F_{z0} F_{y1} F_{x0} F_{z1} F_{y0} F_{x1} = I_N   (exact non-Abelian Stokes identity!)
on thermalized Wilson lattice gauge configurations across U(1), SU(2), SU(3), and SU(4):

  1. Exact verification of the 6-face non-Abelian Bianchi identity at every scale R = 1, 2, 3
     (machine precision < 1e-13).
  2. Blocked face defect D(R, beta) = E[1 - (1/N) Re Tr(F_a)] (tracks running coupling g_eff^2(R)).
  3. Blocked non-Abelian color noncommutation C(R, beta) = E[1 - (1/N) Re Tr(F_a F_b F_a^dag F_b^dag)]
     (strictly 0 for U(1) at all R, beta; strictly positive for SU(N)!).
  4. Renormalization-invariant GTG non-Abelian rigidity ratio:
       R_GTG(R, beta) := C(R, beta) / D(R, beta)^2
     compared against the exact Gaussian non-Abelian benchmark 4 N^2 / (N^2 - 1)
     (SU(2): 5.333, SU(3): 4.500, SU(4): 4.267, U(1): 0.000) and Haar IR limit 1 - 1/N^2!
  5. Blocked closed-cube Bianchi anti-correlation rho_B(R, beta) = E[Re Tr(F_a F_b^dag)/N - w_a w_b] / D(R, beta)
     comparing non-Abelian SU(N) vs Abelian U(1) across scales R = 1 -> 2 -> 3!
"""

import math
import numpy as np

rng = np.random.default_rng(20261219)


def project_su_n(M):
    """Project batch of N x N complex matrices onto SU(N) via polar/QR."""
    q, r = np.linalg.qr(M)
    diag = np.diagonal(r, axis1=-2, axis2=-1)
    ph = diag / np.where(np.abs(diag) > 1e-15, np.abs(diag), 1.0)
    q = q * ph[..., None, :]
    det = np.linalg.det(q)
    n = M.shape[-1]
    return q / (det[..., None, None] ** (1.0 / n))


def random_small_su_n(n, shape, eps):
    """Generate batch of small SU(N) proposals exp(i eps H) with traceless Hermitian H."""
    a = rng.standard_normal(shape + (n, n)) + 1j * rng.standard_normal(shape + (n, n))
    h = 0.5 * (a + np.swapaxes(a.conj(), -1, -2))
    tr = np.trace(h, axis1=-2, axis2=-1) / n
    h = h - tr[..., None, None] * np.eye(n, dtype=complex)
    # Use Cayley/expm-like 2nd order + QR projection (symmetric proposal: H and -H equally likely!)
    m = np.eye(n, dtype=complex) + 1j * eps * h - 0.5 * (eps ** 2) * (h @ h)
    return project_su_n(m)


def metropolis_sweep_nd(U, beta, eps, n_hits=3, is_u1=False):
    """
    Vectorized checkerboard Metropolis sweep on an arbitrary d-dimensional periodic lattice.
    U has shape (L, ..., L, d, N, N) for SU(N) or (L, ..., L, d) real angles for U(1).
    Action: S = beta * sum_plaq (1/N) Re Tr(U_p) [so Boltzmann weight exp(+beta * sum (1/N) Re Tr)].
    """
    d = U.shape[-3] if not is_u1 else U.shape[-1]
    L = U.shape[0]
    coords = np.indices((L,) * d)
    parity = np.sum(coords, axis=0) % 2

    if is_u1:
        acc_tot = 0
        prop_tot = 0
        for mu in range(d):
            for par in (0, 1):
                mask = (parity == par)
                # Compute staple sum exp(i theta) for link (x, mu)
                staple = np.zeros((L,) * d, dtype=complex)
                for nu in range(d):
                    if nu == mu:
                        continue
                    # Forward plaquette: U_nu(x+mu) * U_mu^*(x+nu) * U_nu^*(x)
                    t_fwd = np.roll(U[..., nu], -1, axis=mu) - np.roll(U[..., mu], -1, axis=nu) - U[..., nu]
                    # Backward plaquette: U_nu^*(x+mu-nu) * U_mu^*(x-nu) * U_nu(x-nu)
                    t_bwd = (
                        -np.roll(np.roll(U[..., nu], -1, axis=mu), 1, axis=nu)
                        - np.roll(U[..., mu], 1, axis=nu)
                        + np.roll(U[..., nu], 1, axis=nu)
                    )
                    staple += np.exp(1j * t_fwd) + np.exp(1j * t_bwd)
                cur = U[..., mu]
                for _ in range(n_hits):
                    prop = cur + rng.uniform(-eps, eps, size=cur.shape)
                    dS = beta * (np.real(np.exp(1j * prop) * staple) - np.real(np.exp(1j * cur) * staple))
                    acc = mask & ((dS >= 0) | (rng.random(cur.shape) < np.exp(np.minimum(dS, 0.0))))
                    acc_tot += int(np.sum(acc))
                    prop_tot += int(np.sum(mask))
                    cur = np.where(acc, prop, cur)
                U[..., mu] = (cur + np.pi) % (2 * np.pi) - np.pi
        return U, acc_tot / max(prop_tot, 1)

    acc_tot = 0
    prop_tot = 0
    n = U.shape[-1]
    for mu in range(d):
        for par in (0, 1):
            mask = (parity == par)
            # Staple S such that link contribution to action is (beta/N) Re Tr(U_mu * S)
            staple = np.zeros((L,) * d + (n, n), dtype=complex)
            for nu in range(d):
                if nu == mu:
                    continue
                U_nu_xpmu = np.roll(U[..., nu, :, :], -1, axis=mu)
                U_mu_xpnu_d = np.swapaxes(np.roll(U[..., mu, :, :], -1, axis=nu).conj(), -1, -2)
                U_nu_x_d = np.swapaxes(U[..., nu, :, :].conj(), -1, -2)
                staple += U_nu_xpmu @ U_mu_xpnu_d @ U_nu_x_d

                U_nu_xpmumnu_d = np.swapaxes(np.roll(np.roll(U[..., nu, :, :], -1, axis=mu), 1, axis=nu).conj(), -1, -2)
                U_mu_xmnu_d = np.swapaxes(np.roll(U[..., mu, :, :], 1, axis=nu).conj(), -1, -2)
                U_nu_xmnu = np.roll(U[..., nu, :, :], 1, axis=nu)
                staple += U_nu_xpmumnu_d @ U_mu_xmnu_d @ U_nu_xmnu

            cur = U[..., mu, :, :]
            cur_tr = np.real(np.einsum("...ij,...ji->...", cur, staple)) / n
            for _ in range(n_hits):
                delta = random_small_su_n(n, (L,) * d, eps)
                prop = delta @ cur
                prop_tr = np.real(np.einsum("...ij,...ji->...", prop, staple)) / n
                dS = beta * (prop_tr - cur_tr)
                acc = mask & ((dS >= 0) | (rng.random((L,) * d) < np.exp(np.minimum(dS, 0.0))))
                acc_tot += int(np.sum(acc))
                prop_tot += int(np.sum(mask))
                cur = np.where(acc[..., None, None], prop, cur)
                cur_tr = np.where(acc, prop_tr, cur_tr)
            U[..., mu, :, :] = cur
    return project_su_n(U), acc_tot / max(prop_tot, 1)


def blocked_line(U, mu, R, is_u1=False):
    """Ordered product of R links along axis mu starting at every site x."""
    if is_u1:
        res = U[..., mu].copy()
        for step in range(1, R):
            res = res + np.roll(U[..., mu], -step, axis=mu)
        return res
    res = U[..., mu, :, :].copy()
    for step in range(1, R):
        res = res @ np.roll(U[..., mu, :, :], -step, axis=mu)
    return res


def measure_blocked_cubes(U, R, axes=(0, 1, 2), is_u1=False):
    """
    Compute the 6 exact surface-ordered blocked R x R face holonomies of every R x R x R cube
    along the chosen 3 spatial axes (ax, ay, az), all parallel-transported to corner (0,0,0),
    satisfying the EXACT non-Abelian Bianchi identity:
      F_z0 * F_y1 * F_x0 * F_z1 * F_y0 * F_x1 == I_N.
    """
    ax, ay, az = axes
    Lx = blocked_line(U, ax, R, is_u1)
    Ly = blocked_line(U, ay, R, is_u1)
    Lz = blocked_line(U, az, R, is_u1)

    if is_u1:
        X00 = Lx
        X10 = np.roll(Lx, -R, axis=ay)
        X01 = np.roll(Lx, -R, axis=az)
        X11 = np.roll(X10, -R, axis=az)

        Y00 = Ly
        Y10 = np.roll(Ly, -R, axis=ax)
        Y01 = np.roll(Ly, -R, axis=az)
        Y11 = np.roll(Y10, -R, axis=az)

        Z00 = Lz
        Z10 = np.roll(Lz, -R, axis=ax)
        Z01 = np.roll(Lz, -R, axis=ay)
        Z11 = np.roll(Z10, -R, axis=ay)

        Fz0 = X00 + Y10 - X10 - Y00
        Fy0 = Z00 + X01 - Z10 - X00
        Fx0 = Y00 + Z01 - Y01 - Z00
        Fx1 = Z10 + Y11 - Z11 - Y10
        Fz1 = Y01 + X11 - Y11 - X01
        Fy1 = X10 + Z11 - X11 - Z01

        bianchi_err = float(np.max(np.abs(np.exp(1j * (Fz0 + Fy1 + Fx0 + Fz1 + Fy0 + Fx1)) - 1.0)))
        faces = [Fz0, Fy1, Fx0, Fz1, Fy0, Fx1]
        D = float(np.mean([1.0 - np.cos(f) for f in faces]))
        C = 0.0  # Abelian: exact zero commutator!
        # Compute blocked face anti-correlation: E[cos(f_a - f_b) - cos(f_a) cos(f_b)] = E[sin(f_a) sin(f_b)]
        ori_corr = []
        for i in range(6):
            for j in range(i + 1, 6):
                ori_corr.append(np.mean(np.cos(faces[i] - faces[j]) - np.cos(faces[i]) * np.cos(faces[j])))
        rho_B = float(np.mean(ori_corr)) / max(D, 1e-15)
        return bianchi_err, D, C, 0.0, rho_B

    def dag(A):
        return np.swapaxes(A.conj(), -1, -2)

    X00 = Lx
    X10 = np.roll(Lx, -R, axis=ay)
    X01 = np.roll(Lx, -R, axis=az)
    X11 = np.roll(X10, -R, axis=az)

    Y00 = Ly
    Y10 = np.roll(Ly, -R, axis=ax)
    Y01 = np.roll(Ly, -R, axis=az)
    Y11 = np.roll(Y10, -R, axis=az)

    Z00 = Lz
    Z10 = np.roll(Lz, -R, axis=ax)
    Z01 = np.roll(Lz, -R, axis=ay)
    Z11 = np.roll(Z10, -R, axis=ay)

    Fz0 = X00 @ Y10 @ dag(X10) @ dag(Y00)
    Fy0 = Z00 @ X01 @ dag(Z10) @ dag(X00)
    Fx0 = Y00 @ Z01 @ dag(Y01) @ dag(Z00)
    Fx1 = X00 @ (Z10 @ Y11 @ dag(Z11) @ dag(Y10)) @ dag(X00)
    Fz1 = Z00 @ (Y01 @ X11 @ dag(Y11) @ dag(X01)) @ dag(Z00)
    Fy1 = Y00 @ (X10 @ Z11 @ dag(X11) @ dag(Z01)) @ dag(Y00)

    prod = Fz0 @ Fy1 @ Fx0 @ Fz1 @ Fy0 @ Fx1
    n = U.shape[-1]
    bianchi_err = float(np.max(np.linalg.norm(prod - np.eye(n, dtype=complex), axis=(-2, -1))))

    faces = [Fz0, Fy1, Fx0, Fz1, Fy0, Fx1]
    ws = [np.real(np.trace(f, axis1=-2, axis2=-1)) / n for f in faces]
    D = float(np.mean([1.0 - w for w in ws]))

    comms = []
    ori_corr = []
    for i in range(6):
        for j in range(i + 1, 6):
            # Non-Abelian commutator: 1 - (1/N) Re Tr(F_i F_j F_i^dag F_j^dag)
            comm_mat = faces[i] @ faces[j] @ dag(faces[i]) @ dag(faces[j])
            comms.append(np.mean(1.0 - np.real(np.trace(comm_mat, axis1=-2, axis2=-1)) / n))
            # Relative orientation correlation: Re Tr(F_i F_j^dag)/N - w_i w_j
            rel_tr = np.real(np.trace(faces[i] @ dag(faces[j]), axis1=-2, axis2=-1)) / n
            ori_corr.append(np.mean(rel_tr - ws[i] * ws[j]))

    C = float(np.mean(comms))
    R_gtg = C / (D * D) if D > 1e-12 else 0.0
    rho_B = float(np.mean(ori_corr)) / max(D, 1e-15)
    return bianchi_err, D, C, R_gtg, rho_B


def run_suite(dim, L, R_list, configs, n_therm=40, n_meas=25, n_skip=3):
    print("=" * 102)
    print(f"MULTI-SCALE BLOCKED-CUBE GTG PROBE ON REAL {dim}D WILSON LATTICE (L={L}^{dim}, R={R_list})")
    print("=" * 102)
    print("  Exact 6-face Bianchi product: F_z0 F_y1 F_x0 F_z1 F_y0 F_x1 = I_N (machine precision at every R!)")
    print("  D(R)    = blocked R x R face defect E[1 - Re Tr(F_a)/N]")
    print("  C(R)    = blocked 6-face non-Abelian commutator E[1 - Re Tr(F_a F_b F_a^dag F_b^dag)/N]")
    print("  R_GTG   = C(R) / D(R)^2  [Gaussian SU(N): 4N^2/(N^2-1); Haar IR: 1-1/N^2; U(1): 0 IDENTICALLY]")
    print("  rho_B   = E[Re Tr(F_a F_b^dag)/N - w_a w_b] / D(R)  (Bianchi closed-cube orientation anti-correlation)")
    print()
    print(f"  {'Group':>6s} | {'beta':>5s} | {'R':>2s} | {'BianchiErr':>10s} | {'D(R)':>8s} | {'C(R)':>9s} | {'R_GTG':>8s} | {'GaussRef':>8s} | {'rho_B':>9s}")
    print("  " + "-" * 94)

    for grp, n, is_u1, beta, eps in configs:
        if is_u1:
            U = np.zeros((L,) * dim + (dim,), dtype=float)
        else:
            U = np.broadcast_to(np.eye(n, dtype=complex), (L,) * dim + (dim, n, n)).copy()

        # Thermalize with automatic step-size tuning to ~50% acceptance (fixed after burn-in!)
        cur_eps = eps
        for sw in range(n_therm):
            U, acc = metropolis_sweep_nd(U, beta, cur_eps, n_hits=3, is_u1=is_u1)
            if sw < n_therm // 2:
                if acc < 0.38:
                    cur_eps *= 0.82
                elif acc > 0.62:
                    cur_eps = min(cur_eps * 1.18, np.pi if is_u1 else 1.5)

        gauss_ref = 0.0 if is_u1 else (4.0 * n * n) / (n * n - 1.0)
        stats = {R: [] for R in R_list}
        max_err = {R: 0.0 for R in R_list}
        acc_list = []

        for _ in range(n_meas):
            for _s in range(n_skip):
                U, acc = metropolis_sweep_nd(U, beta, cur_eps, n_hits=3, is_u1=is_u1)
                acc_list.append(acc)
            for R in R_list:
                err, D, C, R_gtg, rho_B = measure_blocked_cubes(U, R, axes=(0, 1, 2), is_u1=is_u1)
                max_err[R] = max(max_err[R], err)
                stats[R].append((D, C, R_gtg, rho_B))

        for R in R_list:
            arr = np.array(stats[R])
            Dm, Cm, _, rho_m = np.mean(arr, axis=0)
            Rm = Cm / (Dm * Dm) if Dm > 1e-12 else 0.0
            assert max_err[R] < 1e-12, f"Bianchi identity failed: {max_err[R]}"
            print(f"  {grp:>6s} | {beta:5.1f} | {R:2d} | {max_err[R]:10.2e} | {Dm:8.5f} | {Cm:9.6f} | {Rm:8.4f} | {gauss_ref:8.4f} | {rho_m:+9.5f}  (acc={np.mean(acc_list):.2f})")
        print()


if __name__ == "__main__":
    # 1. Real 3D Wilson lattice (L=6^3, blocking R = 1, 2, 3) at weak-to-intermediate coupling
    configs_3d = [
        ("U(1)",  1, True,   2.0, 0.9),
        ("U(1)",  1, True,   4.0, 0.6),
        ("SU(2)", 2, False,  4.0, 0.5),
        ("SU(2)", 2, False,  8.0, 0.35),
        ("SU(3)", 3, False,  9.0, 0.4),
        ("SU(3)", 3, False, 16.0, 0.28),
        ("SU(4)", 4, False, 16.0, 0.14),
        ("SU(4)", 4, False, 28.0, 0.10),
    ]
    run_suite(dim=3, L=6, R_list=[1, 2, 3], configs=configs_3d, n_therm=45, n_meas=22, n_skip=3)

    # 2. Real 4D Wilson lattice (L=4^4, blocking R = 1, 2 in 3D spatial cubes!)
    # Note: in our action S = beta * (1/N) Re Tr(U_p), standard lattice beta_std = beta!
    # Standard 4D weak-coupling scaling windows:
    #   U(1) Coulomb phase: beta > 1.01 (take beta = 2.0)
    #   SU(2) scaling: beta = 2.4, 5.0
    #   SU(3) scaling: beta = 6.0, 11.0
    #   SU(4) scaling: beta = 11.0, 20.0
    configs_4d = [
        ("U(1)",  1, True,   2.0, 0.7),
        ("SU(2)", 2, False,  2.4, 0.55),
        ("SU(2)", 2, False,  5.0, 0.35),
        ("SU(3)", 3, False,  6.0, 0.30),
        ("SU(3)", 3, False, 11.0, 0.22),
        ("SU(4)", 4, False, 11.0, 0.16),
        ("SU(4)", 4, False, 20.0, 0.10),
    ]
    run_suite(dim=4, L=4, R_list=[1, 2], configs=configs_4d, n_therm=35, n_meas=18, n_skip=2)
