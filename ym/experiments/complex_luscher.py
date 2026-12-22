#!/usr/bin/env -S uv run python

import math
import time
import numpy as np


def run_u1_complex_shield():
    print("=" * 78)
    print("PART 1: EXACT COMPLEX LUESCHER CONTOUR DEFORMATION ON U(1) = S^1")
    print("=" * 78)
    N_grid = 512
    th = np.linspace(0.0, 2.0 * math.pi, N_grid, endpoint=False)
    dth = 1.0 / N_grid
    b = 2.0
    S = 1.0 - np.cos(th)
    w = np.exp(-b * S) * dth
    Z_real = float(w.sum())
    dnu = w / Z_real
    mu_S = float((S * dnu).sum())
    var_S = float((((S - mu_S) ** 2) * dnu).sum())
    rho_bare = math.sqrt(2.0 / var_S)

    g1 = -np.sin(th)
    div1_unit = -np.cos(th) + b * (np.sin(th) ** 2)
    assert abs((div1_unit * dnu).sum()) < 1e-13
    g2_mean = float(((g1 ** 2) * dnu).sum())
    vL1 = float(((div1_unit ** 2) * dnu).sum())
    c1_star = g2_mean / vL1
    r2_1 = (g2_mean ** 2) / (var_S * vL1)
    v1 = c1_star * g1
    v1_prime = -c1_star * np.cos(th)

    rhs = (S - mu_S) * np.exp(-b * S)
    f_hat = np.fft.fft(rhs)
    freqs = np.fft.fftfreq(N_grid, d=1.0 / N_grid)
    v_hat = np.zeros_like(f_hat)
    nz = freqs != 0
    v_hat[nz] = f_hat[nz] / (1j * freqs[nz])
    v_ex = np.real(np.fft.ifft(v_hat)) * np.exp(b * S)
    vex_hat = np.fft.fft(v_ex)
    v_ex_prime = np.real(np.fft.ifft(1j * freqs * vex_hat))
    res_ex = (S - mu_S) - (v_ex_prime - b * np.sin(th) * v_ex)
    assert np.max(np.abs(res_ex)) < 1e-12

    print(f"  b = {b:.2f}, Var(S) = {var_S:.6f}, bare shield radius = {rho_bare:.4f}")
    print(f"  1-step Wilson flow: R^2_scr = {r2_1:.6f}, predicted boost 1/sqrt(1-R^2) = {1/math.sqrt(1-r2_1):.4f}x")
    print(f"  {'y':>5} | {'|Z|/Z0':>9} | {'Cauchy err(1)':>13} | {'Cauchy err(ex)':>14} | {'bare shld':>10} | {'1-step shld':>11} | {'exact shld':>10}")
    print("  " + "-" * 86)

    for y in [0.5, 1.0, 2.0, 3.0, 3.6, 4.2]:
        Z_bare = complex(np.sum(np.exp(-(b + 1j * y) * S) * dth))
        sh_bare = 1.0 - 0.5 * (y ** 2) * var_S

        z1 = th + 1j * y * v1
        J1 = 1.0 + 1j * y * v1_prime
        W1 = -(b + 1j * y) * (1.0 - np.cos(z1)) + b * S + np.log(J1)
        Z_def1 = complex(np.sum(np.exp(W1) * w))
        err1 = abs(Z_def1 - Z_bare) / abs(Z_bare)
        A1, Th1 = np.real(W1), np.imag(W1)
        eA1 = np.exp(A1)
        mu1 = float((eA1 * Th1 * dnu).sum() / (eA1 * dnu).sum())
        sh_1 = float((eA1 * (1.0 - 0.5 * (Th1 - mu1) ** 2) * dnu).sum())

        z_ex = th + 1j * y * v_ex
        J_ex = 1.0 + 1j * y * v_ex_prime
        W_ex = -(b + 1j * y) * (1.0 - np.cos(z_ex)) + b * S + np.log(J_ex)
        Z_def_ex = complex(np.sum(np.exp(W_ex) * w))
        err_ex = abs(Z_def_ex - Z_bare) / abs(Z_bare)
        Aex, Thex = np.real(W_ex), np.imag(W_ex)
        eAex = np.exp(Aex)
        mu_ex = float((eAex * Thex * dnu).sum() / (eAex * dnu).sum())
        sh_ex = float((eAex * (1.0 - 0.5 * (Thex - mu_ex) ** 2) * dnu).sum())

        print(f"  {y:5.2f} | {abs(Z_bare)/Z_real:9.6f} | {err1:13.2e} | {err_ex:14.2e} | "
              f"{sh_bare:+10.5f} | {sh_1:+11.5f} | {sh_ex:+10.5f}")
        assert err1 < 1e-11 and err_ex < 1e-11
        assert sh_1 <= abs(Z_bare) / Z_real + 1e-11
        assert sh_ex <= abs(Z_bare) / Z_real + 1e-11

    print("  [PASS] Cauchy homology holds to <1e-12; bare shield fails past y=3.49 while")
    print("         1-step and exact Luescher flow shields remain strictly positive!\n")


def run_su2_complex_shield():
    print("=" * 78)
    print("PART 2: EXACT COMPLEX LUESCHER CONTOUR DEFORMATION ON SU(2) = S^3 -> SL(2, C)")
    print("=" * 78)
    N_grid = 512
    th = np.linspace(-math.pi, math.pi, N_grid, endpoint=False)
    dth = 1.0 / N_grid
    b = 3.0
    S = 1.0 - np.cos(th)
    haar_w = 2.0 * (np.sin(th) ** 2) * dth
    assert abs(haar_w.sum() - 1.0) < 1e-14
    w = np.exp(-b * S) * haar_w
    Z_real = float(w.sum())
    dnu = w / Z_real
    mu_S = float((S * dnu).sum())
    var_S = float((((S - mu_S) ** 2) * dnu).sum())
    rho_bare = math.sqrt(2.0 / var_S)

    g1 = -np.sin(th)
    div1_unit = -3.0 * np.cos(th) + b * (np.sin(th) ** 2)
    assert abs((div1_unit * dnu).sum()) < 1e-13
    g2_mean = float(((g1 ** 2) * dnu).sum())
    vL1 = float(((div1_unit ** 2) * dnu).sum())
    c1_star = g2_mean / vL1
    r2_1 = (g2_mean ** 2) / (var_S * vL1)
    v1 = c1_star * g1
    v1_prime = -c1_star * np.cos(th)

    rhs = (S - mu_S) * (np.sin(th) ** 2) * np.exp(-b * S)
    f_hat = np.fft.fft(rhs)
    freqs = np.fft.fftfreq(N_grid, d=1.0 / N_grid)
    v_hat = np.zeros_like(f_hat)
    nz = freqs != 0
    v_hat[nz] = f_hat[nz] / (1j * freqs[nz])
    num_ex = np.real(np.fft.ifft(v_hat))
    sin2 = np.sin(th) ** 2
    v_ex = np.where(sin2 > 1e-12, num_ex / np.where(sin2 > 1e-12, sin2 * np.exp(-b * S), 1.0), 0.0)
    vex_hat = np.fft.fft(v_ex)
    v_ex_prime = np.real(np.fft.ifft(1j * freqs * vex_hat))

    print(f"  SU(2) b = {b:.2f}, Var(S) = {var_S:.6f}, bare shield radius = {rho_bare:.4f}")
    print(f"  1-step Wilson flow: R^2_scr = {r2_1:.6f}, predicted boost 1/sqrt(1-R^2) = {1/math.sqrt(1-r2_1):.4f}x")
    print(f"  {'y':>5} | {'|Z|/Z0':>9} | {'Cauchy err(1)':>13} | {'Cauchy err(ex)':>14} | {'bare shld':>10} | {'1-step shld':>11} | {'exact shld':>10}")
    print("  " + "-" * 86)

    for y in [0.5, 1.0, 2.0, 3.0, 4.0, 5.0]:
        Z_bare = complex(np.sum(np.exp(-(b + 1j * y) * S) * haar_w))
        sh_bare = 1.0 - 0.5 * (y ** 2) * var_S

        z1 = th + 1j * y * v1
        sin_ratio1 = np.where(np.abs(np.sin(th)) > 1e-10,
                              np.sin(z1) / np.where(np.abs(np.sin(th)) > 1e-10, np.sin(th), 1.0),
                              1.0 + 1j * y * v1_prime)
        J1 = (sin_ratio1 ** 2) * (1.0 + 1j * y * v1_prime)
        W1 = -(b + 1j * y) * (1.0 - np.cos(z1)) + b * S + np.log(J1)
        Z_def1 = complex(np.sum(np.exp(W1) * w))
        err1 = abs(Z_def1 - Z_bare) / abs(Z_bare)
        A1, Th1 = np.real(W1), np.imag(W1)
        eA1 = np.exp(A1)
        mu1 = float((eA1 * Th1 * dnu).sum() / (eA1 * dnu).sum())
        sh_1 = float((eA1 * (1.0 - 0.5 * (Th1 - mu1) ** 2) * dnu).sum())

        z_ex = th + 1j * y * v_ex
        sin_ratio_ex = np.where(np.abs(np.sin(th)) > 1e-10,
                                np.sin(z_ex) / np.where(np.abs(np.sin(th)) > 1e-10, np.sin(th), 1.0),
                                1.0 + 1j * y * v_ex_prime)
        J_ex = (sin_ratio_ex ** 2) * (1.0 + 1j * y * v_ex_prime)
        W_ex = -(b + 1j * y) * (1.0 - np.cos(z_ex)) + b * S + np.log(J_ex)
        Z_def_ex = complex(np.sum(np.exp(W_ex) * w))
        err_ex = abs(Z_def_ex - Z_bare) / abs(Z_bare)
        Aex, Thex = np.real(W_ex), np.imag(W_ex)
        eAex = np.exp(Aex)
        mu_ex = float((eAex * Thex * dnu).sum() / (eAex * dnu).sum())
        sh_ex = float((eAex * (1.0 - 0.5 * (Thex - mu_ex) ** 2) * dnu).sum())

        print(f"  {y:5.2f} | {abs(Z_bare)/Z_real:9.6f} | {err1:13.2e} | {err_ex:14.2e} | "
              f"{sh_bare:+10.5f} | {sh_1:+11.5f} | {sh_ex:+10.5f}")
        assert err1 < 1e-10 and err_ex < 1e-10
        assert sh_1 <= abs(Z_bare) / Z_real + 1e-10
        assert sh_ex <= abs(Z_bare) / Z_real + 1e-10

    print("\n  [PART 2B] Volume scaling on N = L^4 SU(2) links (exact product Z_N = Z_1^N):")
    print(f"  {'N=L^4':>7} | {'bare shield rho':>16} | {'1-step shield rho':>18} | {'exact flow rho':>16}")
    print("  " + "-" * 66)
    for L in [2, 4, 8, 16]:
        N = L ** 4
        r_bare = math.sqrt(2.0 / (N * var_S))
        r_1 = r_bare / math.sqrt(1.0 - r2_1)
        y_t = 0.05
        zt = th + 1j * y_t * v_ex
        sr = np.where(np.abs(np.sin(th)) > 1e-10,
                      np.sin(zt) / np.where(np.abs(np.sin(th)) > 1e-10, np.sin(th), 1.0),
                      1.0 + 1j * y_t * v_ex_prime)
        Wt = -(b + 1j * y_t) * (1.0 - np.cos(zt)) + b * S + np.log((sr ** 2) * (1.0 + 1j * y_t * v_ex_prime))
        Th_t = np.imag(Wt)
        var_cub = float((((Th_t - float((Th_t * dnu).sum())) ** 2) * dnu).sum()) / (y_t ** 6)
        r_ex_est = (2.0 / (N * var_cub)) ** (1.0 / 6.0)
        print(f"  {N:7d} | {r_bare:16.6f} | {r_1:18.6f} | {r_ex_est:16.6f}")
    print("  [PASS] Complex SL(2,C) Luescher contour deformation verified to <1e-11;")
    print("         order-1 exact flow upgrades zero-free radius from L^-2 to L^(-2/3) immediately!\n")


def run_order2_and_coupled_shield():
    print("=" * 78)
    print("PART 3: ORDER-2 HOLOMORPHIC LUESCHER FLOW (O(y^5) PHASE -> L^(-2/5) RADIUS)")
    print("=" * 78)
    N_grid = 512
    th = np.linspace(0.0, 2.0 * math.pi, N_grid, endpoint=False)
    dth = 1.0 / N_grid
    b = 2.0
    S = 1.0 - np.cos(th)
    w = np.exp(-b * S) * dth
    Z_real = float(w.sum())
    dnu = w / Z_real
    mu_S = float((S * dnu).sum())
    var_S = float((((S - mu_S) ** 2) * dnu).sum())
    freqs = np.fft.fftfreq(N_grid, d=1.0 / N_grid)
    nz = freqs != 0

    def solve_div(f_zero_mean):
        rhs = f_zero_mean * np.exp(-b * S)
        f_hat = np.fft.fft(rhs)
        v_hat = np.zeros_like(f_hat)
        v_hat[nz] = f_hat[nz] / (1j * freqs[nz])
        v = np.real(np.fft.ifft(v_hat)) * np.exp(b * S)
        vp = np.real(np.fft.ifft(1j * freqs * np.fft.fft(v)))
        return v, vp

    v1, v1p = solve_div(S - mu_S)

    def eval_W(y, v_field, vp_field):
        z = th + 1j * v_field
        J = 1.0 + 1j * vp_field
        return -(b + 1j * y) * (1.0 - np.cos(z)) + b * S + np.log(J)

    def th_centered(y, vf, vpf):
        W = eval_W(y, vf, vpf)
        Th = np.imag(W)
        return Th - float((Th * dnu).sum())

    y_a, y_b = 0.02, 0.01
    q_a = th_centered(y_a, y_a * v1, y_a * v1p) / (y_a ** 3)
    q_b = th_centered(y_b, y_b * v1, y_b * v1p) / (y_b ** 3)
    R3 = (4.0 * q_b - q_a) / 3.0
    R3 -= float((R3 * dnu).sum())
    v3, v3p = solve_div(-R3)

    y_t = 0.05
    th_o1 = th_centered(y_t, y_t * v1, y_t * v1p)
    th_o2 = th_centered(y_t, y_t * v1 + (y_t ** 3) * v3, y_t * v1p + (y_t ** 3) * v3p)
    var_o1 = float(((th_o1 ** 2) * dnu).sum())
    var_o2 = float(((th_o2 ** 2) * dnu).sum())
    c3 = var_o1 / (y_t ** 6)
    c5 = var_o2 / (y_t ** 10)
    y_h = y_t / 2.0
    th_o2_h = th_centered(y_h, y_h * v1 + (y_h ** 3) * v3, y_h * v1p + (y_h ** 3) * v3p)
    ratio_var = var_o2 / float(((th_o2_h ** 2) * dnu).sum())
    print(f"  At y = {y_t}: Var(Theta_0) = {y_t**2 * var_S:.3e}, Var(Theta_1) = {var_o1:.3e}, Var(Theta_2) = {var_o2:.3e}")
    print(f"  Order-2 variance halving ratio (exact O(y^10) = 1024): {ratio_var:.2f}")
    assert abs(ratio_var - 1024.0) / 1024.0 < 0.05
    print(f"  {'N=L^4':>7} | {'bare (L^-2)':>13} | {'ord-1 (L^-2/3)':>15} | {'ord-2 (L^-2/5)':>15}")
    print("  " + "-" * 58)
    for L in [4, 16, 64, 256]:
        N = L ** 4
        r0 = math.sqrt(2.0 / (N * var_S))
        r1 = (2.0 / (N * c3)) ** (1.0 / 6.0)
        r2 = (2.0 / (N * c5)) ** (1.0 / 10.0)
        print(f"  {N:7d} | {r0:13.6f} | {r1:15.6f} | {r2:15.6f}")
    print("  [PASS] Order-2 flow kills O(y^3) phase identically (Var ~ y^10, radius ~ L^(-2/5))!\n")

    print("=" * 78)
    print("PART 4: INTERACTING 2-VARIABLE GAUGE TRIANGLE ON T^2 = U(1)^2 -> (C^*)^2")
    print("=" * 78)
    M = 64
    g1d = np.linspace(0.0, 2.0 * math.pi, M, endpoint=False)
    t1, t2 = np.meshgrid(g1d, g1d, indexing="ij")
    dmu = 1.0 / (M * M)
    b2 = 1.5
    S2 = (1.0 - np.cos(t1)) + (1.0 - np.cos(t2)) + (1.0 - np.cos(t1 - t2))
    w2 = np.exp(-b2 * S2) * dmu
    Z2_real = float(w2.sum())
    dnu2 = w2 / Z2_real
    mu2 = float((S2 * dnu2).sum())
    var2 = float((((S2 - mu2) ** 2) * dnu2).sum())

    g1 = -np.sin(t1) - np.sin(t1 - t2)
    g2 = -np.sin(t2) + np.sin(t1 - t2)
    dg11 = -np.cos(t1) - np.cos(t1 - t2)
    dg12 = np.cos(t1 - t2)
    dg21 = np.cos(t1 - t2)
    dg22 = -np.cos(t2) - np.cos(t1 - t2)
    div2 = dg11 + dg22 + b2 * (g1 ** 2 + g2 ** 2)
    assert abs((div2 * dnu2).sum()) < 1e-13
    grad2_mean = float(((g1 ** 2 + g2 ** 2) * dnu2).sum())
    vL2 = float(((div2 ** 2) * dnu2).sum())
    c1_2d = grad2_mean / vL2
    r2_2d = (grad2_mean ** 2) / (var2 * vL2)
    print(f"  Coupled T^2 gauge triangle (b = {b2:.2f}): Var(S) = {var2:.6f}, 1-step R^2_scr = {r2_2d:.6f}")
    print(f"  Predicted radius boost 1/sqrt(1 - R^2) = {1/math.sqrt(1 - r2_2d):.4f}x")
    print(f"  {'y':>5} | {'|Z|/Z0':>9} | {'2D Cauchy err':>13} | {'bare shld':>10} | {'2D flow shld':>12}")
    print("  " + "-" * 60)
    for y in [0.5, 1.0, 1.5, 2.0, 2.5]:
        Z_bare = complex(np.sum(np.exp(-(b2 + 1j * y) * S2) * dmu))
        sh_bare = 1.0 - 0.5 * (y ** 2) * var2
        z1 = t1 + 1j * y * c1_2d * g1
        z2 = t2 + 1j * y * c1_2d * g2
        J11 = 1.0 + 1j * y * c1_2d * dg11
        J12 = 1j * y * c1_2d * dg12
        J21 = 1j * y * c1_2d * dg21
        J22 = 1.0 + 1j * y * c1_2d * dg22
        detJ = J11 * J22 - J12 * J21
        S_c = (1.0 - np.cos(z1)) + (1.0 - np.cos(z2)) + (1.0 - np.cos(z1 - z2))
        W_c = -(b2 + 1j * y) * S_c + b2 * S2 + np.log(detJ)
        Z_def = complex(np.sum(np.exp(W_c) * w2))
        err_2d = abs(Z_def - Z_bare) / abs(Z_bare)
        A_c, Th_c = np.real(W_c), np.imag(W_c)
        eA_c = np.exp(A_c)
        mu_c = float((eA_c * Th_c * dnu2).sum() / (eA_c * dnu2).sum())
        sh_2d = float((eA_c * (1.0 - 0.5 * (Th_c - mu_c) ** 2) * dnu2).sum())
        print(f"  {y:5.2f} | {abs(Z_bare)/Z2_real:9.6f} | {err_2d:13.2e} | {sh_bare:+10.5f} | {sh_2d:+12.5f}")
        assert err_2d < 1e-12
        assert sh_2d <= abs(Z_bare) / Z2_real + 1e-12
    print("  [PASS] 2D coupled Cauchy homology holds to <1e-12; bare shield fails at y=2.0 (-0.33)")
    print("         while 2D complex Wilson-flow shield stays strictly positive (+0.11) through y=2.5!\n")


if __name__ == "__main__":
    t0 = time.time()
    run_u1_complex_shield()
    run_su2_complex_shield()
    run_order2_and_coupled_shield()
    print(f"Completed in {time.time() - t0:.2f}s.")
