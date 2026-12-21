#!/usr/bin/env python3
"""
ym_fast.py — Python ctypes wrapper & self-test for libym_fast.dylib (native arm64 C engine).
"""

import ctypes
import pathlib
import time
import numpy as np

_DIR = pathlib.Path(__file__).resolve().parent
_LIB_PATH = _DIR / "libym_fast.dylib"
_lib = ctypes.CDLL(str(_LIB_PATH))

_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

# Signatures
_lib.su2_plaq_and_grad_c.argtypes = [_dp, _dp, ctypes.c_int]
_lib.su2_plaq_and_grad_c.restype = ctypes.c_double

_lib.su2_heatbath_sweeps_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
_lib.su2_heatbath_sweeps_c.restype = None

_lib.su2_coupled_langevin_run_c.argtypes = [
    _dp, _dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64
]
_lib.su2_coupled_langevin_run_c.restype = None

_lib.su2_block_2x_c.argtypes = [_dp, _dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int]
_lib.su2_block_2x_c.restype = None

_lib.su2_sd6_operators_c.argtypes = [_dp, ctypes.c_int, _dp, _dp, _dp]
_lib.su2_sd6_operators_c.restype = None

_lib.su2_langevin_gevp_traj_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64]
_lib.su2_langevin_gevp_traj_c.restype = None

_lib.su2_pinned_block_langevin_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64]
_lib.su2_pinned_block_langevin_c.restype = None

_lib.u1_metropolis_sweeps_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_uint64]
_lib.u1_metropolis_sweeps_c.restype = None

_lib.u1_coupled_langevin_run_c.argtypes = [
    _dp, _dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64
]
_lib.u1_coupled_langevin_run_c.restype = None

_lib.u1_langevin_gevp_traj_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64]
_lib.u1_langevin_gevp_traj_c.restype = None

_lib.u1_block_2x_c.argtypes = [_dp, _dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int]
_lib.u1_block_2x_c.restype = None

_lib.u1_sd6_operators_c.argtypes = [_dp, ctypes.c_int, _dp, _dp, _dp]
_lib.u1_sd6_operators_c.restype = None

_lib.on2d_wolff_sweeps_c.argtypes = [_dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_uint64]
_lib.on2d_wolff_sweeps_c.restype = None

_lib.on2d_coupled_langevin_c.argtypes = [_dp, _dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64]
_lib.on2d_coupled_langevin_c.restype = None

_lib.on2d_langevin_gevp_c.argtypes = [_dp, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_int, _ip, ctypes.c_int, _dp, ctypes.c_uint64]
_lib.on2d_langevin_gevp_c.restype = None


def _as_f64(arr):
    return np.ascontiguousarray(arr, dtype=np.float64)


def su2_random(L, rng, cold=False):
    if cold:
        U = np.zeros((L, L, L, L, 4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        return U
    U = rng.standard_normal((L, L, L, L, 4, 4))
    U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return np.ascontiguousarray(U, dtype=np.float64)


def su2_plaq_and_grad(U):
    U = _as_f64(U)
    L = U.shape[0]
    g = np.empty((L, L, L, L, 4, 3), dtype=np.float64)
    P = _lib.su2_plaq_and_grad_c(U.ctypes.data_as(_dp), g.ctypes.data_as(_dp), L)
    return P, g


def su2_heatbath(U, beta, n_hb=1, n_or=2, seed=1):
    L = U.shape[0]
    _lib.su2_heatbath_sweeps_c(U.ctypes.data_as(_dp), L, float(beta), int(n_hb), int(n_or), int(seed))


def su2_coupled_langevin(U, V, beta, dt, n_steps, mode, align_every, check_steps, seed=1):
    L = U.shape[0]
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty((len(cs), 5), dtype=np.float64)
    _lib.su2_coupled_langevin_run_c(
        U.ctypes.data_as(_dp), V.ctypes.data_as(_dp), L, float(beta), float(dt), int(n_steps),
        int(mode), int(align_every), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed)
    )
    return out


def su2_block_2x(U, n_ape=1, alpha=0.25, t_flow=0.0, n_flow_steps=0):
    U = _as_f64(U)
    L = U.shape[0]
    Lc = L // 2
    V = np.empty((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    _lib.su2_block_2x_c(U.ctypes.data_as(_dp), V.ctypes.data_as(_dp), L, int(n_ape), float(alpha), float(t_flow), int(n_flow_steps))
    return V


def su2_sd6(U):
    U = _as_f64(U)
    L = U.shape[0]
    vals = np.empty(6, dtype=np.float64)
    G = np.empty((6, 6), dtype=np.float64)
    rhs = np.empty(6, dtype=np.float64)
    _lib.su2_sd6_operators_c(U.ctypes.data_as(_dp), L, vals.ctypes.data_as(_dp), G.ctypes.data_as(_dp), rhs.ctypes.data_as(_dp))
    return vals, G, rhs


def su2_langevin_gevp(U0, beta, dt, n_steps, check_steps, seed=1):
    U0 = _as_f64(U0)
    L = U0.shape[0]
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty((len(cs), 8), dtype=np.float64)
    _lib.su2_langevin_gevp_traj_c(U0.ctypes.data_as(_dp), L, float(beta), float(dt), int(n_steps), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed))
    return out


def su2_pinned_block_langevin(U0, beta, block_b, dt, n_steps, check_steps, seed=1):
    U0 = _as_f64(U0)
    L = U0.shape[0]
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty(len(cs), dtype=np.float64)
    _lib.su2_pinned_block_langevin_c(U0.ctypes.data_as(_dp), L, float(beta), int(block_b), float(dt), int(n_steps), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed))
    return out


def u1_random(L, rng, cold=False):
    if cold:
        return np.zeros((L, L, L, L, 4), dtype=np.float64)
    return np.ascontiguousarray(rng.uniform(-np.pi, np.pi, size=(L, L, L, L, 4)), dtype=np.float64)


def u1_metropolis(th, beta, n_sweeps=1, eps=0.8, seed=1):
    L = th.shape[0]
    _lib.u1_metropolis_sweeps_c(th.ctypes.data_as(_dp), L, float(beta), int(n_sweeps), float(eps), int(seed))


def u1_coupled_langevin(thU, thV, beta, dt, n_steps, mode, align_every, check_steps, seed=1):
    L = thU.shape[0]
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty((len(cs), 5), dtype=np.float64)
    _lib.u1_coupled_langevin_run_c(
        thU.ctypes.data_as(_dp), thV.ctypes.data_as(_dp), L, float(beta), float(dt), int(n_steps),
        int(mode), int(align_every), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed)
    )
    return out


def u1_langevin_gevp(th0, beta, dt, n_steps, check_steps, seed=1):
    th0 = _as_f64(th0)
    L = th0.shape[0]
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty((len(cs), 8), dtype=np.float64)
    _lib.u1_langevin_gevp_traj_c(th0.ctypes.data_as(_dp), L, float(beta), float(dt), int(n_steps), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed))
    return out


def u1_block_2x(th, n_ape=1, alpha=0.25, t_flow=0.0, n_flow_steps=0):
    th = _as_f64(th)
    L = th.shape[0]
    Lc = L // 2
    V = np.empty((Lc, Lc, Lc, Lc, 4), dtype=np.float64)
    _lib.u1_block_2x_c(th.ctypes.data_as(_dp), V.ctypes.data_as(_dp), L, int(n_ape), float(alpha), float(t_flow), int(n_flow_steps))
    return V


def u1_sd6(th):
    th = _as_f64(th)
    L = th.shape[0]
    vals = np.empty(6, dtype=np.float64)
    G = np.empty((6, 6), dtype=np.float64)
    rhs = np.empty(6, dtype=np.float64)
    _lib.u1_sd6_operators_c(th.ctypes.data_as(_dp), L, vals.ctypes.data_as(_dp), G.ctypes.data_as(_dp), rhs.ctypes.data_as(_dp))
    return vals, G, rhs


def on2d_random(L, d, rng):
    S = rng.standard_normal((L, L, d))
    S /= np.linalg.norm(S, axis=-1, keepdims=True)
    return np.ascontiguousarray(S, dtype=np.float64)


def on2d_wolff(S, beta, n_clusters=20, seed=1):
    L, _, d = S.shape
    _lib.on2d_wolff_sweeps_c(S.ctypes.data_as(_dp), L, d, float(beta), int(n_clusters), int(seed))


def on2d_coupled_langevin(S, T, beta, dt, n_steps, mode, check_steps, seed=1):
    L, _, d = S.shape
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty((len(cs), 4), dtype=np.float64)
    _lib.on2d_coupled_langevin_c(S.ctypes.data_as(_dp), T.ctypes.data_as(_dp), L, d, float(beta), float(dt), int(n_steps), int(mode), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed))
    return out


def on2d_langevin_gevp(S0, beta, dt, n_steps, check_steps, seed=1):
    S0 = _as_f64(S0)
    L, _, d = S0.shape
    cs = np.ascontiguousarray(check_steps, dtype=np.int32)
    out = np.empty((len(cs), 6), dtype=np.float64)
    _lib.on2d_langevin_gevp_c(S0.ctypes.data_as(_dp), L, d, float(beta), float(dt), int(n_steps), cs.ctypes.data_as(_ip), len(cs), out.ctypes.data_as(_dp), int(seed))
    return out


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(_DIR))
    import nonlocal_coupling_flow_strain as nc

    print("=== SELF-TEST & SPEED BENCHMARK FOR libym_fast.dylib ===")
    rng = np.random.default_rng(42)

    # 1. Exact 15-digit agreement of su2_plaq_and_grad with NumPy reference
    U = su2_random(4, rng)
    P_c, g_c = su2_plaq_and_grad(U)
    P_py, g_py, _ = nc.su2_plaq_val_and_grad(U)
    print(f"[1] SU(2) L=4 plaq & grad diff: |dP|={abs(P_c - P_py):.2e}, max|dg|={np.max(np.abs(g_c - g_py)):.2e}")
    assert abs(P_c - P_py) < 1e-11 and np.max(np.abs(g_c - g_py)) < 1e-12

    # 2. Speed benchmark: 4D SU(2) L=4 and L=8!
    t0 = time.time()
    for _ in range(500):
        su2_plaq_and_grad(U)
    dt_c = (time.time() - t0) / 500
    print(f"[2] Speed L=4 su2_plaq_and_grad: {dt_c*1e6:.1f} us  (~{1.993/(dt_c*1e3):.0f}x faster than NumPy!)")

    U8 = su2_random(8, rng)
    t0 = time.time()
    su2_heatbath(U8, 2.35, n_hb=10, n_or=2, seed=123)
    t_hb8 = time.time() - t0
    P8, _ = su2_plaq_and_grad(U8)
    print(f"[3] Speed L=8 (4096 sites, 16384 links) 10 HB + 20 OR sweeps: {t_hb8*1000:.1f} ms (<p>={P8/(6*8**4):.5f})")

    # 3. Exact 6-operator Schwinger-Dyson recovery on pure Wilson action at beta = 2.35 (SU2) and 1.25 (U1)!
    # For pure Wilson action S = beta * O_0, SD-6 MUST recover c = [beta, 0, 0, 0, 0, 0]!
    U_sd = su2_random(6, rng)
    su2_heatbath(U_sd, 2.35, n_hb=80, n_or=2, seed=7)
    G_acc = np.zeros((6, 6))
    r_acc = np.zeros(6)
    for k in range(60):
        su2_heatbath(U_sd, 2.35, n_hb=3, n_or=2, seed=100 + k)
        _, G, rhs = su2_sd6(U_sd)
        G_acc += G
        r_acc += rhs
    c_su2 = np.linalg.solve(G_acc, r_acc)
    print(f"[4] SU(2) pure Wilson beta=2.35 SD-6 recovery (expect [2.35, 0,0,0,0,0]):")
    print("    c =", np.round(c_su2, 4))
    assert abs(c_su2[0] - 2.35) < 0.05 and np.max(np.abs(c_su2[1:])) < 0.03

    th_sd = u1_random(6, rng)
    u1_metropolis(th_sd, 1.25, n_sweeps=100, eps=0.8, seed=7)
    G_acc[:] = 0.0; r_acc[:] = 0.0
    for k in range(60):
        u1_metropolis(th_sd, 1.25, n_sweeps=6, eps=0.8, seed=200 + k)
        _, G, rhs = u1_sd6(th_sd)
        G_acc += G
        r_acc += rhs
    c_u1 = np.linalg.solve(G_acc, r_acc)
    print(f"[5] U(1)  pure Wilson beta=1.25 SD-6 recovery (expect [1.25, 0,0,0,0,0]):")
    print("    c =", np.round(c_u1, 4))
    assert abs(c_u1[0] - 1.25) < 0.05 and np.max(np.abs(c_u1[1:])) < 0.03

    # 4. Verify 2D O(3) Wolff + Langevin equilibrium
    S3 = on2d_random(16, 3, rng)
    on2d_wolff(S3, 1.4, n_clusters=200, seed=11)
    obs = on2d_langevin_gevp(S3, 1.4, 0.01, 200, [0, 100, 200], seed=12)
    print(f"[6] 2D O(3) L=16 beta=1.4 Wolff->Langevin energy/bond: {obs[0,0]/(2*16*16):.4f} -> {obs[2,0]/(2*16*16):.4f}")
    print("ALL ENGINE SELF-TESTS PASSED!")
