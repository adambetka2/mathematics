"""Low-level ctypes bindings to libymcore.dylib (zero-copy NumPy interop)."""

import ctypes
import os
import pathlib
import subprocess
import numpy as np

YM_BACKEND_AUTO = 0
YM_BACKEND_CPU = 1
YM_BACKEND_METAL = 2

YM_MODE_EXPLORE = 0
YM_MODE_CERT_GPU = 1
YM_MODE_CERT_CPU = 2

AUDIT_37_NAMES = (
    "k4_d3t_d3", "k4_d3t_d4", "k4_d3t_d5", "k4_d3t_d6", "k4_d3t_d8",
    "mix_tri_223", "mix_tri_234", "k4_d2a",
    "k3_d2",
    "k3_d3t_d3", "k3_d3t_d4", "k3_d3t_d5", "k3_d3t_d6", "k3_d3t_d8",
    "k2_d1_d3", "k2_d1_d4", "k2_d1_d5", "k2_d1_d8",
    "k4_d2o", "k4_d4c",
    "k4_d3s", "k4_d5", "k4_d6",
    "k4_d1_d3", "k4_d6_d3", "k4_d1_d4", "k4_d6_d4", "k4_d1_d5", "k4_d6_d5",
    "k4_d1_d6", "k4_d6_d6", "k4_d1_d8", "k4_d6_d8",
    "mix_star_223", "mix_k4_4x2_2x3",
    "Sin2_43", "Sin2_33",
)

CORE_5_NAMES = ("k4_d1", "k4_d3t", "k3_d1", "k3_d3t", "k2_d1")

_c_i8p = ctypes.POINTER(ctypes.c_int8)
_c_i16p = ctypes.POINTER(ctypes.c_int16)
_c_i32p = ctypes.POINTER(ctypes.c_int32)
_c_u32p = ctypes.POINTER(ctypes.c_uint32)
_c_f32p = ctypes.POINTER(ctypes.c_float)
_c_f64p = ctypes.POINTER(ctypes.c_double)


class YmSymGraphView(ctypes.Structure):
    _fields_ = [
        ("L", ctypes.c_int32),
        ("mem_depth", ctypes.c_int32),
        ("nE", ctypes.c_int32),
        ("nG", ctypes.c_int32),
        ("nG_half", ctypes.c_int32),
        ("n_uniq_ec", ctypes.c_int32),
        ("n_orb5", ctypes.c_int32),
        ("n_orb7", ctypes.c_int32),
        ("nnz7", ctypes.c_int64),
        ("n_scc7", ctypes.c_int32),
        ("nnz_scc7", ctypes.c_int64),
        ("coset_block_size", ctypes.c_int32),
        ("reordered_bfs", ctypes.c_int32),
        ("loaded_from_cache", ctypes.c_int32),
        ("csr_indptr", _c_i32p),
        ("csr_indices", _c_i32p),
        ("csr_ep_base", _c_i16p),
        ("csr_hp", _c_i8p),
        ("ord_dst", _c_i32p),
        ("q_rows7", _c_i32p),
        ("q_cols7", _c_i32p),
        ("q_se7", _c_i16p),
        ("q_sw7", _c_i8p),
        ("q_gc7", _c_i16p),
        ("lift_oi5", _c_i32p),
        ("lift_gpre", _c_i16p),
        ("lift_srat", _c_f64p),
        ("lift_e4", _c_i32p),
        ("lift_sw1", _c_i8p),
        ("lift_e5", _c_i32p),
        ("lift_sw2", _c_i8p),
        ("last_e_orb7", _c_i16p),
        ("last_e_orb7_ecidx", _c_i8p),
        ("ec_of_row_i32", _c_i32p),
        ("e_par7", _c_i8p),
        ("in_scc7", _c_i8p),
        ("scc_idx7", _c_i32p),
        ("edge_ok7", _c_i8p),
        ("r_scc7", _c_i32p),
        ("c_scc7", _c_i32p),
        ("perms_flat", _c_i16p),
        ("G_e", _c_i16p),
        ("mul_tab", _c_i16p),
        ("inv_tab", _c_i16p),
        ("g_par", _c_i8p),
        ("slot192", _c_i16p),
        ("G_p0", _c_i16p),
        ("G_p1", _c_i16p),
        ("e_par", _c_i8p),
        ("uniq_last_e", _c_i32p),
        ("e_orb_idx", _c_i32p),
        ("e_req_par", _c_i8p),
        ("e_stab_sz", _c_f64p),
        ("e_ku", _c_i8p),
        ("e_kv", _c_i8p),
        ("e_lt", _c_i8p),
        ("e_spl", _c_i8p),
        ("e_u", _c_i16p),
        ("e_v", _c_i16p),
        ("e_bd", _c_i8p),
        ("e_b6", _c_i16p),
        ("e_b7", _c_i16p),
        ("e_undir_lid", _c_i32p),
    ]


class YmShortLoopRes(ctypes.Structure):
    _fields_ = [
        ("degA", ctypes.c_int32),
        ("Sf", ctypes.c_double * 36),
        ("Snr", ctypes.c_double * 36),
        ("cle", ctypes.c_double * 6),
        ("clnre", ctypes.c_double * 6),
    ]


class YmSection3Res(ctypes.Structure):
    _fields_ = [
        ("converged", ctypes.c_int32),
        ("kt_verified", ctypes.c_int32),
        ("ok_M", ctypes.c_int32),
        ("std4_ub", ctypes.c_double),
        ("w4_d11_ub", ctypes.c_double),
        ("M_req", ctypes.c_double * 4),
        ("core_5", ctypes.c_double * 5),
        ("audit_37", ctypes.c_double * 37),
        ("core_max", ctypes.c_double),
        ("audit_max", ctypes.c_double),
        ("audit_worst_idx", ctypes.c_int32),
        ("wall_sec", ctypes.c_double),
        ("kt_a4", ctypes.c_double * 16),
        ("kt_a34", ctypes.c_double * 16),
        ("kt_a33", ctypes.c_double * 16),
        ("kt_a32", ctypes.c_double * 16),
        ("kt_a23", ctypes.c_double * 16),
        ("kt_a22", ctypes.c_double * 16),
        ("kt_g4", ctypes.c_double),
        ("kt_g34", ctypes.c_double),
        ("kt_g33", ctypes.c_double),
        ("kt_h4", ctypes.c_double),
        ("kt_h34", ctypes.c_double),
        ("kt_h33", ctypes.c_double),
    ]


class YmSection4Res(ctypes.Structure):
    _fields_ = [
        ("u1_diverged", ctypes.c_int32 * 5),
        ("u1_iter", ctypes.c_int32 * 5),
        ("exact_su2_bare", ctypes.c_double * 3),
        ("abelian_k4", ctypes.c_double * 3),
        ("abelian_k4_k3", ctypes.c_double * 3),
        ("global_inf_ab43", ctypes.c_double),
        ("wall_sec", ctypes.c_double),
    ]


class YmLat4Info(ctypes.Structure):
    _fields_ = [
        ("L", ctypes.c_int32 * 4),
        ("V", ctypes.c_int32),
        ("E", ctypes.c_int32),
        ("n_plaq", ctypes.c_int32),
        ("can_block2", ctypes.c_int32),
        ("Lc", ctypes.c_int32 * 4),
        ("Vc", ctypes.c_int32),
        ("Ec", ctypes.c_int32),
    ]


class YmLatObs(ctypes.Structure):
    _fields_ = [
        ("avg_plaq", ctypes.c_double),
        ("neg_plaq_frac", ctypes.c_double),
        ("polyakov_abs", ctypes.c_double),
        ("polyakov_re", ctypes.c_double),
        ("mean_spatial_plq", ctypes.c_double),
        ("mean_temporal_plq", ctypes.c_double),
    ]


class YmDobrushinCert(ctypes.Structure):
    _fields_ = [
        ("norm_1_ub", ctypes.c_double),
        ("norm_inf_ub", ctypes.c_double),
        ("rho_cw_ub", ctypes.c_double),
        ("contracts", ctypes.c_int32),
    ]


class YmCondHessRes(ctypes.Structure):
    _fields_ = [
        ("lam_min_hor", ctypes.c_double),
        ("lam_max_hor", ctypes.c_double),
        ("res_min", ctypes.c_double),
        ("res_max", ctypes.c_double),
        ("theta_be", ctypes.c_double),
        ("sym_err", ctypes.c_double),
        ("strictly_convex", ctypes.c_int32),
        ("wall_sec", ctypes.c_double),
    ]


class YmBlochUvRes(ctypes.Structure):
    _fields_ = [
        ("c0_hor", ctypes.c_double),
        ("theta_soft_max", ctypes.c_double),
        ("theta_hard_max", ctypes.c_double),
        ("wall_sec", ctypes.c_double),
    ]


class YmSlabInfo(ctypes.Structure):
    _fields_ = [
        ("T", ctypes.c_int32),
        ("D", ctypes.c_int32),
        ("nO", ctypes.c_int32),
        ("nnz", ctypes.c_int64),
        ("nnz_cw", ctypes.c_int64),
        ("n_cols", ctypes.c_int32),
        ("n_gp", ctypes.c_int32),
        ("nV", ctypes.c_int32),
        ("n_bn", ctypes.c_int32),
        ("n_links", ctypes.c_int32),
        ("nE_torus", ctypes.c_int32),
        ("loaded_from_cache", ctypes.c_int32),
    ]


class YmSlabDfsRes(ctypes.Structure):
    _fields_ = [
        ("Sf", ctypes.c_double * 25),
        ("Snr", ctypes.c_double * 25),
        ("cle", ctypes.c_double * 5),
        ("clnre", ctypes.c_double * 5),
        ("total_hits", ctypes.c_int64),
        ("wall_sec", ctypes.c_double),
    ]


class YmSlabSec3Res(ctypes.Structure):
    _fields_ = [
        ("converged", ctypes.c_int32),
        ("kt_verified", ctypes.c_int32),
        ("core_d2", ctypes.c_double),
        ("audit_d", ctypes.c_double * 8),
        ("audit_max", ctypes.c_double),
        ("M22_req", ctypes.c_double),
        ("ok_M", ctypes.c_int32),
        ("a22_inf", ctypes.c_double * 10),
        ("u1_converged", ctypes.c_int32),
        ("u1_bare_div", ctypes.c_int32),
        ("u1_core", ctypes.c_double),
        ("u1_bare_core", ctypes.c_double),
        ("wall_sec", ctypes.c_double),
    ]


_LIB = None


def _find_or_build_lib() -> pathlib.Path:
    root = pathlib.Path(__file__).resolve().parents[2]
    lib_path = root / "build" / "libymcore.dylib"
    if not lib_path.exists():
        subprocess.check_call(["make", "-C", str(root), "-j8", "all"])
    return lib_path


def get_lib() -> ctypes.CDLL:
    global _LIB
    if _LIB is not None:
        return _LIB
    lib = ctypes.CDLL(str(_find_or_build_lib()))

    # 0. Runtime
    lib.ym_init.argtypes = [ctypes.c_int]
    lib.ym_init.restype = ctypes.c_int
    lib.ym_num_threads.argtypes = []
    lib.ym_num_threads.restype = ctypes.c_int
    lib.ym_has_metal.argtypes = []
    lib.ym_has_metal.restype = ctypes.c_int
    lib.ym_metal_device_name.argtypes = [ctypes.c_char_p, ctypes.c_int]
    lib.ym_metal_device_name.restype = ctypes.c_int
    lib.ym_self_test_directed_rounding.argtypes = [
        _c_f64p, _c_f64p, _c_f32p, _c_f32p,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
    ]
    lib.ym_self_test_directed_rounding.restype = ctypes.c_int

    # 1. ym_rigor
    lib.ym_mpfr_besseli_iv.argtypes = [
        ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, _c_f64p, _c_f64p,
    ]
    lib.ym_mpfr_besseli_iv.restype = ctypes.c_int

    lib.ym_mpfr_bessel_ratios_iv.argtypes = [
        ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        _c_f64p, _c_f64p,
    ]
    lib.ym_mpfr_bessel_ratios_iv.restype = ctypes.c_int

    lib.ym_certify_bessel_ratio_poly_iv.argtypes = [
        ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_double,
        ctypes.c_int, _c_f64p, ctypes.c_int, ctypes.c_int, ctypes.c_int, _c_f64p,
    ]
    lib.ym_certify_bessel_ratio_poly_iv.restype = ctypes.c_int

    lib.ym_su2_block_max_norms.argtypes = [
        ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, _c_f64p,
    ]
    lib.ym_su2_block_max_norms.restype = ctypes.c_int

    lib.ym_su2_sq4_u3_tables.argtypes = [
        ctypes.c_double, ctypes.c_int, ctypes.c_int, _c_f64p, _c_f64p,
    ]
    lib.ym_su2_sq4_u3_tables.restype = ctypes.c_int

    # 2. ym_symgraph
    lib.ym_symgraph_build_hypercube_no8.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_int,
    ]
    lib.ym_symgraph_build_hypercube_no8.restype = ctypes.c_void_p

    lib.ym_symgraph_get_view.argtypes = [ctypes.c_void_p, ctypes.POINTER(YmSymGraphView)]
    lib.ym_symgraph_get_view.restype = ctypes.c_int

    lib.ym_symgraph_free.argtypes = [ctypes.c_void_p]
    lib.ym_symgraph_free.restype = None

    lib.ym_symgraph_short_loops_468.argtypes = [
        ctypes.c_void_p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.POINTER(YmShortLoopRes),
    ]
    lib.ym_symgraph_short_loops_468.restype = ctypes.c_int

    lib.ym_symgraph_exact_cycles_dfs.argtypes = [
        ctypes.c_void_p,
        ctypes.c_int32, ctypes.c_int32,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.POINTER(YmShortLoopRes),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.ym_symgraph_exact_cycles_dfs.restype = ctypes.c_int

    # 3. ym_transfer
    lib.ym_transfer_create.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.ym_transfer_create.restype = ctypes.c_void_p
    lib.ym_transfer_free.argtypes = [ctypes.c_void_p]
    lib.ym_transfer_free.restype = None
    lib.ym_transfer_active_backend.argtypes = [ctypes.c_void_p]
    lib.ym_transfer_active_backend.restype = ctypes.c_int

    lib.ym_collatz_wielandt_f64.argtypes = [
        ctypes.c_int32, _c_i32p, _c_i32p, _c_f64p,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_int32, _c_f64p, _c_f64p,
    ]
    lib.ym_collatz_wielandt_f64.restype = ctypes.c_int

    lib.ym_propagate_192_session.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_propagate_192_session.restype = ctypes.c_int

    lib.ym_propagate_tail_f64_session.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_propagate_tail_f64_session.restype = ctypes.c_int

    # 4. ym_reptheory
    lib.ym_wigner6j_count.argtypes = [ctypes.c_int]
    lib.ym_wigner6j_count.restype = ctypes.c_int64
    lib.ym_wigner6j_build.argtypes = [ctypes.c_int, ctypes.c_int, _c_i32p, _c_f64p, _c_f64p]
    lib.ym_wigner6j_build.restype = ctypes.c_int

    lib.ym_section3_solve.argtypes = [
        ctypes.c_double, _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_i32p,
        ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(YmSection3Res),
    ]
    lib.ym_section3_solve.restype = ctypes.c_int

    lib.ym_section3_solve_bfs.argtypes = [
        ctypes.c_double, _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_i32p,
        ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int32,
        ctypes.POINTER(YmSection3Res),
    ]
    lib.ym_section3_solve_bfs.restype = ctypes.c_int

    lib.ym_section4_controls.argtypes = [ctypes.c_double, _c_f64p, ctypes.POINTER(YmSection4Res)]
    lib.ym_section4_controls.restype = ctypes.c_int

    # 5. ym_lattice
    lib.ym_lat4_create.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32]
    lib.ym_lat4_create.restype = ctypes.c_void_p
    lib.ym_lat4_free.argtypes = [ctypes.c_void_p]
    lib.ym_lat4_free.restype = None
    lib.ym_lat4_info.argtypes = [ctypes.c_void_p, ctypes.POINTER(YmLat4Info)]
    lib.ym_lat4_info.restype = ctypes.c_int

    lib.ym_lat4_su2_init_cold.argtypes = [ctypes.c_void_p, _c_f64p]
    lib.ym_lat4_su2_init_cold.restype = None
    lib.ym_lat4_su2_init_hot.argtypes = [ctypes.c_void_p, ctypes.c_uint64, _c_f64p]
    lib.ym_lat4_su2_init_hot.restype = None
    lib.ym_lat4_u1_init_cold.argtypes = [ctypes.c_void_p, _c_f64p]
    lib.ym_lat4_u1_init_cold.restype = None
    lib.ym_lat4_u1_init_hot.argtypes = [ctypes.c_void_p, ctypes.c_uint64, _c_f64p]
    lib.ym_lat4_u1_init_hot.restype = None

    lib.ym_lat4_su2_heatbath.argtypes = [
        ctypes.c_void_p, ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, _c_f64p,
    ]
    lib.ym_lat4_su2_heatbath.restype = ctypes.c_double
    lib.ym_lat4_su2_heatbath_metal.argtypes = [
        ctypes.c_void_p, ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_su2_heatbath_metal.restype = ctypes.c_int
    lib.ym_lat4_u1_metropolis.argtypes = [
        ctypes.c_void_p, ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_double, ctypes.c_uint64, _c_f64p,
    ]
    lib.ym_lat4_u1_metropolis.restype = ctypes.c_double

    lib.ym_lat4_su2_ape_smear.argtypes = [ctypes.c_void_p, _c_f64p, _c_f64p, ctypes.c_int32, ctypes.c_double]
    lib.ym_lat4_su2_ape_smear.restype = None
    lib.ym_lat4_u1_ape_smear.argtypes = [ctypes.c_void_p, _c_f64p, _c_f64p, ctypes.c_int32, ctypes.c_double]
    lib.ym_lat4_u1_ape_smear.restype = None

    lib.ym_lat4_su2_block_2x.argtypes = [ctypes.c_void_p, _c_f64p, ctypes.c_int32, ctypes.c_double, _c_f64p]
    lib.ym_lat4_su2_block_2x.restype = ctypes.c_int
    lib.ym_lat4_u1_block_2x.argtypes = [ctypes.c_void_p, _c_f64p, ctypes.c_int32, ctypes.c_double, _c_f64p]
    lib.ym_lat4_u1_block_2x.restype = ctypes.c_int

    lib.ym_lat4_su2_soft_pin_grad.argtypes = [
        ctypes.c_void_p, _c_f64p, _c_f64p, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, ctypes.c_double, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_su2_soft_pin_grad.restype = ctypes.c_int
    lib.ym_lat4_u1_soft_pin_grad.argtypes = [
        ctypes.c_void_p, _c_f64p, _c_f64p, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, ctypes.c_double, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_u1_soft_pin_grad.restype = ctypes.c_int

    lib.ym_lat4_su2_deturck_lc_run.argtypes = [
        ctypes.c_void_p, ctypes.c_double, ctypes.c_double, ctypes.c_int32, ctypes.c_double,
        _c_f64p, ctypes.c_double, ctypes.c_double, ctypes.c_int32, ctypes.c_uint64,
        _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_su2_deturck_lc_run.restype = ctypes.c_int
    lib.ym_lat4_u1_deturck_lc_run.argtypes = [
        ctypes.c_void_p, ctypes.c_double, ctypes.c_double, ctypes.c_int32, ctypes.c_double,
        _c_f64p, ctypes.c_double, ctypes.c_double, ctypes.c_int32, ctypes.c_uint64,
        _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_u1_deturck_lc_run.restype = ctypes.c_int

    lib.ym_lat4_su2_observables.argtypes = [
        ctypes.c_void_p, _c_f64p, ctypes.POINTER(YmLatObs), _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_su2_observables.restype = ctypes.c_int
    lib.ym_lat4_u1_observables.argtypes = [
        ctypes.c_void_p, _c_f64p, ctypes.POINTER(YmLatObs), _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_lat4_u1_observables.restype = ctypes.c_int

    lib.ym_lat4_su2_wilson_loops.argtypes = [
        ctypes.c_void_p, _c_f64p, ctypes.c_int32, _c_i32p, _c_i32p, _c_f64p,
    ]
    lib.ym_lat4_su2_wilson_loops.restype = ctypes.c_int
    lib.ym_lat4_u1_wilson_loops.argtypes = [
        ctypes.c_void_p, _c_f64p, ctypes.c_int32, _c_i32p, _c_i32p, _c_f64p,
    ]
    lib.ym_lat4_u1_wilson_loops.restype = ctypes.c_int

    # 6. ym_spectral
    lib.ym_spec_sym_eig_f64.argtypes = [ctypes.c_int32, _c_f64p, _c_f64p, _c_f64p, _c_f64p]
    lib.ym_spec_sym_eig_f64.restype = ctypes.c_int
    lib.ym_spec_gevp_f64.argtypes = [ctypes.c_int32, _c_f64p, _c_f64p, _c_f64p, _c_f64p]
    lib.ym_spec_gevp_f64.restype = ctypes.c_int
    lib.ym_spec_cert_spd_f64.argtypes = [
        ctypes.c_int32, _c_f64p, ctypes.c_double, _c_i32p, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_cert_spd_f64.restype = ctypes.c_int
    lib.ym_spec_dobrushin_cert_dense_f64.argtypes = [
        ctypes.c_int32, _c_f64p, ctypes.POINTER(YmDobrushinCert),
    ]
    lib.ym_spec_dobrushin_cert_dense_f64.restype = ctypes.c_int
    lib.ym_spec_lanczos_csr_f64.argtypes = [
        ctypes.c_int32, _c_i32p, _c_i32p, _c_f64p, ctypes.c_int32, ctypes.c_double,
        ctypes.c_uint64, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_lanczos_csr_f64.restype = ctypes.c_int
    lib.ym_spec_cg_csr_f64.argtypes = [
        ctypes.c_int32, _c_i32p, _c_i32p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.c_int32, ctypes.c_double, _c_i32p, _c_f64p,
    ]
    lib.ym_spec_cg_csr_f64.restype = ctypes.c_int
    lib.ym_spec_su2_cond_hessian.argtypes = [
        ctypes.c_void_p, _c_f64p, _c_f64p, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, ctypes.c_double, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_uint64, ctypes.POINTER(YmCondHessRes),
    ]
    lib.ym_spec_su2_cond_hessian.restype = ctypes.c_int
    lib.ym_spec_u1_cond_hessian.argtypes = [
        ctypes.c_void_p, _c_f64p, _c_f64p, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, ctypes.c_double, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_uint64, ctypes.POINTER(YmCondHessRes),
    ]
    lib.ym_spec_u1_cond_hessian.restype = ctypes.c_int
    lib.ym_spec_bloch_uv_dispersion.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_double, ctypes.c_double,
        ctypes.POINTER(YmBlochUvRes),
    ]
    lib.ym_spec_bloch_uv_dispersion.restype = ctypes.c_int

    lib.ym_spec_submersion_d_sym_f64.argtypes = [
        ctypes.c_void_p, ctypes.c_double, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_submersion_d_sym_f64.restype = ctypes.c_int

    lib.ym_spec_w2_bloch_eval_c0.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_double, ctypes.c_double,
        ctypes.c_int32, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_w2_bloch_eval_c0.restype = ctypes.c_int

    lib.ym_spec_w2_bloch_c1_terms.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_double, ctypes.c_double,
        _c_f64p, ctypes.c_int32, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.c_double, ctypes.c_double,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_w2_bloch_c1_terms.restype = ctypes.c_int

    lib.ym_spec_w2_bloch_cf2_block.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_double, ctypes.c_double,
        _c_f64p, ctypes.c_int32, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_w2_bloch_cf2_block.restype = ctypes.c_int

    lib.ym_spec_w2_bloch_cf2_m12_block.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_double, ctypes.c_double,
        _c_f64p, ctypes.c_int32, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.c_double, ctypes.c_double, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_w2_bloch_cf2_m12_block.restype = ctypes.c_int

    lib.ym_spec_w2_ape_batch_eval.argtypes = [
        ctypes.c_void_p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_double, ctypes.c_double,
        _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_spec_w2_ape_batch_eval.restype = ctypes.c_int

    # 7. ym_slab (2D Periodic All-K_2 Slab Z_L^2 x [0,1]^2)
    lib.ym_slab_build.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_char_p]
    lib.ym_slab_build.restype = ctypes.c_void_p
    lib.ym_slab_free.argtypes = [ctypes.c_void_p]
    lib.ym_slab_free.restype = None
    lib.ym_slab_get_info.argtypes = [ctypes.c_void_p, ctypes.POINTER(YmSlabInfo)]
    lib.ym_slab_get_info.restype = ctypes.c_int
    lib.ym_slab_cw_f64.argtypes = [
        ctypes.c_void_p, ctypes.c_double, ctypes.c_double, _c_f64p,
        ctypes.c_int32, ctypes.c_double,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_slab_cw_f64.restype = ctypes.c_int
    lib.ym_slab_propagate_f32.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_double, ctypes.c_double, _c_f64p, _c_f64p,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p, _c_f64p,
    ]
    lib.ym_slab_propagate_f32.restype = ctypes.c_int
    lib.ym_slab_exact_cycles_dfs.argtypes = [
        ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.c_double, ctypes.c_double,
        _c_f64p, _c_f64p, _c_f64p, _c_f64p,
        ctypes.POINTER(YmSlabDfsRes),
    ]
    lib.ym_slab_exact_cycles_dfs.restype = ctypes.c_int
    lib.ym_slab_section3_solve.argtypes = [
        ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_double, ctypes.c_double, ctypes.POINTER(YmSlabSec3Res),
    ]
    lib.ym_slab_section3_solve.restype = ctypes.c_int

    _LIB = lib
    return lib


def ptr_view(ptr, shape, dtype):
    """Create a read-only zero-copy NumPy view over a C pointer."""
    size = 1
    for d in shape:
        size *= int(d)
    if size == 0:
        return np.empty(shape, dtype=dtype)
    arr = np.ctypeslib.as_array(ptr, shape=shape)
    arr.flags.writeable = False
    return arr
