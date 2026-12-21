"""
ymcore — Generalized High-Performance Rigorous Compute & Certification Engine
for 4D Yang–Mills Mass Gap Proofs (Apple Silicon NEON + Metal GPU + MPFR/GMP).
"""

import ctypes
import math
import numpy as np

from ._lib import (
    AUDIT_37_NAMES,
    CORE_5_NAMES,
    YM_BACKEND_AUTO,
    YM_BACKEND_CPU,
    YM_BACKEND_METAL,
    YM_MODE_CERT_CPU,
    YM_MODE_CERT_GPU,
    YM_MODE_EXPLORE,
    YmBlochUvRes,
    YmCondHessRes,
    YmDobrushinCert,
    YmLat4Info,
    YmLatObs,
    YmSection3Res,
    YmSection4Res,
    YmShortLoopRes,
    YmSlabDfsRes,
    YmSlabInfo,
    YmSlabSec3Res,
    YmSymGraphView,
    _c_f64p,
    _c_i32p,
    get_lib,
    ptr_view,
)


def init(num_threads: int = 0) -> int:
    """Configure persistent P-core thread pool (0 = auto-detect Apple Silicon P-cores)."""
    return int(get_lib().ym_init(int(num_threads)))


def num_threads() -> int:
    return int(get_lib().ym_num_threads())


def has_metal() -> bool:
    return bool(get_lib().ym_has_metal())


def metal_device_name() -> str:
    buf = ctypes.create_string_buffer(128)
    rc = get_lib().ym_metal_device_name(buf, 128)
    return buf.value.decode("utf-8") if rc == 0 else "none"


def self_test() -> dict:
    """Run hardware directed-rounding self-tests on ALL pool P-cores + Metal GPU."""
    lib = get_lib()
    lo64 = ctypes.c_double()
    hi64 = ctypes.c_double()
    lo32 = ctypes.c_float()
    hi32 = ctypes.c_float()
    neon_ok = ctypes.c_int()
    metal_ok = ctypes.c_int()
    rc = lib.ym_self_test_directed_rounding(
        ctypes.byref(lo64), ctypes.byref(hi64),
        ctypes.byref(lo32), ctypes.byref(hi32),
        ctypes.byref(neon_ok), ctypes.byref(metal_ok),
    )
    ok_cpu = (
        rc == 0
        and neon_ok.value == 1
        and lo64.value == 1.0
        and hi64.value == math.nextafter(1.0, math.inf)
        and lo32.value == 1.0
        and hi32.value > 1.0
    )
    if not ok_cpu:
        raise RuntimeError(
            f"Hardware directed rounding self-test FAILED: rc={rc}, neon={neon_ok.value}, "
            f"lo64={lo64.value}, hi64={hi64.value}, lo32={lo32.value}, hi32={hi32.value}"
        )
    return {
        "cpu_ok": ok_cpu,
        "neon_ok": bool(neon_ok.value),
        "metal_available": has_metal(),
        "metal_device": metal_device_name(),
        "metal_ok": bool(metal_ok.value),
        "pcore_threads": num_threads(),
    }


# ----------------------------------------------------------------------------
# 1. ym_rigor — MPFR Interval Arithmetic & SU(2) Special Functions
# ----------------------------------------------------------------------------

def mpfr_besseli_iv(d: int, x_lo: float, x_hi: float, prec_bits: int = 128, m_terms: int = 34):
    lo = ctypes.c_double()
    hi = ctypes.c_double()
    rc = get_lib().ym_mpfr_besseli_iv(
        int(d), float(x_lo), float(x_hi), int(prec_bits), int(m_terms),
        ctypes.byref(lo), ctypes.byref(hi),
    )
    if rc != 0:
        raise RuntimeError(f"ym_mpfr_besseli_iv failed with rc={rc}")
    return lo.value, hi.value


def mpfr_bessel_ratios_iv(beta: float, d_max: int = 11, prec_bits: int = 128, m_terms: int = 34):
    u_lo = np.empty(d_max + 1, dtype=np.float64)
    u_hi = np.empty(d_max + 1, dtype=np.float64)
    rc = get_lib().ym_mpfr_bessel_ratios_iv(
        float(beta), int(d_max), int(prec_bits), int(m_terms),
        u_lo.ctypes.data_as(_c_f64p), u_hi.ctypes.data_as(_c_f64p),
    )
    if rc != 0:
        raise RuntimeError(f"ym_mpfr_bessel_ratios_iv failed with rc={rc}")
    return u_lo, u_hi


def certify_bessel_ratio_poly_iv(
    beta: float, d_spin: int, k_pow: int, s_max: float,
    coeffs, n_sub: int = 2400, prec_bits: int = 128, m_terms: int = 30,
) -> float:
    c_arr = np.ascontiguousarray(coeffs, dtype=np.float64)
    deg = len(c_arr) - 1
    out = ctypes.c_double()
    rc = get_lib().ym_certify_bessel_ratio_poly_iv(
        float(beta), int(d_spin), int(k_pow), float(s_max),
        int(deg), c_arr.ctypes.data_as(_c_f64p),
        int(n_sub), int(prec_bits), int(m_terms), ctypes.byref(out),
    )
    if rc != 0:
        raise RuntimeError(f"ym_certify_bessel_ratio_poly_iv failed with rc={rc}")
    return float(out.value)


def su2_block_max_norms(beta: float, btype: int, r1: int, r2: int = 0) -> dict:
    out = np.empty(30, dtype=np.float64)
    rc = get_lib().ym_su2_block_max_norms(
        float(beta), int(btype), int(r1), int(r2), out.ctypes.data_as(_c_f64p),
    )
    if rc != 0:
        raise RuntimeError(f"ym_su2_block_max_norms failed with rc={rc}")
    res = {}
    for two_m in (2, 4, 6, 8, 10):
        m = two_m // 2
        off = m * (m - 1)
        for k in range(1, two_m + 1):
            res[(k, two_m)] = float(out[off + k - 1])
    return res


def su2_sq4_u3_tables(beta: float, n_th: int = 721, n_al: int = 37):
    sq4 = np.empty(15, dtype=np.float64)
    u3 = np.empty(10, dtype=np.float64)
    rc = get_lib().ym_su2_sq4_u3_tables(
        float(beta), int(n_th), int(n_al),
        sq4.ctypes.data_as(_c_f64p), u3.ctypes.data_as(_c_f64p),
    )
    if rc != 0:
        raise RuntimeError(f"ym_su2_sq4_u3_tables failed with rc={rc}")
    sq4_map = {}
    idx = 0
    for s1 in (3, 4, 5):
        for s2 in range(s1, 6):
            for s3 in range(s2, 6):
                for s4 in range(s3, 6):
                    sq4_map[(s1, s2, s3, s4)] = float(sq4[idx])
                    idx += 1
    u3_map = {}
    idx = 0
    for s1 in (3, 4, 5):
        for s2 in range(s1, 6):
            for s3 in range(s2, 6):
                u3_map[(s1, s2, s3)] = float(u3[idx])
                idx += 1
    return sq4_map, u3_map, sq4, u3


# ----------------------------------------------------------------------------
# 2. ym_symgraph — Finite-Group Equivariant Orbit Graph & Short-Loop DFS
# ----------------------------------------------------------------------------

class SymGraph:
    """Zero-copy Python wrapper around native C++ ym_symgraph_t."""

    def __init__(self, handle: int):
        self._handle = handle
        self._view = YmSymGraphView()
        rc = get_lib().ym_symgraph_get_view(handle, ctypes.byref(self._view))
        if rc != 0:
            raise RuntimeError("ym_symgraph_get_view failed")
        v = self._view
        self.L = v.L
        self.mem_depth = v.mem_depth
        self.nE = v.nE
        self.nG = v.nG
        self.nG_half = v.nG_half
        self.n_uniq_ec = v.n_uniq_ec
        self.n_orb5 = v.n_orb5
        self.n_orb7 = v.n_orb7
        self.nnz7 = v.nnz7
        self.n_scc7 = v.n_scc7
        self.nnz_scc7 = v.nnz_scc7
        self.coset_block_size = v.coset_block_size
        self.reordered_bfs = bool(v.reordered_bfs)
        self.loaded_from_cache = bool(v.loaded_from_cache)

        # Zero-copy read-only NumPy views
        self.csr_indptr = ptr_view(v.csr_indptr, (v.n_orb7 + 1,), np.int32)
        self.csr_indices = ptr_view(v.csr_indices, (v.nnz7,), np.int32)
        self.csr_ep_base = ptr_view(v.csr_ep_base, (v.nnz7,), np.int16)
        self.csr_hp = ptr_view(v.csr_hp, (v.nnz7,), np.int8)
        self.ord_dst = ptr_view(v.ord_dst, (v.nnz7,), np.int32)

        self.q_rows7 = ptr_view(v.q_rows7, (v.nnz7,), np.int32)
        self.q_cols7 = ptr_view(v.q_cols7, (v.nnz7,), np.int32)
        self.q_se7 = ptr_view(v.q_se7, (v.nnz7,), np.int16)
        self.q_sw7 = ptr_view(v.q_sw7, (v.nnz7,), np.int8)
        self.q_gc7 = ptr_view(v.q_gc7, (v.nnz7,), np.int16)

        self.lift_oi5 = ptr_view(v.lift_oi5, (v.n_orb7,), np.int32)
        self.lift_gpre = ptr_view(v.lift_gpre, (v.n_orb7,), np.int16)
        self.lift_srat = ptr_view(v.lift_srat, (v.n_orb7,), np.float64)
        self.lift_e4 = ptr_view(v.lift_e4, (v.n_orb7,), np.int32)
        self.lift_sw1 = ptr_view(v.lift_sw1, (v.n_orb7,), np.int8)
        self.lift_e5 = ptr_view(v.lift_e5, (v.n_orb7,), np.int32)
        self.lift_sw2 = ptr_view(v.lift_sw2, (v.n_orb7,), np.int8)
        self.last_e_orb7 = ptr_view(v.last_e_orb7, (v.n_orb7,), np.int16)
        self.last_e_orb7_ecidx = ptr_view(v.last_e_orb7_ecidx, (v.n_orb7,), np.int8)
        self.ec_of_row_i32 = ptr_view(v.ec_of_row_i32, (v.n_orb7,), np.int32)
        self.e_par7 = ptr_view(v.e_par7, (v.n_orb7,), np.int8)

        self.in_scc7 = ptr_view(v.in_scc7, (v.n_orb7,), np.int8)
        self.scc_idx7 = ptr_view(v.scc_idx7, (v.n_scc7,), np.int32)
        self.edge_ok7 = ptr_view(v.edge_ok7, (v.nnz7,), np.int8)
        self.r_scc7 = ptr_view(v.r_scc7, (v.nnz_scc7,), np.int32)
        self.c_scc7 = ptr_view(v.c_scc7, (v.nnz_scc7,), np.int32)

        self.G_e = ptr_view(v.G_e, (v.nG, v.nE), np.int16)
        self.e_par = ptr_view(v.e_par, (v.nE,), np.int8)
        self.uniq_last_e = ptr_view(v.uniq_last_e, (v.n_uniq_ec,), np.int32)
        self.e_orb_idx = ptr_view(v.e_orb_idx, (v.nE,), np.int32)
        self.e_req_par = ptr_view(v.e_req_par, (v.nE,), np.int8)
        self.e_stab_sz = ptr_view(v.e_stab_sz, (v.n_uniq_ec,), np.float64)
        self.e_ku = ptr_view(v.e_ku, (v.nE,), np.int8)
        self.e_kv = ptr_view(v.e_kv, (v.nE,), np.int8)
        self.e_lt = ptr_view(v.e_lt, (v.nE,), np.int8)
        self.e_spl = ptr_view(v.e_spl, (v.nE,), np.int8)
        self.e_u = ptr_view(v.e_u, (v.nE,), np.int16)
        self.e_v = ptr_view(v.e_v, (v.nE,), np.int16)
        self.e_bd = ptr_view(v.e_bd, (v.nE,), np.int8)

    @classmethod
    def hypercube_no8(cls, L: int = 4, mem_depth: int = 7, cache_dir: str = None, reorder_bfs: bool = True):
        cdir = cache_dir.encode("utf-8") if cache_dir else None
        h = get_lib().ym_symgraph_build_hypercube_no8(int(L), int(mem_depth), cdir, 1 if reorder_bfs else 0)
        if not h:
            raise RuntimeError(f"ym_symgraph_build_hypercube_no8(L={L}, mem={mem_depth}) failed")
        return cls(h)

    def short_loops_468(
        self, w_edge50, sw_base_v, g_nosw, g_sw, Fch_m, Fch_s,
        sw_m_m, sw_m_s, lam12_s_k7, lam_raw_6, sq4_tab_15, u3_tab_10,
    ):
        a = lambda x: np.ascontiguousarray(x, dtype=np.float64)
        w_e = a(w_edge50); sb = a(sw_base_v); gn = a(g_nosw); gs = a(g_sw)
        fm = a(Fch_m); fs = a(Fch_s); smm = a(sw_m_m); sms = a(sw_m_s)
        l12 = a(lam12_s_k7); lraw = a(lam_raw_6); sq4 = a(sq4_tab_15); u3 = a(u3_tab_10)
        out_arr = (YmShortLoopRes * 4)()
        rc = get_lib().ym_symgraph_short_loops_468(
            self._handle,
            w_e.ctypes.data_as(_c_f64p), sb.ctypes.data_as(_c_f64p),
            gn.ctypes.data_as(_c_f64p), gs.ctypes.data_as(_c_f64p),
            fm.ctypes.data_as(_c_f64p), fs.ctypes.data_as(_c_f64p),
            smm.ctypes.data_as(_c_f64p), sms.ctypes.data_as(_c_f64p),
            l12.ctypes.data_as(_c_f64p), lraw.ctypes.data_as(_c_f64p),
            sq4.ctypes.data_as(_c_f64p), u3.ctypes.data_as(_c_f64p), out_arr,
        )
        if rc != 0:
            raise RuntimeError(f"ym_symgraph_short_loops_468 failed with rc={rc}")
        results = {}
        for idx, kv in enumerate((4, 3, 2, 1)):
            r = out_arr[idx]
            d = int(r.degA)
            results[kv] = {
                "degA": d,
                "Sf": np.ctypeslib.as_array(r.Sf)[: d * d].reshape(d, d).copy(),
                "Snr": np.ctypeslib.as_array(r.Snr)[: d * d].reshape(d, d).copy(),
                "cle": np.ctypeslib.as_array(r.cle)[:d].copy(),
                "clnre": np.ctypeslib.as_array(r.clnre)[:d].copy(),
            }
        return results

    def exact_cycles_dfs(
        self, exact_m_max: int, exact_indep_max: int,
        w_edge_hi, w_edge_lo, sw_base_v, g_nosw, g_sw,
        Fch_m, Fch_s, sw_m_m, sw_m_s,
        lam12_s_k7, lam_raw_6, sq4_tab_15, u3_tab_10,
    ):
        """Hardware FE_UPWARD bn_id-simple-cycle DFS through even length exact_m_max."""
        a = lambda x: np.ascontiguousarray(x, dtype=np.float64)
        w_hi = a(w_edge_hi)
        w_lo = a(w_edge_lo) if w_edge_lo is not None else a(w_hi * (1.0 - 1e-13))
        sb = a(sw_base_v); gn = a(g_nosw); gs = a(g_sw)
        fm = a(Fch_m); fs = a(Fch_s); smm = a(sw_m_m); sms = a(sw_m_s)
        l12 = a(lam12_s_k7); lraw = a(lam_raw_6); sq4 = a(sq4_tab_15); u3 = a(u3_tab_10)
        out_arr = (YmShortLoopRes * 4)()
        hits = ctypes.c_int64(0)
        rc = get_lib().ym_symgraph_exact_cycles_dfs(
            self._handle, int(exact_m_max), int(exact_indep_max),
            w_hi.ctypes.data_as(_c_f64p), w_lo.ctypes.data_as(_c_f64p),
            sb.ctypes.data_as(_c_f64p), gn.ctypes.data_as(_c_f64p), gs.ctypes.data_as(_c_f64p),
            fm.ctypes.data_as(_c_f64p), fs.ctypes.data_as(_c_f64p),
            smm.ctypes.data_as(_c_f64p), sms.ctypes.data_as(_c_f64p),
            l12.ctypes.data_as(_c_f64p), lraw.ctypes.data_as(_c_f64p),
            sq4.ctypes.data_as(_c_f64p), u3.ctypes.data_as(_c_f64p),
            out_arr, ctypes.byref(hits),
        )
        if rc != 0:
            raise RuntimeError(f"ym_symgraph_exact_cycles_dfs failed with rc={rc}")
        results = {}
        for idx, kv in enumerate((4, 3, 2, 1)):
            r = out_arr[idx]
            d = int(r.degA)
            results[kv] = {
                "degA": d,
                "Sf": np.ctypeslib.as_array(r.Sf)[: d * d].reshape(d, d).copy(),
                "Snr": np.ctypeslib.as_array(r.Snr)[: d * d].reshape(d, d).copy(),
                "cle": np.ctypeslib.as_array(r.cle)[:d].copy(),
                "clnre": np.ctypeslib.as_array(r.clnre)[:d].copy(),
            }
        return results, int(hits.value)

    def close(self):
        if getattr(self, "_handle", None):
            get_lib().ym_symgraph_free(self._handle)
            self._handle = None

    def __del__(self):
        self.close()


# ----------------------------------------------------------------------------
# 3. ym_transfer — Equivariant SpMM (CPU NEON / Metal GPU) & Collatz-Wielandt
# ----------------------------------------------------------------------------

def collatz_wielandt(
    indptr, indices, data,
    warmup_iters: int = 45, max_iters: int = 25, tol: float = 1e-5,
    certified_upward: bool = True,
):
    ip = np.ascontiguousarray(indptr, dtype=np.int32)
    ix = np.ascontiguousarray(indices, dtype=np.int32)
    dt = np.ascontiguousarray(data, dtype=np.float64)
    n_rows = len(ip) - 1
    u = np.empty(n_rows, dtype=np.float64)
    rho = ctypes.c_double()
    rc = get_lib().ym_collatz_wielandt_f64(
        n_rows,
        ip.ctypes.data_as(_c_i32p), ix.ctypes.data_as(_c_i32p), dt.ctypes.data_as(_c_f64p),
        int(warmup_iters), int(max_iters), float(tol),
        1 if certified_upward else 0,
        u.ctypes.data_as(_c_f64p), ctypes.byref(rho),
    )
    if rc != 0:
        raise RuntimeError(f"ym_collatz_wielandt_f64 failed with rc={rc}")
    return float(rho.value), u


class TransferEngine:
    """Reusable equivariant transfer-matrix propagator (Metal GPU + CPU NEON)."""

    def __init__(self, graph: SymGraph, backend: str = "auto"):
        bmap = {"auto": YM_BACKEND_AUTO, "cpu": YM_BACKEND_CPU, "metal": YM_BACKEND_METAL}
        if backend not in bmap:
            raise ValueError(f"Unknown backend {backend!r}; choose auto|cpu|metal")
        self._graph = graph
        self._ctx = get_lib().ym_transfer_create(graph._handle, bmap[backend])
        if not self._ctx:
            raise RuntimeError(f"ym_transfer_create(backend={backend}) failed")

    @property
    def active_backend(self) -> str:
        b = get_lib().ym_transfer_active_backend(self._ctx)
        return "metal" if b == YM_BACKEND_METAL else "cpu"

    def propagate_192(
        self, M_exact: int, rmode: int, rigor_mode: str,
        q_dat, lw, w_e_base, sw_b, g_nosw=None, g_sw=None,
    ):
        mmap = {"explore": YM_MODE_EXPLORE, "cert-gpu": YM_MODE_CERT_GPU, "cert-cpu": YM_MODE_CERT_CPU}
        if rigor_mode not in mmap:
            raise ValueError(f"Unknown rigor_mode {rigor_mode!r}")
        g = self._graph
        n_even = (M_exact - 10) // 2 + 1
        ex_buf = np.empty((n_even, g.n_uniq_ec, g.nE), dtype=np.float64)
        X0 = np.empty((g.n_orb7, g.n_uniq_ec), dtype=np.float64)
        X1 = np.empty((g.n_orb7, g.n_uniq_ec), dtype=np.float64)
        mix = np.empty(g.n_uniq_ec, dtype=np.float64)
        wall = ctypes.c_double()

        qd = np.ascontiguousarray(q_dat, dtype=np.float64)
        lw_ = np.ascontiguousarray(lw, dtype=np.float64)
        we = np.ascontiguousarray(w_e_base, dtype=np.float64)
        sb = np.ascontiguousarray(sw_b, dtype=np.float64)
        gn = np.ascontiguousarray(g_nosw, dtype=np.float64) if g_nosw is not None else None
        gs = np.ascontiguousarray(g_sw, dtype=np.float64) if g_sw is not None else None

        rc = get_lib().ym_propagate_192_session(
            self._ctx, int(M_exact), int(rmode), mmap[rigor_mode],
            qd.ctypes.data_as(_c_f64p), lw_.ctypes.data_as(_c_f64p),
            we.ctypes.data_as(_c_f64p), sb.ctypes.data_as(_c_f64p),
            gn.ctypes.data_as(_c_f64p) if gn is not None else None,
            gs.ctypes.data_as(_c_f64p) if gs is not None else None,
            ex_buf.ctypes.data_as(_c_f64p),
            X0.ctypes.data_as(_c_f64p), X1.ctypes.data_as(_c_f64p),
            mix.ctypes.data_as(_c_f64p), ctypes.byref(wall),
        )
        if rc != 0:
            raise RuntimeError(f"ym_propagate_192_session failed with rc={rc}")
        ex_m = {10 + 2 * i: ex_buf[i] for i in range(n_even)}
        return ex_m, X0, X1, mix.tolist(), float(wall.value)

    def propagate_tail_f64(self, M_exact: int, M_q_end: int, rmode: int, q_dat, X0, X1):
        g = self._graph
        n_tail_even = (M_q_end - M_exact) // 2
        qd = np.ascontiguousarray(q_dat, dtype=np.float64)
        X0c = np.ascontiguousarray(X0, dtype=np.float64).copy()
        X1c = np.ascontiguousarray(X1, dtype=np.float64).copy()
        r0 = np.empty((n_tail_even, g.n_uniq_ec, g.n_uniq_ec), dtype=np.float64)
        r1 = np.empty((n_tail_even, g.n_uniq_ec, g.n_uniq_ec), dtype=np.float64)
        rc = get_lib().ym_propagate_tail_f64_session(
            g._handle, int(M_exact), int(M_q_end), int(rmode),
            qd.ctypes.data_as(_c_f64p),
            X0c.ctypes.data_as(_c_f64p), X1c.ctypes.data_as(_c_f64p),
            r0.ctypes.data_as(_c_f64p), r1.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_propagate_tail_f64_session failed with rc={rc}")
        by_m = {M_exact + 2 * (i + 1): (r0[i], r1[i]) for i in range(n_tail_even)}
        return by_m, X0c, X1c

    def close(self):
        if getattr(self, "_ctx", None):
            get_lib().ym_transfer_free(self._ctx)
            self._ctx = None

    def __del__(self):
        self.close()


# ----------------------------------------------------------------------------
# 4. ym_reptheory — Exact GMP 6j^2, Section 3 Solver & Section 4 Gate-1 Controls
# ----------------------------------------------------------------------------

def wigner6j_table(dmax: int, exact_gmp: bool = True, intervals: bool = False):
    lib = get_lib()
    n_nz = int(lib.ym_wigner6j_count(int(dmax)))
    idx = np.empty((n_nz, 6), dtype=np.int32)
    w_lo = np.empty(n_nz, dtype=np.float64)
    w_hi = np.empty(n_nz, dtype=np.float64) if intervals else None
    rc = lib.ym_wigner6j_build(
        int(dmax), 1 if exact_gmp else 0,
        idx.ctypes.data_as(_c_i32p),
        w_lo.ctypes.data_as(_c_f64p),
        w_hi.ctypes.data_as(_c_f64p) if w_hi is not None else None,
    )
    if rc != 0:
        raise RuntimeError(f"ym_wigner6j_build failed with rc={rc}")
    return (idx, w_lo, w_hi) if intervals else (idx, w_lo)


def section3_solve(
    beta: float, M_tup, c_tup, E_tup, cl_tup, max_eta,
    a_kp: float = 0.0002, th43: float = 0.55, th32: float = 0.40,
    dmax: int = 11, dmax_v: int = 13,
    use_exact_k4_std: int = 1, full_audit: bool = True, exact_gmp_6j: bool = True,
    bfs_mode: int = 0,
) -> dict:
    M_a = np.ascontiguousarray(M_tup, dtype=np.float64)
    c_a = np.ascontiguousarray(c_tup, dtype=np.float64)
    E_a = np.ascontiguousarray(E_tup, dtype=np.float64)
    cl_a = np.ascontiguousarray(cl_tup, dtype=np.float64)
    if isinstance(max_eta, dict):
        me_a = np.array([int(max_eta.get(i, 0)) for i in range(10)], dtype=np.int32)
    else:
        me_a = np.ascontiguousarray(max_eta, dtype=np.int32)
    res = YmSection3Res()
    rc = get_lib().ym_section3_solve_bfs(
        float(beta), M_a.ctypes.data_as(_c_f64p), c_a.ctypes.data_as(_c_f64p),
        E_a.ctypes.data_as(_c_f64p), cl_a.ctypes.data_as(_c_f64p), me_a.ctypes.data_as(_c_i32p),
        float(a_kp), float(th43), float(th32),
        int(dmax), int(dmax_v),
        int(use_exact_k4_std), 1 if full_audit else 0, 1 if exact_gmp_6j else 0,
        int(bfs_mode),
        ctypes.byref(res),
    )
    if rc != 0:
        raise RuntimeError(f"ym_section3_solve_bfs failed with rc={rc}")
    core_5 = {nm: float(res.core_5[i]) for i, nm in enumerate(CORE_5_NAMES)}
    audit_37 = {nm: float(res.audit_37[i]) for i, nm in enumerate(AUDIT_37_NAMES)} if full_audit else {}
    worst_nm = AUDIT_37_NAMES[int(res.audit_worst_idx)] if full_audit else "none"
    dm1 = dmax - 1
    return {
        "converged": bool(res.converged),
        "kt_verified": bool(res.kt_verified),
        "ok_M": bool(res.ok_M),
        "std4_ub": float(res.std4_ub),
        "w4_d11_ub": float(res.w4_d11_ub),
        "M_req": tuple(float(res.M_req[i]) for i in range(4)),
        "core_5": core_5,
        "core_max": float(res.core_max),
        "audit_37": audit_37,
        "audit_37_max": float(res.audit_max),
        "audit_37_worst": [worst_nm, float(res.audit_max)],
        "wall_sec": float(res.wall_sec),
        "kt_witness": {
            "a4": [float(res.kt_a4[i]) for i in range(dm1)],
            "a34": [float(res.kt_a34[i]) for i in range(dm1)],
            "a33": [float(res.kt_a33[i]) for i in range(dm1)],
            "a32": [float(res.kt_a32[i]) for i in range(dm1)],
            "a23": [float(res.kt_a23[i]) for i in range(dm1)],
            "a22": [float(res.kt_a22[i]) for i in range(dm1)],
            "g4": float(res.kt_g4), "g34": float(res.kt_g34), "g33": float(res.kt_g33),
            "h4": float(res.kt_h4), "h34": float(res.kt_h34), "h33": float(res.kt_h33),
        },
    }


def section4_controls(beta_su2: float, c_tup) -> dict:
    c_a = np.ascontiguousarray(c_tup, dtype=np.float64)
    res = YmSection4Res()
    rc = get_lib().ym_section4_controls(float(beta_su2), c_a.ctypes.data_as(_c_f64p), ctypes.byref(res))
    if rc != 0:
        raise RuntimeError(f"ym_section4_controls failed with rc={rc}")
    u1_betas = ("0.85", "0.9", "0.95", "1.011133", "1.02")
    return {
        "u1": {
            b: {"diverged": bool(res.u1_diverged[i]), "iter": int(res.u1_iter[i])}
            for i, b in enumerate(u1_betas)
        },
        "exact_su2_bare": [float(res.exact_su2_bare[i]) for i in range(3)],
        "abelian_k4": [float(res.abelian_k4[i]) for i in range(3)],
        "abelian_k4_k3": [float(res.abelian_k4_k3[i]) for i in range(3)],
        "global_inf_ab43": float(res.global_inf_ab43),
        "wall_sec": float(res.wall_sec),
    }


# ----------------------------------------------------------------------------
# 5. ym_lattice — Unified 4D SU(2) & Gate-1 U(1) Lattice Gauge Engine
# ----------------------------------------------------------------------------

class Lattice4D:
    """Unified 4D periodic torus lattice supporting both SU(2) and Gate-1 U(1) gauge fields."""

    def __init__(self, L0: int, L1: int = None, L2: int = None, L3: int = None):
        if L1 is None:
            L1 = L2 = L3 = L0
        elif L2 is None or L3 is None:
            raise ValueError("Provide either L (isotropic) or all four (L0, L1, L2, L3)")
        self._handle = get_lib().ym_lat4_create(int(L0), int(L1), int(L2), int(L3))
        if not self._handle:
            raise RuntimeError(f"ym_lat4_create({L0},{L1},{L2},{L3}) failed")
        info = YmLat4Info()
        get_lib().ym_lat4_info(self._handle, ctypes.byref(info))
        self.L = tuple(int(info.L[d]) for d in range(4))
        self.V = int(info.V)
        self.E = int(info.E)
        self.n_plaq = int(info.n_plaq)
        self.can_block2 = bool(info.can_block2)
        self.Lc = tuple(int(info.Lc[d]) for d in range(4))
        self.Vc = int(info.Vc)
        self.Ec = int(info.Ec)

    def su2_cold(self) -> np.ndarray:
        U = np.empty((self.E, 4), dtype=np.float64)
        get_lib().ym_lat4_su2_init_cold(self._handle, U.ctypes.data_as(_c_f64p))
        return U

    def su2_hot(self, seed: int = 12345) -> np.ndarray:
        U = np.empty((self.E, 4), dtype=np.float64)
        get_lib().ym_lat4_su2_init_hot(self._handle, ctypes.c_uint64(seed), U.ctypes.data_as(_c_f64p))
        return U

    def u1_cold(self) -> np.ndarray:
        th = np.empty((self.E,), dtype=np.float64)
        get_lib().ym_lat4_u1_init_cold(self._handle, th.ctypes.data_as(_c_f64p))
        return th

    def u1_hot(self, seed: int = 12345) -> np.ndarray:
        th = np.empty((self.E,), dtype=np.float64)
        get_lib().ym_lat4_u1_init_hot(self._handle, ctypes.c_uint64(seed), th.ctypes.data_as(_c_f64p))
        return th

    def su2_heatbath(self, U: np.ndarray, beta: float, n_hb: int = 1, n_or: int = 2,
                     seed: int = 1, use_metal: bool = False) -> float:
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        if use_metal:
            ap = ctypes.c_double()
            rc = get_lib().ym_lat4_su2_heatbath_metal(
                self._handle, float(beta), int(n_hb), int(n_or),
                ctypes.c_uint64(seed), U_c.ctypes.data_as(_c_f64p), ctypes.byref(ap),
            )
            if rc != 0:
                raise RuntimeError(f"ym_lat4_su2_heatbath_metal failed with rc={rc}")
            if U_c is not U:
                U[...] = U_c
            return float(ap.value)
        ap = float(get_lib().ym_lat4_su2_heatbath(
            self._handle, float(beta), int(n_hb), int(n_or),
            ctypes.c_uint64(seed), U_c.ctypes.data_as(_c_f64p),
        ))
        if U_c is not U:
            U[...] = U_c
        return ap

    def u1_metropolis(self, th: np.ndarray, beta: float, n_sweeps: int = 1, n_or: int = 2,
                      step_size: float = 0.0, seed: int = 1) -> float:
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        ap = float(get_lib().ym_lat4_u1_metropolis(
            self._handle, float(beta), int(n_sweeps), int(n_or),
            float(step_size), ctypes.c_uint64(seed), th_c.ctypes.data_as(_c_f64p),
        ))
        if th_c is not th:
            th[...] = th_c
        return ap

    def su2_ape_smear(self, U: np.ndarray, n_steps: int = 2, alpha: float = 0.30) -> np.ndarray:
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        out = np.empty_like(U_c)
        get_lib().ym_lat4_su2_ape_smear(self._handle, U_c.ctypes.data_as(_c_f64p), out.ctypes.data_as(_c_f64p), int(n_steps), float(alpha))
        return out

    def u1_ape_smear(self, th: np.ndarray, n_steps: int = 2, alpha: float = 0.30) -> np.ndarray:
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        out = np.empty_like(th_c)
        get_lib().ym_lat4_u1_ape_smear(self._handle, th_c.ctypes.data_as(_c_f64p), out.ctypes.data_as(_c_f64p), int(n_steps), float(alpha))
        return out

    def su2_block_2x(self, U: np.ndarray, n_ape: int = 2, alpha: float = 0.30) -> np.ndarray:
        if not self.can_block2:
            raise ValueError(f"2x blocking requires all even lattice dimensions, got {self.L}")
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        Vc = np.empty((self.Ec, 4), dtype=np.float64)
        rc = get_lib().ym_lat4_su2_block_2x(self._handle, U_c.ctypes.data_as(_c_f64p), int(n_ape), float(alpha), Vc.ctypes.data_as(_c_f64p))
        if rc != 0:
            raise RuntimeError(f"ym_lat4_su2_block_2x failed with rc={rc}")
        return Vc

    def u1_block_2x(self, th: np.ndarray, n_ape: int = 2, alpha: float = 0.30) -> np.ndarray:
        if not self.can_block2:
            raise ValueError(f"2x blocking requires all even lattice dimensions, got {self.L}")
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        thc = np.empty((self.Ec,), dtype=np.float64)
        rc = get_lib().ym_lat4_u1_block_2x(self._handle, th_c.ctypes.data_as(_c_f64p), int(n_ape), float(alpha), thc.ctypes.data_as(_c_f64p))
        if rc != 0:
            raise RuntimeError(f"ym_lat4_u1_block_2x failed with rc={rc}")
        return thc

    def su2_soft_pin_grad(self, U: np.ndarray, beta: float, Vc: np.ndarray = None,
                          lam: float = 0.0, n_ape: int = 0, alpha: float = 0.0):
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        Vc_c = np.ascontiguousarray(Vc, dtype=np.float64) if Vc is not None else None
        act = ctypes.c_double()
        grad = np.empty((self.E, 3), dtype=np.float64)
        rc = get_lib().ym_lat4_su2_soft_pin_grad(
            self._handle, U_c.ctypes.data_as(_c_f64p),
            Vc_c.ctypes.data_as(_c_f64p) if Vc_c is not None else None,
            float(beta), float(lam), int(n_ape), float(alpha),
            ctypes.byref(act), grad.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_su2_soft_pin_grad failed with rc={rc}")
        return float(act.value), grad

    def u1_soft_pin_grad(self, th: np.ndarray, beta: float, thc: np.ndarray = None,
                         lam: float = 0.0, n_ape: int = 0, alpha: float = 0.0):
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        thc_c = np.ascontiguousarray(thc, dtype=np.float64) if thc is not None else None
        act = ctypes.c_double()
        grad = np.empty((self.E,), dtype=np.float64)
        rc = get_lib().ym_lat4_u1_soft_pin_grad(
            self._handle, th_c.ctypes.data_as(_c_f64p),
            thc_c.ctypes.data_as(_c_f64p) if thc_c is not None else None,
            float(beta), float(lam), int(n_ape), float(alpha),
            ctypes.byref(act), grad.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_u1_soft_pin_grad failed with rc={rc}")
        return float(act.value), grad

    def su2_deturck_lc_run(self, U: np.ndarray, W: np.ndarray, beta: float, dt: float,
                           n_steps: int, kappa_dt: float = 1.0, Vc: np.ndarray = None,
                           lam: float = 0.0, n_ape: int = 0, alpha: float = 0.0, seed: int = 1) -> np.ndarray:
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        W_c = np.ascontiguousarray(W, dtype=np.float64)
        Vc_c = np.ascontiguousarray(Vc, dtype=np.float64) if Vc is not None else None
        dist = np.empty((int(n_steps),), dtype=np.float64)
        rc = get_lib().ym_lat4_su2_deturck_lc_run(
            self._handle, float(beta), float(lam), int(n_ape), float(alpha),
            Vc_c.ctypes.data_as(_c_f64p) if Vc_c is not None else None,
            float(dt), float(kappa_dt), int(n_steps), ctypes.c_uint64(seed),
            U_c.ctypes.data_as(_c_f64p), W_c.ctypes.data_as(_c_f64p), dist.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_su2_deturck_lc_run failed with rc={rc}")
        if U_c is not U: U[...] = U_c
        if W_c is not W: W[...] = W_c
        return dist

    def u1_deturck_lc_run(self, thU: np.ndarray, thW: np.ndarray, beta: float, dt: float,
                          n_steps: int, kappa_dt: float = 1.0, thc: np.ndarray = None,
                          lam: float = 0.0, n_ape: int = 0, alpha: float = 0.0, seed: int = 1) -> np.ndarray:
        U_c = np.ascontiguousarray(thU, dtype=np.float64)
        W_c = np.ascontiguousarray(thW, dtype=np.float64)
        Vc_c = np.ascontiguousarray(thc, dtype=np.float64) if thc is not None else None
        dist = np.empty((int(n_steps),), dtype=np.float64)
        rc = get_lib().ym_lat4_u1_deturck_lc_run(
            self._handle, float(beta), float(lam), int(n_ape), float(alpha),
            Vc_c.ctypes.data_as(_c_f64p) if Vc_c is not None else None,
            float(dt), float(kappa_dt), int(n_steps), ctypes.c_uint64(seed),
            U_c.ctypes.data_as(_c_f64p), W_c.ctypes.data_as(_c_f64p), dist.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_u1_deturck_lc_run failed with rc={rc}")
        if U_c is not thU: thU[...] = U_c
        if W_c is not thW: thW[...] = W_c
        return dist

    def su2_observables(self, U: np.ndarray, with_correlators: bool = True) -> dict:
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        obs = YmLatObs()
        pc = np.empty((self.L[1],), dtype=np.float64) if with_correlators else None
        g0 = np.empty((self.L[0],), dtype=np.float64) if with_correlators else None
        g2 = np.empty((self.L[0],), dtype=np.float64) if with_correlators else None
        rc = get_lib().ym_lat4_su2_observables(
            self._handle, U_c.ctypes.data_as(_c_f64p), ctypes.byref(obs),
            pc.ctypes.data_as(_c_f64p) if pc is not None else None,
            g0.ctypes.data_as(_c_f64p) if g0 is not None else None,
            g2.ctypes.data_as(_c_f64p) if g2 is not None else None,
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_su2_observables failed with rc={rc}")
        out = {
            "avg_plaq": float(obs.avg_plaq), "neg_plaq_frac": float(obs.neg_plaq_frac),
            "polyakov_abs": float(obs.polyakov_abs), "polyakov_re": float(obs.polyakov_re),
            "mean_spatial_plq": float(obs.mean_spatial_plq), "mean_temporal_plq": float(obs.mean_temporal_plq),
        }
        if with_correlators:
            out["poly_corr"] = pc
            out["glue_0pp"] = g0
            out["shear_2pp"] = g2
        return out

    def u1_observables(self, th: np.ndarray, with_correlators: bool = True) -> dict:
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        obs = YmLatObs()
        pc = np.empty((self.L[1],), dtype=np.float64) if with_correlators else None
        g0 = np.empty((self.L[0],), dtype=np.float64) if with_correlators else None
        g2 = np.empty((self.L[0],), dtype=np.float64) if with_correlators else None
        rc = get_lib().ym_lat4_u1_observables(
            self._handle, th_c.ctypes.data_as(_c_f64p), ctypes.byref(obs),
            pc.ctypes.data_as(_c_f64p) if pc is not None else None,
            g0.ctypes.data_as(_c_f64p) if g0 is not None else None,
            g2.ctypes.data_as(_c_f64p) if g2 is not None else None,
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_u1_observables failed with rc={rc}")
        out = {
            "avg_plaq": float(obs.avg_plaq), "neg_plaq_frac": float(obs.neg_plaq_frac),
            "polyakov_abs": float(obs.polyakov_abs), "polyakov_re": float(obs.polyakov_re),
            "mean_spatial_plq": float(obs.mean_spatial_plq), "mean_temporal_plq": float(obs.mean_temporal_plq),
        }
        if with_correlators:
            out["poly_corr"] = pc
            out["glue_0pp"] = g0
            out["shear_2pp"] = g2
        return out

    def su2_wilson_loops(self, U: np.ndarray, loops) -> dict:
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        Rs = np.array([int(r) for r, _ in loops], dtype=np.int32)
        Ts = np.array([int(t) for _, t in loops], dtype=np.int32)
        vals = np.empty((len(loops),), dtype=np.float64)
        rc = get_lib().ym_lat4_su2_wilson_loops(
            self._handle, U_c.ctypes.data_as(_c_f64p), len(loops),
            Rs.ctypes.data_as(_c_i32p), Ts.ctypes.data_as(_c_i32p), vals.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_su2_wilson_loops failed with rc={rc}")
        return {(int(r), int(t)): float(vals[i]) for i, (r, t) in enumerate(loops)}

    def u1_wilson_loops(self, th: np.ndarray, loops) -> dict:
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        Rs = np.array([int(r) for r, _ in loops], dtype=np.int32)
        Ts = np.array([int(t) for _, t in loops], dtype=np.int32)
        vals = np.empty((len(loops),), dtype=np.float64)
        rc = get_lib().ym_lat4_u1_wilson_loops(
            self._handle, th_c.ctypes.data_as(_c_f64p), len(loops),
            Rs.ctypes.data_as(_c_i32p), Ts.ctypes.data_as(_c_i32p), vals.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_lat4_u1_wilson_loops failed with rc={rc}")
        return {(int(r), int(t)): float(vals[i]) for i, (r, t) in enumerate(loops)}

    def su2_cond_hessian(self, U: np.ndarray, Vc: np.ndarray, beta: float, lam: float,
                         n_ape: int = 2, alpha: float = 0.30, lanczos_iters: int = 45,
                         compute_theta: bool = False, seed: int = 1) -> dict:
        U_c = np.ascontiguousarray(U, dtype=np.float64)
        Vc_c = np.ascontiguousarray(Vc, dtype=np.float64)
        res = YmCondHessRes()
        rc = get_lib().ym_spec_su2_cond_hessian(
            self._handle, U_c.ctypes.data_as(_c_f64p), Vc_c.ctypes.data_as(_c_f64p),
            float(beta), float(lam), int(n_ape), float(alpha),
            int(lanczos_iters), 1 if compute_theta else 0, ctypes.c_uint64(seed), ctypes.byref(res),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_su2_cond_hessian failed with rc={rc}")
        return {
            "lam_min_hor": float(res.lam_min_hor), "lam_max_hor": float(res.lam_max_hor),
            "res_min": float(res.res_min), "res_max": float(res.res_max),
            "theta_be": float(res.theta_be), "sym_err": float(res.sym_err),
            "strictly_convex": bool(res.strictly_convex), "wall_sec": float(res.wall_sec),
        }

    def u1_cond_hessian(self, th: np.ndarray, thc: np.ndarray, beta: float, lam: float,
                        n_ape: int = 2, alpha: float = 0.30, lanczos_iters: int = 45,
                        compute_theta: bool = False, seed: int = 1) -> dict:
        th_c = np.ascontiguousarray(th, dtype=np.float64)
        thc_c = np.ascontiguousarray(thc, dtype=np.float64)
        res = YmCondHessRes()
        rc = get_lib().ym_spec_u1_cond_hessian(
            self._handle, th_c.ctypes.data_as(_c_f64p), thc_c.ctypes.data_as(_c_f64p),
            float(beta), float(lam), int(n_ape), float(alpha),
            int(lanczos_iters), 1 if compute_theta else 0, ctypes.c_uint64(seed), ctypes.byref(res),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_u1_cond_hessian failed with rc={rc}")
        return {
            "lam_min_hor": float(res.lam_min_hor), "lam_max_hor": float(res.lam_max_hor),
            "res_min": float(res.res_min), "res_max": float(res.res_max),
            "theta_be": float(res.theta_be), "sym_err": float(res.sym_err),
            "strictly_convex": bool(res.strictly_convex), "wall_sec": float(res.wall_sec),
        }

    def submersion_d_sym(self, C_A: float = 8.0):
        """Exact residual-gauge Dirichlet Green's matrix M0^{-1} (AMX Cholesky) & submersion diagonal d_sym."""
        if not self.can_block2:
            raise ValueError(f"submersion_d_sym requires even lattice dimensions, got {self.L}")
        n_sym = self.V - self.Vc
        M0_inv = np.empty((n_sym, n_sym), dtype=np.float64)
        d_sym = np.empty((self.E,), dtype=np.float64)
        rc = get_lib().ym_spec_submersion_d_sym_f64(
            self._handle, float(C_A),
            M0_inv.ctypes.data_as(_c_f64p), d_sym.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_submersion_d_sym_f64 failed with rc={rc}")
        return M0_inv, d_sym

    def w2_bloch_eval_c0(self, u_c0_batch: np.ndarray, n_ape: int, alpha: float, lam: float):
        u_c = np.ascontiguousarray(u_c0_batch, dtype=np.float64)
        nb = u_c.shape[0]
        gS = np.empty((nb, self.E), dtype=np.float64)
        h_xi = np.empty((nb,), dtype=np.float64)
        rc = get_lib().ym_spec_w2_bloch_eval_c0(
            self._handle, int(n_ape), float(alpha), float(lam), int(nb),
            u_c.ctypes.data_as(_c_f64p), gS.ctypes.data_as(_c_f64p), h_xi.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_w2_bloch_eval_c0 failed with rc={rc}")
        return gS, h_xi

    def w2_bloch_c1_terms(self, M0_inv: np.ndarray, ev_sc: np.ndarray, Q_sc: np.ndarray,
                          Wstar_sc: np.ndarray, vstar_sc: np.ndarray,
                          n_ape: int, alpha: float, lam: float, tv: float = 2e-3, sv: float = 2e-3) -> dict:
        M_c = np.ascontiguousarray(M0_inv, dtype=np.float64)
        ev_c = np.ascontiguousarray(ev_sc, dtype=np.float64)
        Q_c = np.ascontiguousarray(Q_sc, dtype=np.float64)
        W_c = np.ascontiguousarray(Wstar_sc, dtype=np.float64)
        v_c = np.ascontiguousarray(vstar_sc, dtype=np.float64)
        cm, cr, cm0, cmc, cr0, crc = (ctypes.c_double() for _ in range(6))
        rc = get_lib().ym_spec_w2_bloch_c1_terms(
            self._handle, int(n_ape), float(alpha), float(lam),
            M_c.ctypes.data_as(_c_f64p), int(len(ev_c)),
            ev_c.ctypes.data_as(_c_f64p), Q_c.ctypes.data_as(_c_f64p),
            W_c.ctypes.data_as(_c_f64p), v_c.ctypes.data_as(_c_f64p),
            float(tv), float(sv),
            ctypes.byref(cm), ctypes.byref(cr), ctypes.byref(cm0),
            ctypes.byref(cmc), ctypes.byref(cr0), ctypes.byref(crc),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_w2_bloch_c1_terms failed with rc={rc}")
        return {
            "c_metric": float(cm.value), "c_R0_3": float(cr.value),
            "c_metric_c0": float(cm0.value), "c_metric_ch": float(cmc.value),
            "c_R0_c0": float(cr0.value), "c_R0_ch": float(crc.value),
        }

    def w2_bloch_cf2_block(self, M0_inv: np.ndarray, ev_k: np.ndarray, Q_k: np.ndarray,
                           Wstar_sc: np.ndarray, n_ape: int, alpha: float, lam: float) -> float:
        M_c = np.ascontiguousarray(M0_inv, dtype=np.float64)
        ev_c = np.ascontiguousarray(ev_k, dtype=np.float64)
        Q_c = np.ascontiguousarray(Q_k, dtype=np.float64)
        W_c = np.ascontiguousarray(Wstar_sc, dtype=np.float64)
        cf2 = ctypes.c_double()
        rc = get_lib().ym_spec_w2_bloch_cf2_block(
            self._handle, int(n_ape), float(alpha), float(lam),
            M_c.ctypes.data_as(_c_f64p), int(len(ev_c)),
            ev_c.ctypes.data_as(_c_f64p), Q_c.ctypes.data_as(_c_f64p),
            W_c.ctypes.data_as(_c_f64p), ctypes.byref(cf2),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_w2_bloch_cf2_block failed with rc={rc}")
        return float(cf2.value)

    def w2_bloch_cf2_m12_block(self, M0_inv: np.ndarray, ev_k: np.ndarray, Q_k: np.ndarray,
                               Wstar_sc: np.ndarray, vstar_sc: np.ndarray,
                               n_ape: int, alpha: float, lam: float,
                               tv: float = 2e-3, sv: float = 1e-3):
        M_c = np.ascontiguousarray(M0_inv, dtype=np.float64)
        ev_c = np.ascontiguousarray(ev_k, dtype=np.float64)
        Q_c = np.ascontiguousarray(Q_k, dtype=np.float64)
        W_c = np.ascontiguousarray(Wstar_sc, dtype=np.float64)
        v_c = np.ascontiguousarray(vstar_sc, dtype=np.float64)
        cf2 = ctypes.c_double()
        cm12 = ctypes.c_double()
        rc = get_lib().ym_spec_w2_bloch_cf2_m12_block(
            self._handle, int(n_ape), float(alpha), float(lam),
            M_c.ctypes.data_as(_c_f64p), int(len(ev_c)),
            ev_c.ctypes.data_as(_c_f64p), Q_c.ctypes.data_as(_c_f64p),
            W_c.ctypes.data_as(_c_f64p), v_c.ctypes.data_as(_c_f64p),
            float(tv), float(sv), ctypes.byref(cf2), ctypes.byref(cm12),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_w2_bloch_cf2_m12_block failed with rc={rc}")
        return float(cf2.value), float(cm12.value)

    def w2_ape_batch_eval(self, U_batch: np.ndarray, Vc: np.ndarray, xi: np.ndarray,
                          n_ape: int, alpha: float, lam: float):
        U_c = np.ascontiguousarray(U_batch, dtype=np.float64)
        Vc_c = np.ascontiguousarray(Vc, dtype=np.float64)
        xi_c = np.ascontiguousarray(xi, dtype=np.float64)
        nb = U_c.shape[0]
        S_out = np.empty((nb,), dtype=np.float64)
        gS_out = np.empty((nb, self.E * 3), dtype=np.float64)
        h_out = np.empty((nb,), dtype=np.float64)
        rc = get_lib().ym_spec_w2_ape_batch_eval(
            self._handle, U_c.ctypes.data_as(_c_f64p), Vc_c.ctypes.data_as(_c_f64p),
            xi_c.ctypes.data_as(_c_f64p), int(nb), int(n_ape), float(alpha), float(lam),
            S_out.ctypes.data_as(_c_f64p), gS_out.ctypes.data_as(_c_f64p), h_out.ctypes.data_as(_c_f64p),
        )
        if rc != 0:
            raise RuntimeError(f"ym_spec_w2_ape_batch_eval failed with rc={rc}")
        return S_out, gS_out, h_out

    def close(self):
        if getattr(self, "_handle", None):
            get_lib().ym_lat4_free(self._handle)
            self._handle = None

    def __del__(self):
        self.close()


# ----------------------------------------------------------------------------
# 6. ym_spectral — Accelerate AMX Eigensolvers, Certified Bounds & Bloch UV
# ----------------------------------------------------------------------------

def sym_eig(A: np.ndarray, certify: bool = True):
    A_c = np.ascontiguousarray(A, dtype=np.float64)
    n = A_c.shape[0]
    evals = np.empty((n,), dtype=np.float64)
    evecs = np.empty((n, n), dtype=np.float64)
    radii = np.empty((n,), dtype=np.float64) if certify else None
    rc = get_lib().ym_spec_sym_eig_f64(
        n, A_c.ctypes.data_as(_c_f64p), evals.ctypes.data_as(_c_f64p),
        evecs.ctypes.data_as(_c_f64p), radii.ctypes.data_as(_c_f64p) if radii is not None else None,
    )
    if rc != 0:
        raise RuntimeError(f"ym_spec_sym_eig_f64 failed with rc={rc}")
    return (evals, evecs, radii) if certify else (evals, evecs)


def gevp(A: np.ndarray, B: np.ndarray):
    A_c = np.ascontiguousarray(A, dtype=np.float64)
    B_c = np.ascontiguousarray(B, dtype=np.float64)
    n = A_c.shape[0]
    evals = np.empty((n,), dtype=np.float64)
    evecs = np.empty((n, n), dtype=np.float64)
    rc = get_lib().ym_spec_gevp_f64(
        n, A_c.ctypes.data_as(_c_f64p), B_c.ctypes.data_as(_c_f64p),
        evals.ctypes.data_as(_c_f64p), evecs.ctypes.data_as(_c_f64p),
    )
    if rc != 0:
        raise RuntimeError(f"ym_spec_gevp_f64 failed with rc={rc}")
    return evals, evecs


def cert_spd(A: np.ndarray, shift_mu: float = 0.0) -> dict:
    A_c = np.ascontiguousarray(A, dtype=np.float64)
    n = A_c.shape[0]
    is_spd = ctypes.c_int32()
    lb = ctypes.c_double()
    frob = ctypes.c_double()
    rc = get_lib().ym_spec_cert_spd_f64(
        n, A_c.ctypes.data_as(_c_f64p), float(shift_mu),
        ctypes.byref(is_spd), ctypes.byref(lb), ctypes.byref(frob),
    )
    if rc != 0:
        raise RuntimeError(f"ym_spec_cert_spd_f64 failed with rc={rc}")
    return {"is_spd": bool(is_spd.value), "cert_lam_min_lb": float(lb.value), "frob_err_ub": float(frob.value)}


def dobrushin_cert(C: np.ndarray) -> dict:
    C_c = np.ascontiguousarray(C, dtype=np.float64)
    res = YmDobrushinCert()
    rc = get_lib().ym_spec_dobrushin_cert_dense_f64(C_c.shape[0], C_c.ctypes.data_as(_c_f64p), ctypes.byref(res))
    if rc != 0:
        raise RuntimeError(f"ym_spec_dobrushin_cert_dense_f64 failed with rc={rc}")
    return {
        "norm_1_ub": float(res.norm_1_ub), "norm_inf_ub": float(res.norm_inf_ub),
        "rho_cw_ub": float(res.rho_cw_ub), "contracts": bool(res.contracts),
    }


def lanczos_csr(indptr: np.ndarray, indices: np.ndarray, data: np.ndarray,
                max_iters: int = 60, tol: float = 1e-10, seed: int = 1) -> dict:
    ip = np.ascontiguousarray(indptr, dtype=np.int32)
    ix = np.ascontiguousarray(indices, dtype=np.int32)
    da = np.ascontiguousarray(data, dtype=np.float64)
    n = len(ip) - 1
    lmin, lmax, rmin, rmax = ctypes.c_double(), ctypes.c_double(), ctypes.c_double(), ctypes.c_double()
    rc = get_lib().ym_spec_lanczos_csr_f64(
        n, ip.ctypes.data_as(_c_i32p), ix.ctypes.data_as(_c_i32p), da.ctypes.data_as(_c_f64p),
        int(max_iters), float(tol), ctypes.c_uint64(seed),
        ctypes.byref(lmin), ctypes.byref(lmax), ctypes.byref(rmin), ctypes.byref(rmax),
    )
    if rc != 0:
        raise RuntimeError(f"ym_spec_lanczos_csr_f64 failed with rc={rc}")
    return {"lam_min": float(lmin.value), "lam_max": float(lmax.value),
            "res_min": float(rmin.value), "res_max": float(rmax.value)}


def cg_csr(indptr: np.ndarray, indices: np.ndarray, data: np.ndarray,
           rhs: np.ndarray, x0: np.ndarray = None, max_iters: int = 500, tol: float = 1e-12):
    ip = np.ascontiguousarray(indptr, dtype=np.int32)
    ix = np.ascontiguousarray(indices, dtype=np.int32)
    da = np.ascontiguousarray(data, dtype=np.float64)
    b = np.ascontiguousarray(rhs, dtype=np.float64)
    x = np.zeros_like(b) if x0 is None else np.ascontiguousarray(x0, dtype=np.float64).copy()
    iters = ctypes.c_int32()
    rel = ctypes.c_double()
    rc = get_lib().ym_spec_cg_csr_f64(
        len(ip) - 1, ip.ctypes.data_as(_c_i32p), ix.ctypes.data_as(_c_i32p), da.ctypes.data_as(_c_f64p),
        b.ctypes.data_as(_c_f64p), x.ctypes.data_as(_c_f64p), int(max_iters), float(tol),
        ctypes.byref(iters), ctypes.byref(rel),
    )
    if rc != 0:
        raise RuntimeError(f"ym_spec_cg_csr_f64 failed with rc={rc}")
    return x, int(iters.value), float(rel.value)


def bloch_uv_dispersion(Nk: int = 5, n_ape: int = 2, alpha: float = 0.30, lam: float = 25.0) -> dict:
    res = YmBlochUvRes()
    rc = get_lib().ym_spec_bloch_uv_dispersion(int(Nk), int(n_ape), float(alpha), float(lam), ctypes.byref(res))
    if rc != 0:
        raise RuntimeError(f"ym_spec_bloch_uv_dispersion failed with rc={rc}")
    return {
        "c0_hor": float(res.c0_hor),
        "theta_soft_max": float(res.theta_soft_max),
        "theta_hard_max": float(res.theta_hard_max),
        "wall_sec": float(res.wall_sec),
    }


class Slab2x2Graph:
    """Native C++20 2D Periodic All-K_2 Slab (Z_L^2 x [0,1]^2) orbit graph & propagator."""

    def __init__(self, T: int = 12, D: int = 11, cache_dir: str = None):
        lib = get_lib()
        cdir = cache_dir.encode("utf-8") if cache_dir else None
        ptr = lib.ym_slab_build(int(T), int(D), cdir)
        if not ptr:
            raise RuntimeError(f"ym_slab_build(T={T}, D={D}) failed")
        self._ptr = ptr
        info = YmSlabInfo()
        rc = lib.ym_slab_get_info(ptr, ctypes.byref(info))
        if rc != 0:
            raise RuntimeError(f"ym_slab_get_info failed with rc={rc}")
        self.T = int(info.T)
        self.D = int(info.D)
        self.nO = int(info.nO)
        self.nnz = int(info.nnz)
        self.nnz_cw = int(info.nnz_cw)
        self.n_cols = int(info.n_cols)
        self.n_gp = int(info.n_gp)
        self.nV = int(info.nV)
        self.n_bn = int(info.n_bn)
        self.n_links = int(info.n_links)
        self.nE_torus = int(info.nE_torus)
        self.loaded_from_cache = bool(info.loaded_from_cache)

    def close(self):
        ptr = getattr(self, "_ptr", None)
        if ptr:
            get_lib().ym_slab_free(ptr)
            self._ptr = None

    def __del__(self):
        try:
            self.close()
        except Exception:
            pass

    def collatz_wielandt(self, w4: float, w5: float, mult_tt, max_iters: int = 160, tol: float = 1e-7):
        mt = np.ascontiguousarray(mult_tt, dtype=np.float64)
        assert mt.shape == (5,)
        u = np.empty(self.nO, dtype=np.float64)
        rho = ctypes.c_double()
        r_sw = ctypes.c_double()
        upl = ctypes.c_double()
        utr = ctypes.c_double()
        rc = get_lib().ym_slab_cw_f64(
            self._ptr, float(w4), float(w5), mt.ctypes.data_as(_c_f64p),
            int(max_iters), float(tol),
            ctypes.byref(rho), ctypes.byref(r_sw), u.ctypes.data_as(_c_f64p),
            ctypes.byref(upl), ctypes.byref(utr),
        )
        if rc != 0:
            raise RuntimeError(f"ym_slab_cw_f64 failed with rc={rc}")
        return float(rho.value), float(r_sw.value), u, float(upl.value), float(utr.value)

    def propagate_f32(self, start_is_tr: int, m_end: int, rmode: int,
                      w4: float, w5: float, mult_tt, u_cw: np.ndarray = None) -> dict:
        mt = np.ascontiguousarray(mult_tt, dtype=np.float64)
        assert mt.shape == (5,)
        u_ptr = None
        if u_cw is not None:
            u_c = np.ascontiguousarray(u_cw, dtype=np.float64)
            assert u_c.shape == (self.nO,)
            u_ptr = u_c.ctypes.data_as(_c_f64p)
        sf_pl = np.zeros(m_end + 1, dtype=np.float64)
        sf_tr = np.zeros(m_end + 1, dtype=np.float64)
        cl_pl = np.zeros(m_end + 1, dtype=np.float64)
        cl_tr = np.zeros(m_end + 1, dtype=np.float64)
        a0 = ctypes.c_double()
        a1 = ctypes.c_double()
        wsec = ctypes.c_double()
        rc = get_lib().ym_slab_propagate_f32(
            self._ptr, int(start_is_tr), int(m_end), int(rmode),
            float(w4), float(w5), mt.ctypes.data_as(_c_f64p), u_ptr,
            sf_pl.ctypes.data_as(_c_f64p), sf_tr.ctypes.data_as(_c_f64p),
            cl_pl.ctypes.data_as(_c_f64p), cl_tr.ctypes.data_as(_c_f64p),
            ctypes.byref(a0), ctypes.byref(a1), ctypes.byref(wsec),
        )
        if rc != 0:
            raise RuntimeError(f"ym_slab_propagate_f32 failed with rc={rc}")
        return {
            "sf_pl": sf_pl, "sf_tr": sf_tr, "cl_pl": cl_pl, "cl_tr": cl_tr,
            "alpha_0_cw": float(a0.value), "alpha_oth_cw": float(a1.value),
            "wall_sec": float(wsec.value),
        }

    def exact_cycles_dfs(self, exact_m_max: int, exact_indep_max: int,
                         w_base_hi: float, w_base_lo: float,
                         sw_base_hi: float, sw_base_lo: float,
                         g_nosw, g_sw, Fch_m, Fch_s, sw_m: float, sw_s: float,
                         lam12_s, lam_raw, sq4_arr, u3_arr) -> dict:
        gn = np.ascontiguousarray(g_nosw, dtype=np.float64)
        gs = np.ascontiguousarray(g_sw, dtype=np.float64)
        fm = np.ascontiguousarray(Fch_m, dtype=np.float64)
        fs = np.ascontiguousarray(Fch_s, dtype=np.float64)
        l12 = np.ascontiguousarray(lam12_s, dtype=np.float64)
        lraw = np.ascontiguousarray(lam_raw, dtype=np.float64)
        sq4 = np.ascontiguousarray(sq4_arr, dtype=np.float64)
        u3 = np.ascontiguousarray(u3_arr, dtype=np.float64)
        res = YmSlabDfsRes()
        rc = get_lib().ym_slab_exact_cycles_dfs(
            self._ptr, int(exact_m_max), int(exact_indep_max),
            float(w_base_hi), float(w_base_lo), float(sw_base_hi), float(sw_base_lo),
            gn.ctypes.data_as(_c_f64p), gs.ctypes.data_as(_c_f64p),
            fm.ctypes.data_as(_c_f64p), fs.ctypes.data_as(_c_f64p),
            float(sw_m), float(sw_s),
            l12.ctypes.data_as(_c_f64p), lraw.ctypes.data_as(_c_f64p),
            sq4.ctypes.data_as(_c_f64p), u3.ctypes.data_as(_c_f64p),
            ctypes.byref(res),
        )
        if rc != 0:
            raise RuntimeError(f"ym_slab_exact_cycles_dfs failed with rc={rc}")
        return {
            "Sf": np.array(res.Sf, dtype=np.float64).reshape(5, 5),
            "Snr": np.array(res.Snr, dtype=np.float64).reshape(5, 5),
            "cle": np.array(res.cle, dtype=np.float64),
            "clnre": np.array(res.clnre, dtype=np.float64),
            "total_hits": int(res.total_hits),
            "wall_sec": float(res.wall_sec),
        }


def slab2x2_section3_solve(beta: float, c2: float, M22: float, E2: float, cl2: float,
                           a_kp: float = 0.0002) -> dict:
    res = YmSlabSec3Res()
    rc = get_lib().ym_slab_section3_solve(
        float(beta), float(c2), float(M22), float(E2), float(cl2), float(a_kp),
        ctypes.byref(res),
    )
    if rc != 0:
        raise RuntimeError(f"ym_slab_section3_solve failed with rc={rc}")
    return {
        "converged": bool(res.converged),
        "kt_verified": bool(res.kt_verified),
        "core_d2": float(res.core_d2),
        "audit_d": [float(res.audit_d[i]) for i in range(8)],
        "audit_max": float(res.audit_max),
        "M22_req": float(res.M22_req),
        "ok_M": bool(res.ok_M),
        "a22_inf": [float(res.a22_inf[i]) for i in range(10)],
        "u1_converged": bool(res.u1_converged),
        "u1_bare_div": bool(res.u1_bare_div),
        "u1_core": float(res.u1_core),
        "u1_bare_core": float(res.u1_bare_core),
        "wall_sec": float(res.wall_sec),
    }


__all__ = [
    "AUDIT_37_NAMES", "CORE_5_NAMES",
    "YM_BACKEND_AUTO", "YM_BACKEND_CPU", "YM_BACKEND_METAL",
    "YM_MODE_EXPLORE", "YM_MODE_CERT_GPU", "YM_MODE_CERT_CPU",
    "SymGraph", "TransferEngine", "Lattice4D", "Slab2x2Graph",
    "init", "num_threads", "has_metal", "metal_device_name", "self_test",
    "mpfr_besseli_iv", "mpfr_bessel_ratios_iv", "certify_bessel_ratio_poly_iv",
    "su2_block_max_norms", "su2_sq4_u3_tables",
    "collatz_wielandt", "wigner6j_table", "section3_solve", "section4_controls",
    "slab2x2_section3_solve",
    "sym_eig", "gevp", "cert_spd", "dobrushin_cert", "lanczos_csr", "cg_csr",
    "bloch_uv_dispersion",
]
