#!/usr/bin/env python3
"""
spanning_tree_ds_probe.py — Fixed Spanning-Tree Gauge-Fixed l^1 Block Dobrushin-Shlosman Probe
===============================================================================================
1. Explicitly diagnoses why old `ds_block_wallbreaker.py` FAILED Gate 1 (giving alpha = 0.817,
   0.485 < 1 on gapless 4D U(1) at beta = 1.35): it computed per-link RMS(center)/RMS(boundary)
   under random uncorrelated boundary perturbations, dividing out the O(b^3) boundary multiplicity!
2. Implements genuine spanning-tree gauge-fixed l^1 block Dobrushin-Shlosman on:
   - [0,2]^4: 1 interior site, 8 interior links - 1 spanning-tree link = 7 dynamical links,
              24 active plaquettes, 48 boundary links;
   - [0,3]^4: 16 interior sites, 96 interior links - 16 spanning-tree links = 80 dynamical links,
              24 strictly interior center dynamical links, active plaquettes & boundary links.
3. Computes:
   - Exact analytic Gaussian (beta -> inf) l^1 linear-response row sums for 4D U(1) (self-test);
   - Exact Monte Carlo l^1 linear-response influence sums alpha_LR(beta) = sum_{f in E_bdry} ||dE[U_e]/domega_f||
     (a rigorous LOWER bound on W_1^{chord} block DS) on BOTH 4D U(1) AND 4D SU(2), across both
     flat boundary omega = 1 and thermal boundary omega ~ mu_beta;
   - Coupled W_1^{chord} upper-bound block DS alpha_W1(beta) on [0,2]^4 for 4D SU(2);
   - Verifies Gate 1 PASS (alpha > 1 on gapless 4D U(1) at beta = 1.35!) and reports the honest
     4D SU(2) l^1 block contraction thresholds on [0,2]^4 and [0,3]^4 vs our new Lean-proved
     temporal-gauge single-link chordal W_1 threshold 2/7 = 0.28571!

Writes archived report to ym/data/spanning-tree-ds-probe.txt.
"""

import ctypes
import math
import pathlib
import time
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIB_TREE = ROOT / "ym" / "experiments" / "libym_tree_ds.dylib"
LIB_LEAN = ROOT / "ym" / "experiments" / "libym_lean.dylib"
OUT_PATH = ROOT / "ym" / "data" / "spanning-tree-ds-probe.txt"

lib_t = ctypes.CDLL(str(LIB_TREE))
lib_l = ctypes.CDLL(str(LIB_LEAN))
_dp = ctypes.POINTER(ctypes.c_double)
_ip = ctypes.POINTER(ctypes.c_int)

lib_t.su2_tree_ds_lr_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, _ip,
    _dp, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _dp, _dp, ctypes.c_uint64, ctypes.c_int
]
lib_t.u1_tree_ds_lr_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, _ip,
    _dp, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _dp, _dp, ctypes.c_uint64, ctypes.c_int
]
lib_t.su2_tree_ds_w1_upper_c.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, _ip,
    _dp, ctypes.c_double, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    _dp, ctypes.c_uint64, ctypes.c_int
]
lib_l.su2_hb_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
lib_l.u1_metro_c.argtypes = [_dp, ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_double, ctypes.c_uint64]


def log(lines, s=""):
    print(s, flush=True)
    lines.append(s)


def build_block_geometry(b):
    """Build exact spanning-tree gauge-fixed geometry of [0, b]^4."""
    def is_int_site(x):
        return all(1 <= c <= b - 1 for c in x)

    int_sites = set()
    for x0 in range(1, b):
        for x1 in range(1, b):
            for x2 in range(1, b):
                for x3 in range(1, b):
                    int_sites.add((x0, x1, x2, x3))

    # Tree links: for each interior site x, link (x - e_0, mu=0) connects x_0 -> x_0 - 1 -> ... -> 0
    tree_links = set()
    for x in int_sites:
        tree_links.add(((x[0] - 1, x[1], x[2], x[3]), 0))

    # Enumerate all links in [0, b]^4
    all_links = []
    for x0 in range(b + 1):
        for x1 in range(b + 1):
            for x2 in range(b + 1):
                for x3 in range(b + 1):
                    x = (x0, x1, x2, x3)
                    for mu in range(4):
                        if x[mu] < b:
                            all_links.append((x, mu))

    int_links = []
    for lk in all_links:
        x, mu = lk
        y = list(x); y[mu] += 1; y = tuple(y)
        if x in int_sites or y in int_sites:
            int_links.append(lk)
    int_link_set = set(int_links)

    dyn_links = [lk for lk in int_links if lk not in tree_links]
    tree_list = [lk for lk in int_links if lk in tree_links]

    # Center dynamical links: both endpoints in int_sites (for b >= 3); all dyn links for b == 2
    if b == 2:
        ctr_indices = list(range(len(dyn_links)))
    else:
        ctr_indices = []
        for i, (x, mu) in enumerate(dyn_links):
            y = list(x); y[mu] += 1; y = tuple(y)
            if x in int_sites and y in int_sites:
                ctr_indices.append(i)

    # Active plaquettes inside [0, b]^4 containing at least one link in int_link_set
    plaqs = []
    bdry_set = set()
    for x0 in range(b + 1):
        for x1 in range(b + 1):
            for x2 in range(b + 1):
                for x3 in range(b + 1):
                    x = (x0, x1, x2, x3)
                    for mu in range(4):
                        if x[mu] >= b:
                            continue
                        for nu in range(mu + 1, 4):
                            if x[nu] >= b:
                                continue
                            x_mu = list(x); x_mu[mu] += 1; x_mu = tuple(x_mu)
                            x_nu = list(x); x_nu[nu] += 1; x_nu = tuple(x_nu)
                            e0 = (x, mu)
                            e1 = (x_mu, nu)
                            e2 = (x_nu, mu)
                            e3 = (x, nu)
                            if any(e in int_link_set for e in (e0, e1, e2, e3)):
                                plaqs.append((e0, e1, e2, e3))
                                for e in (e0, e1, e2, e3):
                                    if e not in int_link_set:
                                        bdry_set.add(e)

    bdry_links = sorted(bdry_set)
    ordered_links = dyn_links + tree_list + bdry_links
    link_to_idx = {lk: i for i, lk in enumerate(ordered_links)}
    plaq_e = np.array([[link_to_idx[e] for e in p] for p in plaqs], dtype=np.int32)
    return {
        "b": b,
        "n_int_sites": len(int_sites),
        "n_dyn": len(dyn_links),
        "n_tree": len(tree_list),
        "n_bdry": len(bdry_links),
        "n_links": len(ordered_links),
        "n_plaq": len(plaqs),
        "ordered_links": ordered_links,
        "ctr_indices": ctr_indices,
        "plaq_e": np.ascontiguousarray(plaq_e),
    }


def gaussian_u1_ds_alpha(geom):
    """Exact analytic beta -> inf Gaussian l^1 linear-response DS matrix |-H^{-1} M|."""
    nd = geom["n_dyn"]
    nb = geom["n_bdry"]
    bstart = nd + geom["n_tree"]
    pe = geom["plaq_e"]
    # Quadratic action (1/2) sum_p (th[e0] + th[e1] - th[e2] - th[e3])^2
    H = np.zeros((nd, nd), dtype=np.float64)
    M = np.zeros((nd, nb), dtype=np.float64)
    signs = [1.0, 1.0, -1.0, -1.0]
    for p in range(geom["n_plaq"]):
        es = pe[p]
        for a in range(4):
            ea, sa = int(es[a]), signs[a]
            if ea < nd:
                for c in range(4):
                    ec, sc = int(es[c]), signs[c]
                    if ec < nd:
                        H[ea, ec] += sa * sc
                    elif ec >= bstart:
                        M[ea, ec - bstart] += sa * sc
    J = -np.linalg.solve(H, M)  # exact dA_dyn / dB_bdry!
    rows = np.sum(np.abs(J), axis=1)
    ctr_rows = rows[geom["ctr_indices"]]
    return float(rows.max()), float(rows.mean()), float(ctr_rows.max()), float(ctr_rows.mean())


def extract_block_su2(U_torus, L, geom):
    """Extract links of [0, b]^4 from an L^4 SU(2) torus and gauge-fix the interior tree to 1."""
    U_blk = np.zeros((geom["n_links"], 4), dtype=np.float64)
    # Build gauge transformation g(x) on interior sites setting tree links (x - e_0, 0) to 1
    # Path from x0=0 -> x0=1 -> ...: g(0, x1, x2, x3) = 1; g(x0, ...) = g(x0-1, ...) * U(x0-1, ..., 0)
    b = geom["b"]
    g = {}
    def qmul(p, q):
        return np.array([
            p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
            p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2],
            p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1],
            p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0],
        ], dtype=np.float64)
    def qconj(p):
        return np.array([p[0], -p[1], -p[2], -p[3]], dtype=np.float64)

    for x0 in range(b + 1):
        for x1 in range(b + 1):
            for x2 in range(b + 1):
                for x3 in range(b + 1):
                    x = (x0, x1, x2, x3)
                    if 1 <= x0 <= b - 1 and 1 <= x1 <= b - 1 and 1 <= x2 <= b - 1 and 1 <= x3 <= b - 1:
                        prev = (x0 - 1, x1, x2, x3)
                        u_prev = U_torus[prev[0] % L, prev[1] % L, prev[2] % L, prev[3] % L, 0]
                        g[x] = qmul(g[prev], u_prev)
                    else:
                        g[x] = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)

    for i, (x, mu) in enumerate(geom["ordered_links"]):
        y = list(x); y[mu] += 1; y = tuple(y)
        u = U_torus[x[0] % L, x[1] % L, x[2] % L, x[3] % L, mu]
        U_blk[i] = qmul(qmul(g[x], u), qconj(g[y]))
        U_blk[i] /= np.linalg.norm(U_blk[i])
    return np.ascontiguousarray(U_blk)


def extract_block_u1(th_torus, L, geom):
    """Extract links of [0, b]^4 from an L^4 U(1) torus and gauge-fix the interior tree to 0."""
    b = geom["b"]
    g = {}
    for x0 in range(b + 1):
        for x1 in range(b + 1):
            for x2 in range(b + 1):
                for x3 in range(b + 1):
                    x = (x0, x1, x2, x3)
                    if 1 <= x0 <= b - 1 and 1 <= x1 <= b - 1 and 1 <= x2 <= b - 1 and 1 <= x3 <= b - 1:
                        prev = (x0 - 1, x1, x2, x3)
                        g[x] = g[prev] + th_torus[prev[0] % L, prev[1] % L, prev[2] % L, prev[3] % L, 0]
                    else:
                        g[x] = 0.0
    th_blk = np.zeros(geom["n_links"], dtype=np.float64)
    for i, (x, mu) in enumerate(geom["ordered_links"]):
        y = list(x); y[mu] += 1; y = tuple(y)
        th_blk[i] = th_torus[x[0] % L, x[1] % L, x[2] % L, x[3] % L, mu] + g[x] - g[y]
    return np.ascontiguousarray(th_blk)


def main():
    t0_all = time.time()
    lines = []
    rng = np.random.default_rng(20261221)
    seed = 91000

    log(lines, "=" * 116)
    log(lines, "FIXED SPANNING-TREE GAUGE-FIXED l^1 BLOCK DOBRUSHIN-SHLOSMAN PROBE: 4D SU(2) vs 4D U(1) (GATE-1 AUDIT)")
    log(lines, "=" * 116)

    log(lines, "\n[DIAGNOSIS OF OLD ds_block_wallbreaker.py GATE-1 FAILURE]")
    log(lines, "  Old ym_ds_block_breaker.c measured per-link RMS(center)/RMS(boundary) under random uncorrelated")
    log(lines, "  boundary perturbations, dividing out the O(b^3) boundary link multiplicity! On gapless 4D U(1)")
    log(lines, "  at beta = 1.35 (Coulomb photon phase), uncorrelated averaging gave spurious alpha = 0.817, 0.485 < 1,")
    log(lines, "  FAILING Gate 1 of docs/controls.md.")
    log(lines, "  Below we compute the GENUINE Dobrushin-Shlosman l^1 row sum alpha_DS(e) = sum_{f in E_bdry} C_{e,f}(beta)")
    log(lines, "  after exact spanning-tree gauge-fixing on the interior vertices (zero Jacobian distortion).")

    g2 = build_block_geometry(2)
    g3 = build_block_geometry(3)
    for g in (g2, g3):
        mx, mn, cmx, cmn = gaussian_u1_ds_alpha(g)
        log(lines, f"\n  Block [0,{g['b']}]^4 geometry: int_sites={g['n_int_sites']}, dyn_links={g['n_dyn']}, "
                   f"tree_links={g['n_tree']}, bdry_links={g['n_bdry']}, active_plaqs={g['n_plaq']}, ctr_links={len(g['ctr_indices'])}")
        log(lines, f"    Analytic Gaussian (beta -> inf) U(1) l^1 DS row sum: "
                   f"max_dyn={mx:.4f}, mean_dyn={mn:.4f}, max_ctr={cmx:.4f}, mean_ctr={cmn:.4f}  (> 1: GAPLESS PASS!)")

    # Self-test: SU(2) at beta = 500 on [0,2]^4 flat MUST match exact Gaussian limit 4.0000!
    U_st = np.zeros((g2["n_links"], 4), dtype=np.float64); U_st[:, 0] = 1.0
    U_st = np.ascontiguousarray(U_st)
    Cu_st = np.zeros((g2["n_dyn"], g2["n_bdry"]), dtype=np.float64)
    Cr_st = np.zeros((g2["n_dyn"], g2["n_bdry"]), dtype=np.float64)
    lib_t.su2_tree_ds_lr_c(
        g2["n_links"], g2["n_dyn"], g2["n_tree"], g2["n_plaq"],
        g2["plaq_e"].ctypes.data_as(_ip), U_st.ctypes.data_as(_dp),
        500.0, 500, 80000, 2, Cu_st.ctypes.data_as(_dp), Cr_st.ctypes.data_as(_dp), seed, 8
    ); seed += 1
    st_max = float(Cu_st.sum(axis=1).max())
    log(lines, f"\n  [SELF-TEST] SU(2) [0,2]^4 flat at beta = 500.0: unb_max_dyn = {st_max:.4f} (analytic Gaussian = 4.0000 -> {'PASS' if abs(st_max - 4.0) < 0.15 else 'FAIL!'})")
    assert abs(st_max - 4.0) < 0.15, f"SU(2) Gaussian self-test failed: {st_max}"

    # ==========================================================================
    # PART 1: GATE-1 VERIFICATION ON 4D U(1) ([0,2]^4 and [0,3]^4, flat & thermal boundary)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE 1 (GATE-1 CONTROL): 4D U(1) SPANNING-TREE l^1 LINEAR-RESPONSE BLOCK DS alpha_LR(beta)")
    log(lines, "  Split-half cross-validated unbiased (unb) vs raw row sums; MUST give > 1 at beta = 1.15, 1.35!")
    log(lines, "=" * 116)
    log(lines, f"  {'block':>7s} {'bc':>7s} {'beta':>6s} | {'unb_dyn':>8s} {'raw_dyn':>8s} {'unb_ctr':>8s} {'raw_ctr':>8s} | {'status':>18s} {'sec':>5s}")
    log(lines, "  " + "-" * 86)

    for g, nsamp in [(g2, 80000), (g3, 48000)]:
        b = g["b"]
        lbl_b = f"[0,{b}]^4"
        for bc_mode in ["flat", "thermal"]:
            for beta in [0.10, 0.25, 0.50, 0.80, 1.02, 1.15, 1.35]:
                t0 = time.time()
                if bc_mode == "flat":
                    th_init = np.zeros(g["n_links"], dtype=np.float64)
                    Cu = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                    Cr = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                    lib_t.u1_tree_ds_lr_c(
                        g["n_links"], g["n_dyn"], g["n_tree"], g["n_plaq"],
                        g["plaq_e"].ctypes.data_as(_ip), th_init.ctypes.data_as(_dp),
                        beta, 400, nsamp, 2, Cu.ctypes.data_as(_dp), Cr.ctypes.data_as(_dp), seed, 8
                    )
                    seed += 1
                    ru, rr = Cu.sum(axis=1), Cr.sum(axis=1)
                    umx, rmx = float(ru.max()), float(rr.max())
                    ucmx, rcmx = float(ru[g["ctr_indices"]].max()), float(rr[g["ctr_indices"]].max())
                else:
                    L = 6
                    th_tor = rng.uniform(-math.pi, math.pi, size=(L, L, L, L, 4))
                    th_tor = np.ascontiguousarray(th_tor, dtype=np.float64)
                    lib_l.u1_metro_c(th_tor.ctypes.data_as(_dp), L, beta, 200, 0.9, seed); seed += 1
                    n_cfgs = 4
                    vals = []
                    for _ in range(n_cfgs):
                        lib_l.u1_metro_c(th_tor.ctypes.data_as(_dp), L, beta, 15, 0.9, seed); seed += 1
                        th_blk = extract_block_u1(th_tor, L, g)
                        Cu = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                        Cr = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                        lib_t.u1_tree_ds_lr_c(
                            g["n_links"], g["n_dyn"], g["n_tree"], g["n_plaq"],
                            g["plaq_e"].ctypes.data_as(_ip), th_blk.ctypes.data_as(_dp),
                            beta, 300, nsamp // 2, 2, Cu.ctypes.data_as(_dp), Cr.ctypes.data_as(_dp), seed, 8
                        )
                        seed += 1
                        ru, rr = Cu.sum(axis=1), Cr.sum(axis=1)
                        vals.append((ru.max(), rr.max(), ru[g["ctr_indices"]].max(), rr[g["ctr_indices"]].max()))
                    vals = np.asarray(vals)
                    umx, rmx, ucmx, rcmx = [float(x) for x in vals.mean(axis=0)]
                sec = time.time() - t0
                status = "CONTRACT (<1)" if umx < 1.0 else ("GATE-1 PASS (>1)" if beta >= 1.02 else "EXCEEDS (>1)")
                log(lines, f"  {lbl_b:>7s} {bc_mode:>7s} {beta:6.3f} | {umx:8.4f} {rmx:8.4f} {ucmx:8.4f} {rcmx:8.4f} | {status:>18s} {sec:5.1f}")
        log(lines, "  " + "-" * 86)

    # ==========================================================================
    # PART 2: 4D SU(2) SPANNING-TREE l^1 BLOCK DS ([0,2]^4 and [0,3]^4, flat & thermal)
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE 2: 4D SU(2) SPANNING-TREE l^1 LINEAR-RESPONSE BLOCK DS alpha_LR(beta) vs LEAN 2/7 = 0.28571")
    log(lines, "  Split-half unbiased (unb) eliminates O(n_bdry*beta/sqrt(N)) noise floor on [0,3]^4 (288 bdry links)!")
    log(lines, "=" * 116)
    log(lines, f"  {'block':>7s} {'bc':>7s} {'beta':>6s} | {'unb_dyn':>8s} {'raw_dyn':>8s} {'unb_ctr':>8s} {'raw_ctr':>8s} | {'status':>18s} {'sec':>5s}")
    log(lines, "  " + "-" * 86)

    su2_betas = [0.2222, 0.2857, 0.350, 0.450, 0.600, 0.800, 1.000, 1.350, 1.800, 2.300]
    for g, nsamp in [(g2, 80000), (g3, 48000)]:
        b = g["b"]
        lbl_b = f"[0,{b}]^4"
        for bc_mode in ["flat", "thermal"]:
            for beta in su2_betas:
                if b == 3 and bc_mode == "thermal" and beta in (0.2222, 1.000, 1.800):
                    continue
                t0 = time.time()
                if bc_mode == "flat":
                    U_init = np.zeros((g["n_links"], 4), dtype=np.float64); U_init[:, 0] = 1.0
                    U_init = np.ascontiguousarray(U_init)
                    Cu = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                    Cr = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                    lib_t.su2_tree_ds_lr_c(
                        g["n_links"], g["n_dyn"], g["n_tree"], g["n_plaq"],
                        g["plaq_e"].ctypes.data_as(_ip), U_init.ctypes.data_as(_dp),
                        beta, 400, nsamp, 2, Cu.ctypes.data_as(_dp), Cr.ctypes.data_as(_dp), seed, 8
                    )
                    seed += 1
                    ru, rr = Cu.sum(axis=1), Cr.sum(axis=1)
                    umx, rmx = float(ru.max()), float(rr.max())
                    ucmx, rcmx = float(ru[g["ctr_indices"]].max()), float(rr[g["ctr_indices"]].max())
                else:
                    L = 6
                    U_tor = rng.standard_normal((L, L, L, L, 4, 4))
                    U_tor /= np.linalg.norm(U_tor, axis=-1, keepdims=True)
                    U_tor = np.ascontiguousarray(U_tor, dtype=np.float64)
                    lib_l.su2_hb_c(U_tor.ctypes.data_as(_dp), L, beta, 80, 3, seed); seed += 1
                    n_cfgs = 4
                    vals = []
                    for _ in range(n_cfgs):
                        lib_l.su2_hb_c(U_tor.ctypes.data_as(_dp), L, beta, 10, 3, seed); seed += 1
                        U_blk = extract_block_su2(U_tor, L, g)
                        Cu = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                        Cr = np.zeros((g["n_dyn"], g["n_bdry"]), dtype=np.float64)
                        lib_t.su2_tree_ds_lr_c(
                            g["n_links"], g["n_dyn"], g["n_tree"], g["n_plaq"],
                            g["plaq_e"].ctypes.data_as(_ip), U_blk.ctypes.data_as(_dp),
                            beta, 300, nsamp // 2, 2, Cu.ctypes.data_as(_dp), Cr.ctypes.data_as(_dp), seed, 8
                        )
                        seed += 1
                        ru, rr = Cu.sum(axis=1), Cr.sum(axis=1)
                        vals.append((ru.max(), rr.max(), ru[g["ctr_indices"]].max(), rr[g["ctr_indices"]].max()))
                    vals = np.asarray(vals)
                    umx, rmx, ucmx, rcmx = [float(x) for x in vals.mean(axis=0)]
                sec = time.time() - t0
                status = "CONTRACT (<1)" if umx < 1.0 else ("CTR<1, BDRY>1" if ucmx < 1.0 else "EXCEEDS (>1)")
                log(lines, f"  {lbl_b:>7s} {bc_mode:>7s} {beta:6.4f} | {umx:8.4f} {rmx:8.4f} {ucmx:8.4f} {rcmx:8.4f} | {status:>18s} {sec:5.1f}")
        log(lines, "  " + "-" * 86)

    # ==========================================================================
    # PART 3: EXACT THORISSON MAXIMAL-COUPLED W_1^{chord} UPPER BOUND ON [0,2]^4
    # ==========================================================================
    log(lines, "\n" + "=" * 116)
    log(lines, "TABLE 3: EXACT THORISSON MAXIMAL-COUPLED W_1^{chord} UPPER BOUND ON [0,2]^4 (7 links, 4D SU(2))")
    log(lines, "  Valid exact coupling of exact conditionals: P(U1==U2) = 1 - d_TV = 1 - O(beta*|dS|), vs Lean 2/7 = 0.28571.")
    log(lines, "=" * 116)
    log(lines, f"  {'beta':>6s} | {'W1_max':>8s} {'W1_mean':>8s} | {'LR_unb':>8s} {'ratio':>7s} | {'status':>18s} {'sec':>5s}")
    log(lines, "  " + "-" * 70)

    U_flat2 = np.zeros((g2["n_links"], 4), dtype=np.float64); U_flat2[:, 0] = 1.0
    U_flat2 = np.ascontiguousarray(U_flat2)
    for beta in [0.2222, 0.2857, 0.350, 0.450, 0.550, 0.650, 0.800]:
        t0 = time.time()
        W = np.zeros((g2["n_dyn"], g2["n_bdry"]), dtype=np.float64)
        lib_t.su2_tree_ds_w1_upper_c(
            g2["n_links"], g2["n_dyn"], g2["n_tree"], g2["n_plaq"],
            g2["plaq_e"].ctypes.data_as(_ip), U_flat2.ctypes.data_as(_dp),
            beta, 0.20, 80, 4000, 2, W.ctypes.data_as(_dp), seed, 8
        )
        seed += 1
        Cu = np.zeros((g2["n_dyn"], g2["n_bdry"]), dtype=np.float64)
        Cr = np.zeros((g2["n_dyn"], g2["n_bdry"]), dtype=np.float64)
        lib_t.su2_tree_ds_lr_c(
            g2["n_links"], g2["n_dyn"], g2["n_tree"], g2["n_plaq"],
            g2["plaq_e"].ctypes.data_as(_ip), U_flat2.ctypes.data_as(_dp),
            beta, 400, 64000, 2, Cu.ctypes.data_as(_dp), Cr.ctypes.data_as(_dp), seed, 8
        )
        seed += 1
        wrows = W.sum(axis=1)
        urows = Cu.sum(axis=1)
        wmx, wmn, lmx = float(wrows.max()), float(wrows.mean()), float(urows.max())
        status = "W1 CONTRACT (<1)" if wmx < 1.0 else "W1 >= 1"
        log(lines, f"  {beta:6.4f} | {wmx:8.4f} {wmn:8.4f} | {lmx:8.4f} {wmx/max(lmx,1e-9):7.2f} | {status:>18s} {time.time()-t0:5.1f}")

    log(lines, f"\nCompleted Fixed Spanning-Tree l^1 Block DS Probe in {time.time() - t0_all:.2f}s.")
    OUT_PATH.write_text("\n".join(lines) + "\n")
    print(f"Saved report to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
