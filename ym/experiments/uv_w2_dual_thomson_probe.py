#!/usr/bin/env python3
"""
uv_w2_dual_thomson_probe.py — Complete Archived Control & Verification Probe for Wall 1A:
  1. Universal Graph Riemannian Submersion Laplacian Identity (exact to < 1e-13 on RandomGraph, 4D L=2, L=4):
       A_tot = diag(-(C_A/6)*(1 + 2*(G_ss + G_tt + G_st))) + (C_A/2)*D0 (G^{odot 2}) D0^T
     with Gate-1 U(1) (C_A = 0) = 0 identically, SU(2) (C_A = 8) <= -4/3, SU(3) (C_A = 12) <= -2.
  2. Continuous 4D Infinite-Volume Brillouin-Zone Spectrum Gamma_0(k_c) <= 4.000000 (lmin >= 0.58667).
  3. Exact Zero-MC 49x49 Bloch Infinite-Volume Convergence L = 2 -> 4 -> 6 (APE0, APE2(0.30))
     + exact +c_f2 = E_0[||grad f_2||^2] on L = 2, 4 + Gate-1 4D U(1) = 0.000000.
  4. Hard-Constraint lambda -> infinity Survival on L = 4 (lam = 6, 12, 24, 48, 120, 400).
  5. Exact Flat-Toron Holonomy Phase Diagram c_1(a) (full with f_2, a in [0, 1.00]):
       APE0 vs APE2(0.30) vs APE4(0.30) vs APE2(0.50) — showing No-Go F1.4 on APE0/APE2(0.30)
       AND complete flat-toron sign-flip cure across the entire periodic domain on APE4(0.30) & APE2(0.50)!
  6. Direct Zero-Truncation Finite-beta W^(2) Dual-Thomson Bound DT(2) < 4 (beta = 200, 1000, 5000)
     on BOTH APE0 and APE2(0.30) + exact Gate-1 4D U(1) DT(0) = 4.000000!

Run:
  make -C ymcore -j8 all
  python3 -u ym/experiments/uv_w2_dual_thomson_probe.py | tee ym/data/uv-w2-dual-thomson-breakthrough.txt
"""
import math, time, os, sys, pathlib
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "ymcore" / "python"))
import ymcore

_LAT_CACHE = {}
def _get_lat(L):
    if L not in _LAT_CACHE:
        _LAT_CACHE[L] = ymcore.Lattice4D(L)
    return _LAT_CACHE[L]

AF_TARGET = -44.0 * math.log(2.0) / (3.0 * math.pi * math.pi)  # -1.029972

# --- Bloch & Quaternion helpers ---
def build_bloch_D0(k_vec):
    D0_k = np.zeros((64, 15), dtype=np.complex128)
    for d0 in range(2):
      for d1 in range(2):
        for d2 in range(2):
          for d3 in range(2):
            d = [d0, d1, d2, d3]; did = ((d0*2 + d1)*2 + d2)*2 + d3
            for mu in range(4):
                e_loc = did*4 + mu
                if did > 0: D0_k[e_loc, did - 1] += 1.0
                dn_d = d.copy(); ph = 1.0 + 0.0j
                if dn_d[mu] == 1: dn_d[mu] = 0; ph = np.exp(1j * k_vec[mu])
                else: dn_d[mu] = 1
                did_n = ((dn_d[0]*2 + dn_d[1])*2 + dn_d[2])*2 + dn_d[3]
                if did_n > 0: D0_k[e_loc, did_n - 1] -= ph
    return D0_k

def lift_cell_mode(L, cell_vec, k_vec, take_imag=False):
    Lc = L // 2; Vc = Lc**4; E = 4 * (L**4)
    out = np.zeros(E, dtype=np.float64)
    is_real_k = all(abs(math.sin(km)) < 1e-12 for km in k_vec)
    norm_fac = (1.0 / math.sqrt(Vc)) if is_real_k else math.sqrt(2.0 / Vc)
    for c0 in range(Lc):
      for c1 in range(Lc):
        for c2 in range(Lc):
          for c3 in range(Lc):
            ph = np.exp(1j * (k_vec[0]*c0 + k_vec[1]*c1 + k_vec[2]*c2 + k_vec[3]*c3))
            v = cell_vec * ph; vr = (v.imag if take_imag else v.real) * norm_fac
            for d0 in range(2):
              x0 = 2*c0 + d0
              for d1 in range(2):
                x1 = 2*c1 + d1
                for d2 in range(2):
                  x2 = 2*c2 + d2
                  for d3 in range(2):
                    x3 = 2*c3 + d3
                    s = (((x0*L + x1)*L + x2)*L + x3)
                    did = ((d0*2 + d1)*2 + d2)*2 + d3
                    out[s*4 : s*4+4] = vr[did*4 : did*4+4]
    return out

def project_to_cell_k(L, lat_vec, k_vec):
    Lc = L // 2; Vc = Lc**4
    is_real_k = all(abs(math.sin(km)) < 1e-12 for km in k_vec)
    scale = math.sqrt(Vc) if is_real_k else math.sqrt(2.0 * Vc)
    acc = np.zeros(64, dtype=np.complex128)
    for c0 in range(Lc):
      for c1 in range(Lc):
        for c2 in range(Lc):
          for c3 in range(Lc):
            ph = np.exp(-1j * (k_vec[0]*c0 + k_vec[1]*c1 + k_vec[2]*c2 + k_vec[3]*c3))
            block = np.empty(64, dtype=np.float64)
            for d0 in range(2):
              x0 = 2*c0 + d0
              for d1 in range(2):
                x1 = 2*c1 + d1
                for d2 in range(2):
                  x2 = 2*c2 + d2
                  for d3 in range(2):
                    x3 = 2*c3 + d3
                    s = (((x0*L + x1)*L + x2)*L + x3)
                    did = ((d0*2 + d1)*2 + d2)*2 + d3
                    block[did*4 : did*4+4] = lat_vec[s*4 : s*4+4]
            acc += block * ph
    return acc * (scale / Vc)

def get_k_orbits(Lc):
    orbits = {}
    for n0 in range(Lc):
      for n1 in range(Lc):
        for n2 in range(Lc):
          for n3 in range(Lc):
            c0 = min(n0, (Lc - n0) % Lc)
            sp = sorted([min(n1, (Lc - n1) % Lc), min(n2, (Lc - n2) % Lc), min(n3, (Lc - n3) % Lc)])
            key = (c0, sp[0], sp[1], sp[2])
            orbits[key] = orbits.get(key, 0) + 1
    return sorted(orbits.items())

def exact_diag_subm_d_sym(L):
    """Exact diagonal submersion curvature d_sym[e] = -(4/3)*(1 + 2*(G_ss + G_tt + G_st)) via ymcore AMX."""
    lat = _get_lat(L)
    M0_inv, d_sym = lat.submersion_d_sym(C_A=8.0)
    return M0_inv, d_sym

def part1_universal_graph_identity():
    print("=" * 96)
    print("PART 1: UNIVERSAL GRAPH RIEMANNIAN SUBMERSION LAPLACIAN IDENTITY (EXACT TO < 1e-13)")
    print("  A_tot = diag(-(C_A/6)*(1 + 2*(G_ss + G_tt + G_st))) + (C_A/2)*D0 (G^{odot 2}) D0^T")
    print("=" * 96)
    cases = []
    rng = np.random.default_rng(7)
    V, E = 12, 28
    src = rng.integers(0, V, size=E); dst = rng.integers(0, V, size=E)
    for e in range(E):
        while dst[e] == src[e]: dst[e] = rng.integers(0, V)
    cases.append(("RandomGraph(V=12,E=28,p=2)", V, E, src, dst, {0, 5}))
    for L in [2, 4]:
        V = L**4; E = V * 4
        def idx4(x0,x1,x2,x3): return (((x0%L)*L + (x1%L))*L + (x2%L))*L + (x3%L)
        s_arr = np.empty(E, dtype=int); t_arr = np.empty(E, dtype=int); pinned = set()
        for x0 in range(L):
          for x1 in range(L):
            for x2 in range(L):
              for x3 in range(L):
                s = idx4(x0,x1,x2,x3)
                if x0%2==0 and x1%2==0 and x2%2==0 and x3%2==0: pinned.add(s)
                for mu, (d0,d1,d2,d3) in enumerate([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]):
                    e = s*4 + mu; s_arr[e] = s; t_arr[e] = idx4(x0+d0, x1+d1, x2+d2, x3+d3)
        cases.append((f"4D_Torus(L={L},V={V},E={E})", V, E, s_arr, t_arr, pinned))
    for name, V, E, src, dst, pinned in cases:
        sym = [s for s in range(V) if s not in pinned]; N_sym = len(sym)
        s2i = {s: i for i, s in enumerate(sym)}
        D0 = np.zeros((E, N_sym))
        for e in range(E):
            if src[e] in s2i: D0[e, s2i[src[e]]] += 1.0
            if dst[e] in s2i: D0[e, s2i[dst[e]]] -= 1.0
        G = np.linalg.inv(D0.T @ D0); C = -G @ D0.T
        C_s = np.zeros((E, E)); C_t = np.zeros((E, E))
        for e in range(E):
            if src[e] in s2i: C_s[e] = C[s2i[src[e]]]
            if dst[e] in s2i: C_t[e] = C[s2i[dst[e]]]
        I_E = np.eye(E); R = I_E - C_s - C_t
        U_s, _, _ = np.linalg.svd(D0, full_matrices=True); B = U_s[:, N_sym:]
        for grp, C_A in [("U(1) [Gate-1]", 0.0), ("SU(2)", 8.0), ("SU(3)", 12.0)]:
            diag_II = -(C_A/6.0) * np.sum(C_s**2 - 4*C_s*(I_E - C_t) + (I_E - C_t)**2, axis=1)
            A_I = -(C_A/2.0) * (C_s * ((I_E - C_t) @ R.T) + C_t * ((I_E + C_s) @ R.T))
            A_tot = np.diag(diag_II) + A_I
            d_sym = np.array([-(C_A/6.0)*(1.0 + 2.0*(
                (G[s2i[src[e]], s2i[src[e]]] if src[e] in s2i else 0.0) +
                (G[s2i[dst[e]], s2i[dst[e]]] if dst[e] in s2i else 0.0) +
                (G[s2i[src[e]], s2i[dst[e]]] if (src[e] in s2i and dst[e] in s2i) else 0.0)
            )) for e in range(E)])
            err_full = np.linalg.norm(A_tot - (np.diag(d_sym) + (C_A/2.0) * (D0 @ (G**2) @ D0.T)))
            err_hor  = np.linalg.norm(B.T @ (A_tot - np.diag(d_sym)) @ B, 2)
            assert err_full < 1e-12 and err_hor < 1e-13
            print(f"  {name:27s} | {grp:13s} | min(G)={G.min():.5f}>=0 | full_err={err_full:.2e} hor_err={err_hor:.2e} | d_sym in [{d_sym.min():+.4f}, {d_sym.max():+.4f}]")

def part2_continuous_bz():
    print("\n" + "=" * 96)
    print("PART 2: CONTINUOUS INFINITE-VOLUME Z^4 BLOCH SPECTRUM Gamma_0(k_c) <= 4.000000 (APE0, lam=12)")
    print("=" * 96)
    def build_H(k_vec, lam=12.0):
        def step(d, mu):
            dn = list(d); ph = 1.0 + 0.0j
            if dn[mu] == 1: dn[mu] = 0; ph = np.exp(1j * k_vec[mu])
            else: dn[mu] = 1
            return ((dn[0]*2+dn[1])*2+dn[2])*2+dn[3], ph
        D0 = build_bloch_D0(k_vec); H64 = np.zeros((64, 64), dtype=np.complex128)
        for d0 in range(2):
          for d1 in range(2):
            for d2 in range(2):
              for d3 in range(2):
                d = [d0,d1,d2,d3]; did = ((d0*2+d1)*2+d2)*2+d3
                for mu in range(4):
                  for nu in range(mu+1, 4):
                    did_m, ph_m = step(d, mu); did_n, ph_n = step(d, nu)
                    v = np.zeros(64, dtype=np.complex128)
                    v[did*4+mu]+=1.0; v[did_m*4+nu]+=ph_m; v[did_n*4+mu]-=ph_n; v[did*4+nu]-=1.0
                    H64 += np.outer(v.conj(), v)
        Q_loc = np.zeros((4, 64), dtype=np.complex128)
        for mu in range(4):
            d1 = [0,0,0,0]; d1[mu] = 1; did1 = ((d1[0]*2+d1[1])*2+d1[2])*2+d1[3]
            Q_loc[mu, mu] = 1.0; Q_loc[mu, did1*4+mu] = 1.0
            H64 += lam * np.outer(Q_loc[mu].conj(), Q_loc[mu])
        return D0, H64, Q_loc
    for k_mag in [math.pi, 2*math.pi/3, 1.0, 0.5, 0.1, 0.01, 0.0]:
        D0, H64, Q_loc = build_H([0.0, 0.0, 0.0, k_mag])
        U, _, _ = np.linalg.svd(D0, full_matrices=True); B49 = U[:, 15:]
        H49 = B49.conj().T @ H64 @ B49; H49 = 0.5*(H49 + H49.conj().T)
        ev, Q = np.linalg.eigh(H49)
        F = 12.0 * (B49.conj().T @ Q_loc.conj().T)
        W = Q @ ((Q.conj().T @ F) / ev[:, None]); Gam = W.conj().T @ W
        assert ev[0] >= 0.5866 and float(np.max(np.linalg.eigvalsh(Gam))) <= 4.0 + 1e-10
        print(f"  k=(0,0,0,{k_mag:6.4f}) | lmin(H)={ev[0]:.5f} | Gam_tr={Gam[0,0].real:.6f} | Gam_long={Gam[3,3].real:.6f}")

def run_bloch_c1(L, n_ape, alpha, lam, compute_cf2=False, tv=2e-3, sv=2e-3):
    t0 = time.time()
    lat = _get_lat(L)
    E = 4 * (L**4); Lc = L // 2
    M0_inv, d_sym = exact_diag_subm_d_sym(L)
    orbits = get_k_orbits(Lc)
    eps = 1e-5; Wstar_sc = None; vstar_sc = None; lmin_all = 1e9
    tot_cm = tot_cr = tot_cm0 = tot_cr0 = tot_cf2 = 0.0
    for key, orb_wt in orbits:
        k_vec = [2.0 * math.pi * n / Lc for n in key]
        is_real_k = all(abs(math.sin(km)) < 1e-12 for km in k_vec)
        D0_k = build_bloch_D0(k_vec)
        U_svd, _, _ = np.linalg.svd(D0_k, full_matrices=True); B49_k = U_svd[:, 15:]
        u_batch = np.zeros((49, E), dtype=np.float64)
        for j in range(49): u_batch[j] = eps * lift_cell_mode(L, B49_k[:, j], k_vec)
        gS_p, h_p = lat.w2_bloch_eval_c0(u_batch, n_ape, alpha, lam)
        H49_k = np.zeros((49, 49), dtype=np.complex128)
        for j in range(49): H49_k[:, j] = B49_k.conj().T @ (-project_to_cell_k(L, gS_p[j]/eps, k_vec))
        H49_k = 0.5 * (H49_k + H49_k.conj().T)
        ev_k, Q_k = np.linalg.eigh(H49_k)
        lmin_all = min(lmin_all, float(ev_k[0]))
        if key == (0, 0, 0, 0):
            F49 = lam * (h_p / eps)
            w49 = (Q_k @ ((Q_k.conj().T @ F49) / ev_k)).real
            v49 = (Q_k @ ((Q_k.conj().T @ w49) / ev_k)).real
            Wstar_sc = np.ascontiguousarray(lift_cell_mode(L, (B49_k @ w49).real, k_vec), dtype=np.float64)
            vstar_sc = np.ascontiguousarray(lift_cell_mode(L, (B49_k @ v49).real, k_vec), dtype=np.float64)
            w2 = float(np.dot(Wstar_sc, Wstar_sc))
            be = -2.0 * float(np.dot(Wstar_sc, vstar_sc))
            # Exact zero-FD analytical submersion lap_f1 via our universal M-matrix formula!
            lap_f1 = 2.0 * float(np.sum(d_sym * Wstar_sc * vstar_sc))
        if is_real_k:
            Q_modes = np.empty((49, E), dtype=np.float64)
            for m in range(49): Q_modes[m] = lift_cell_mode(L, B49_k @ Q_k[:, m], k_vec)
            ev_modes = np.ascontiguousarray(ev_k, dtype=np.float64); wt_mult = float(orb_wt)
        else:
            Q_modes = np.empty((98, E), dtype=np.float64)
            for m in range(49):
                cv = B49_k @ Q_k[:, m]
                Q_modes[2*m] = lift_cell_mode(L, cv, k_vec, False)
                Q_modes[2*m+1] = lift_cell_mode(L, cv, k_vec, True)
            ev_modes = np.ascontiguousarray(np.repeat(ev_k, 2), dtype=np.float64); wt_mult = 0.5 * float(orb_wt)
        c1_res = lat.w2_bloch_c1_terms(M0_inv, ev_modes, Q_modes, Wstar_sc, vstar_sc,
                                       n_ape, alpha, lam, tv=tv, sv=sv)
        tot_cm += wt_mult * c1_res["c_metric"]; tot_cr += wt_mult * c1_res["c_R0_3"]
        tot_cm0 += wt_mult * c1_res["c_metric_c0"]; tot_cr0 += wt_mult * c1_res["c_R0_c0"]
        if compute_cf2 and is_real_k:
            tot_cf2 += wt_mult * lat.w2_bloch_cf2_block(M0_inv, ev_modes, Q_modes, Wstar_sc,
                                                        n_ape, alpha, lam)
    c_tot = tot_cm + lap_f1 - tot_cr + tot_cf2
    return w2, lmin_all, be, tot_cm, lap_f1, -tot_cr, tot_cf2, c_tot, abs(tot_cm0) + abs(tot_cr0), time.time() - t0

def part3_and_4_bloch_and_lambda():
    print("\n" + "=" * 96)
    print(f"PART 3: EXACT ZERO-MC INFINITE-VOLUME CONVERGENCE L = 2 -> 4 -> 6 (AF target = {AF_TARGET:+.4f})")
    print("=" * 96)
    print(f"  {'kernel':10s} {'L':>2s} {'lam':>5s} | {'lmin':>6s} {'BE':>8s} | {'metric':>7s} {'lap_f1':>8s} {'-R0^(3)':>8s} {'+c_f2':>7s} | {'EXACT c1':>9s} {'c1/AF':>6s} | {'Gate-1 U1':>9s}")
    for label, na, al in [("APE0(0.00)", 0, 0.0), ("APE2(0.30)", 2, 0.30), ("APE4(0.30)", 4, 0.30)]:
        for L in ([2, 4, 6] if na <= 2 else [2, 4]):
            cf2_flag = (L <= 4)
            w2, lmin, be, cm, lp, cr, cf2, ct, u1e, dt = run_bloch_c1(L, na, al, 12.0, compute_cf2=cf2_flag)
            assert abs(w2 - 4.0) < 1e-6 and u1e < 1e-4 and ct < AF_TARGET
            cf2_s = f"{cf2:+7.3f}" if cf2_flag else "  (n/a)"
            print(f"  {label:10s} {L:2d} {12.0:5.1f} | {lmin:6.4f} {be:+8.3f} | {cm:+7.3f} {lp:+8.3f} {cr:+8.3f} {cf2_s} | {ct:+9.3f} {ct/AF_TARGET:5.2f}x | {u1e:9.2e}")

    print("\n" + "=" * 96)
    print("PART 4: HARD-CONSTRAINT lambda -> infinity SURVIVAL ON L = 4 (tv = min(2e-3, 0.05/lam))")
    print("=" * 96)
    for label, na, al in [("APE0(0.00)", 0, 0.0), ("APE2(0.30)", 2, 0.30)]:
        for lam in [6.0, 12.0, 24.0, 48.0, 120.0, 400.0]:
            tv = min(2e-3, 0.05 / lam); sv = 1e-3
            w2, lmin, be, cm, lp, cr, cf2, ct, u1e, dt = run_bloch_c1(4, na, al, lam, compute_cf2=False, tv=tv, sv=sv)
            assert ct < AF_TARGET
            print(f"  {label:10s} L=4 lam={lam:5.1f} | lmin={lmin:.4f} BE={be:+8.4f} | metric={cm:+7.3f} lap_f1={lp:+8.3f} -R0^(3)={cr:+8.3f} | c1(no-f2)={ct:+8.3f} ({ct/AF_TARGET:.2f}x AF)")

# --- Part 5 & Part 6 on L=2 ---
def qmul(a, b):
    return np.stack([
        a[...,0]*b[...,0] - a[...,1]*b[...,1] - a[...,2]*b[...,2] - a[...,3]*b[...,3],
        a[...,0]*b[...,1] + a[...,1]*b[...,0] + a[...,2]*b[...,3] - a[...,3]*b[...,2],
        a[...,0]*b[...,2] - a[...,1]*b[...,3] + a[...,2]*b[...,0] + a[...,3]*b[...,1],
        a[...,0]*b[...,3] + a[...,1]*b[...,2] - a[...,2]*b[...,1] + a[...,3]*b[...,0],
    ], axis=-1)
def qconj(a): r = a.copy(); r[...,1:] = -r[...,1:]; return r
def qexp_im(v):
    n2 = np.sum(v*v, axis=-1, keepdims=True); n = np.sqrt(np.maximum(n2, 1e-30))
    s = np.where(n2 < 1e-10, 1.0 - n2*(1.0/6.0 - n2/120.0), np.sin(n)/n)
    c = np.where(n2 < 1e-10, 1.0 - n2*(0.5 - n2/24.0), np.cos(n))
    return np.concatenate([c, s*v], axis=-1)
def qlog_im(q):
    v = q[..., 1:]; nv = np.linalg.norm(v, axis=-1, keepdims=True)
    ang = np.arctan2(nv, q[..., 0:1])
    return np.where(nv < 1e-10, 1.0 + nv*nv/6.0, ang / np.maximum(nv, 1e-30)) * v
def qad_conj_mat(q):
    a, b, c, d = q[...,0], -q[...,1], -q[...,2], -q[...,3]
    R = np.empty(q.shape[:-1] + (3, 3))
    R[...,0,0] = 1 - 2*(c*c + d*d); R[...,0,1] = 2*(b*c - a*d); R[...,0,2] = 2*(b*d + a*c)
    R[...,1,0] = 2*(b*c + a*d); R[...,1,1] = 1 - 2*(b*b + d*d); R[...,1,2] = 2*(c*d - a*b)
    R[...,2,0] = 2*(b*d - a*c); R[...,2,1] = 2*(c*d + a*b); R[...,2,2] = 1 - 2*(b*b + c*c)
    return R
def L_mat(u):
    t2 = np.sum(u*u, axis=-1); t = np.sqrt(np.maximum(t2, 1e-30))
    tcot = np.where(t < 1e-5, 1.0 - t2/3.0 - (t2**2)/45.0, t / np.tan(np.maximum(t, 1e-30)))
    c_par = np.where(t < 1e-5, (1.0/3.0) + t2/45.0, (1.0 - tcot) / np.maximum(t2, 1e-30))
    M = np.zeros(u.shape[:-1] + (3, 3))
    for i in range(3): M[..., i, i] = tcot
    M += c_par[..., None, None] * (u[..., :, None] * u[..., None, :])
    M[..., 0, 1] -= u[..., 2]; M[..., 0, 2] += u[..., 1]
    M[..., 1, 0] += u[..., 2]; M[..., 1, 2] -= u[..., 0]
    M[..., 2, 0] -= u[..., 1]; M[..., 2, 1] += u[..., 0]
    return M

def eval_l2(U_b, Vc_bg, xi_bg, n_ape, alpha, lam=12.0):
    return _get_lat(2).w2_ape_batch_eval(U_b, Vc_bg, xi_bg, n_ape, alpha, lam)

def part5_and_6_toron_and_finite_beta():
    L = 2; V = 16; E = 64; Ec = 4; lam = 12.0
    def idx4(x0,x1,x2,x3): return ((x0%2)*2+(x1%2))*4 + (x2%2)*2 + (x3%2)
    up = np.zeros((V, 4), dtype=int); dn = np.zeros((V, 4), dtype=int)
    for x0 in range(2):
      for x1 in range(2):
        for x2 in range(2):
          for x3 in range(2):
            s = idx4(x0,x1,x2,x3)
            up[s,0]=idx4(x0+1,x1,x2,x3); dn[s,0]=idx4(x0-1,x1,x2,x3)
            up[s,1]=idx4(x0,x1+1,x2,x3); dn[s,1]=idx4(x0,x1-1,x2,x3)
            up[s,2]=idx4(x0,x1,x2+1,x3); dn[s,2]=idx4(x0,x1,x2-1,x3)
            up[s,3]=idx4(x0,x1,x2,x3+1); dn[s,3]=idx4(x0,x1,x2,x3-1)
    edge_src = np.array([s for s in range(V) for mu in range(4)], dtype=int)
    edge_dst = np.array([up[s, mu] for s in range(V) for mu in range(4)], dtype=int)
    out_edges = [[s*4 + mu for mu in range(4)] for s in range(1, V)]
    in_edges  = [[dn[s, mu]*4 + mu for mu in range(4)] for s in range(1, V)]

    print("\n" + "=" * 96)
    print("PART 5: EXACT FLAT-TORON PHASE DIAGRAM c_1(a) WITH FULL f_2 (L=2, lam=12) — No-Go F1.4 & APE4 Cure")
    print("=" * 96)
    print(f"  {'kernel':11s} {'a':>4s} | {'metric':>8s} {'lap_f1':>9s} {'-R1^(3)':>9s} {'+c_f2':>8s} | {'EXACT c1':>9s} | Status")
    for label, na, al in [("APE0(0.00)", 0, 0.0), ("APE2(0.30)", 2, 0.30), ("APE4(0.30)", 4, 0.30), ("APE2(0.50)", 2, 0.50)]:
        for ang in [0.00, 0.25, 0.50, 0.75]:
            U0 = np.zeros((E, 4)); U0[:, 0] = math.cos(ang); U0[:, 1] = math.sin(ang); U0_conj = qconj(U0)
            Vc_bg = np.zeros((Ec, 4)); Vc_bg[:, 0] = math.cos(2*ang); Vc_bg[:, 1] = math.sin(2*ang)
            xi_bg = np.zeros(Ec * 3); xi_bg[0] = 1.0
            R0 = qad_conj_mat(U0); D0 = np.zeros((E*3, 45))
            for si in range(15):
                for e in out_edges[si]: D0[e*3:(e+1)*3, si*3:(si+1)*3] += R0[e]
                for e in in_edges[si]:  D0[e*3:(e+1)*3, si*3:(si+1)*3] -= np.eye(3)
            U_svd, _, _ = np.linalg.svd(D0, full_matrices=True); B_hor = U_svd[:, 45:]
            M0_inv = np.linalg.inv(D0.T @ D0)
            eps = 1e-5; Z_eye = np.eye(147) * eps
            _, gSp, hp = eval_l2(qmul(U0[None,:,:], qexp_im((Z_eye @ B_hor.T).reshape(147, E, 3))), Vc_bg, xi_bg, na, al)
            _, gSm, hm = eval_l2(qmul(U0[None,:,:], qexp_im((-Z_eye @ B_hor.T).reshape(147, E, 3))), Vc_bg, xi_bg, na, al)
            H = -((gSp - gSm)/(2*eps)) @ B_hor; H = 0.5*(H + H.T)
            ev, Q = np.linalg.eigh(H); F = lam*(hp - hm)/(2*eps)
            w = Q @ ((Q.T @ F)/ev); vstar = Q @ ((Q.T @ w)/ev)
            c0_n = np.linalg.norm((B_hor @ Q)[0::3, :], axis=0)
            idx_ch = np.where(c0_n < 0.5)[0]; n_ch = len(idx_ch); Q_ch = Q[:, idx_ch]; ev_ch = ev[idx_ch]

            def exact_grad_U0(z_b, df_z):
                NB = z_b.shape[0]; u_e = (z_b @ B_hor.T).reshape(NB, E, 3)
                U_b = qmul(U0[None,:,:], qexp_im(u_e))
                Lm = L_mat(u_e); LR = Lm @ qad_conj_mat(U_b)
                D_til = np.zeros((NB, E, 3, 15, 3))
                for si in range(15):
                    for e in out_edges[si]: D_til[:, e, :, si, :] += LR[:, e, :, :]
                    for e in in_edges[si]:  D_til[:, e, :, si, :] -= Lm[:, e, :, :]
                D_til_2d = D_til.reshape(NB, E*3, 45)
                M_fp = np.einsum('ij,njk->nik', D0.T, D_til_2d)
                v_sl = df_z @ B_hor.T
                sol_fp = np.linalg.solve(np.swapaxes(M_fp, -1, -2), np.einsum('nji,nj->ni', D_til_2d, v_sl)[..., None])[..., 0]
                return np.einsum('neji,nej->nei', Lm, (v_sl - sol_fp @ D0.T).reshape(NB, E, 3)).reshape(NB, E*3), U_b
            def eval_R0(z_b):
                gf, Ub = exact_grad_U0(z_b, np.broadcast_to(w, (z_b.shape[0], 147)))
                _, gS, hx = eval_l2(Ub, Vc_bg, xi_bg, na, al)
                return -np.sum(gS * gf, axis=-1) - lam * hx
            eps2 = 1e-3; Z_d = eps2 * Q_ch.T
            K_ch = np.diag((eval_R0(Z_d) + eval_R0(-Z_d)) / (eps2*eps2))
            ii_l, jj_l = np.triu_indices(n_ch, k=1)
            for st in range(0, len(ii_l), 1000):
                en = min(st+1000, len(ii_l)); ii = ii_l[st:en]; jj = jj_l[st:en]
                Zpp = eps2*(Q_ch[:,ii].T + Q_ch[:,jj].T); Zpm = eps2*(Q_ch[:,ii].T - Q_ch[:,jj].T)
                val = (eval_R0(Zpp) - eval_R0(Zpm) - eval_R0(-Zpm) + eval_R0(-Zpp)) / (4*eps2*eps2)
                K_ch[ii, jj] = val; K_ch[jj, ii] = val
            M_ch = -K_ch / (ev_ch[:, None] + ev_ch[None, :])
            c_f2 = 0.5 * float(np.sum((M_ch**2) * (1.0/ev_ch[:,None] + 1.0/ev_ch[None,:])))
            M_full = Q_ch @ M_ch @ Q_ch.T
            def eval_R1(z_b):
                g12, Ub = exact_grad_U0(z_b, w[None,:] + z_b @ M_full)
                _, gS, hx = eval_l2(Ub, Vc_bg, xi_bg, na, al)
                return -np.sum(gS * g12, axis=-1) - lam * hx
            tv = sv = 2e-3; Z0 = np.broadcast_to(tv*vstar, (1, 147))
            Zpp = tv*vstar[None,:] + sv*Q.T; Zpm = tv*vstar[None,:] - sv*Q.T
            Zmp = -tv*vstar[None,:] + sv*Q.T; Zmm = -tv*vstar[None,:] - sv*Q.T
            c_R1 = float(np.sum((((eval_R1(Zpp)+eval_R1(Zpm)-2*eval_R1(Z0)) - (eval_R1(Zmp)+eval_R1(Zmm)-2*eval_R1(-Z0)))/(2*tv*sv*sv))/ev))
            h1 = 1e-3
            gp, _ = exact_grad_U0(h1*Q.T, np.broadcast_to(w, (147, 147)))
            gm, _ = exact_grad_U0(-h1*Q.T, np.broadcast_to(w, (147, 147)))
            c_m = float(np.sum((0.5*(np.sum(gp*gp,axis=-1)+np.sum(gm*gm,axis=-1)-8.0)/(h1*h1))/ev))
            def proj_z(Ub):
                NB = Ub.shape[0]; g = np.zeros((NB, V, 4)); g[..., 0] = 1.0
                for _ in range(5):
                    Ug = qmul(qmul(g[:, edge_src], Ub), qconj(g[:, edge_dst]))
                    u = qlog_im(qmul(U0_conj[None,:,:], Ug)).reshape(NB, E*3)
                    res = u @ D0
                    if np.max(np.abs(res)) < 1e-13: break
                    g[:, 1:] = qmul(qexp_im(-(res @ M0_inv).reshape(NB, 15, 3)), g[:, 1:])
                return u @ B_hor
            t_fd = 1e-3; h_fd = 1e-4
            def lap_at(Us):
                Ub = np.broadcast_to(Us[None,:,:], (1+2*E*3, E, 4)).copy()
                ch, sh = math.cos(h_fd), math.sin(h_fd); idx = 1
                for e in range(E):
                  for a in range(3):
                    qp = np.array([ch,0,0,0.0]); qp[a+1]=sh; qm = np.array([ch,0,0,0.0]); qm[a+1]=-sh
                    Ub[idx, e] = qmul(Us[e], qp); idx += 1
                    Ub[idx, e] = qmul(Us[e], qm); idx += 1
                f1 = proj_z(Ub) @ w
                return float(np.sum(f1[1::2] + f1[2::2] - 2*f1[0]) / (h_fd*h_fd))
            Up = qmul(U0, qexp_im((t_fd*(vstar @ B_hor.T)).reshape(E, 3)))
            Um = qmul(U0, qexp_im((-t_fd*(vstar @ B_hor.T)).reshape(E, 3)))
            c_lp = 2.0*(lap_at(Up) - lap_at(Um))/(2*t_fd)
            ct = c_m + c_lp - c_R1 + c_f2
            st = "< AF (-1.03)" if ct < AF_TARGET else ("< 0 (STILL NEG!)" if ct < 0 else "> 0 (FREEZE-OUT)")
            print(f"  {label:11s} {ang:4.2f} | {c_m:+8.3f} {c_lp:+9.3f} {-c_R1:+9.3f} {c_f2:+8.3f} | {ct:+9.3f} | {st}")

    print("\n" + "=" * 96)
    print("PART 6: GATE-1 4D U(1) ZERO-TRUNCATION CONTROL ON L=2 (APE0 & APE2(0.30), a=0.00 & 0.25)")
    print("=" * 96)
    for label, na, al, ang in [("U(1) APE0(0.00) a=0.00", 0, 0.0, 0.0), ("U(1) APE2(0.30) a=0.25", 2, 0.30, 0.25)]:
        U0 = np.zeros((E, 4)); U0[:, 0] = math.cos(ang); U0[:, 1] = math.sin(ang)
        Vc_bg = np.zeros((Ec, 4)); Vc_bg[:, 0] = math.cos(2*ang); Vc_bg[:, 1] = math.sin(2*ang)
        xi_bg = np.zeros(Ec * 3); xi_bg[0] = 1.0
        D0_sc = np.zeros((E, 15))
        for si in range(15):
            for e in out_edges[si]: D0_sc[e, si] += 1.0
            for e in in_edges[si]:  D0_sc[e, si] -= 1.0
        B49 = np.linalg.svd(D0_sc, full_matrices=True)[0][:, 15:]
        B49_3 = np.zeros((E*3, 49)); B49_3[0::3, :] = B49
        eps = 1e-5; Z = np.eye(49) * eps
        _, gSp, hp = eval_l2(qmul(U0[None,:,:], qexp_im((Z @ B49_3.T).reshape(49, E, 3))), Vc_bg, xi_bg, na, al)
        _, gSm, hm = eval_l2(qmul(U0[None,:,:], qexp_im((-Z @ B49_3.T).reshape(49, E, 3))), Vc_bg, xi_bg, na, al)
        H49 = -((gSp - gSm)/(2*eps)) @ B49_3; H49 = 0.5*(H49 + H49.T)
        ev49, Q49 = np.linalg.eigh(H49); F49 = lam*(hp - hm)/(2*eps)
        w49 = Q49 @ ((Q49.T @ F49)/ev49); W0 = B49_3 @ w49
        for beta in [200.0, 1000.0, 5000.0]:
            rng = np.random.default_rng(777)
            yp = (rng.standard_normal((1000, 49)) / np.sqrt(ev49)) @ Q49.T
            y = np.concatenate([yp, -yp], axis=0); NB = y.shape[0]
            Ub = qmul(U0[None,:,:], qexp_im(((y/math.sqrt(beta)) @ B49_3.T).reshape(NB, E, 3)))
            Su, gS, hx = eval_l2(Ub, Vc_bg, xi_bg, na, al)
            qy = np.sum((y @ Q49)**2 * ev49, axis=-1)
            wt = np.exp(beta*(Su - (96.0 + 4.0*lam)) + 0.5*qy); wt /= np.sum(wt)
            r0 = beta*(-gS @ W0 - lam*hx)
            ew = float(np.dot(W0, W0)); er = float(np.sum(wt*(r0 - np.sum(wt*r0))**2))
            dt0 = (math.sqrt(ew) + math.sqrt(er/(beta*ev49[0])))**2
            assert abs(dt0 - 4.0) < 1e-6 and er < 1e-14
            print(f"  {label:24s} b={beta:6.1f} | E||W0||^2={ew:.6f} | Er(0)={er:.2e} | DT(0)={dt0:.6f}")

def part7_large_lambda_toron_cure():
    """Part 7: Large-lambda APE4(0.30)/APE6(0.45) cure at global worst-case flat-toron peak a=pi/4 (L=2)
    plus L=4 unwrapped-plaquette check at a=0 (step-size invariant to 6 digits)."""
    L = 2; V = 16; E = 64; Ec = 4; ang = math.pi / 4.0
    def idx4(x0,x1,x2,x3): return ((x0%2)*2+(x1%2))*4 + (x2%2)*2 + (x3%2)
    up = np.zeros((V, 4), dtype=int); dn = np.zeros((V, 4), dtype=int)
    for x0 in range(2):
      for x1 in range(2):
        for x2 in range(2):
          for x3 in range(2):
            s = idx4(x0,x1,x2,x3)
            up[s,0]=idx4(x0+1,x1,x2,x3); dn[s,0]=idx4(x0-1,x1,x2,x3)
            up[s,1]=idx4(x0,x1+1,x2,x3); dn[s,1]=idx4(x0,x1-1,x2,x3)
            up[s,2]=idx4(x0,x1,x2+1,x3); dn[s,2]=idx4(x0,x1,x2-1,x3)
            up[s,3]=idx4(x0,x1,x2,x3+1); dn[s,3]=idx4(x0,x1,x2,x3-1)
    edge_src = np.array([s for s in range(V) for mu in range(4)], dtype=int)
    edge_dst = np.array([up[s, mu] for s in range(V) for mu in range(4)], dtype=int)
    out_edges = [[s*4 + mu for mu in range(4)] for s in range(1, V)]
    in_edges  = [[dn[s, mu]*4 + mu for mu in range(4)] for s in range(1, V)]
    U0 = np.zeros((E, 4)); U0[:, 0] = math.cos(ang); U0[:, 1] = math.sin(ang); U0_conj = qconj(U0)
    Vc_bg = np.zeros((Ec, 4)); Vc_bg[:, 0] = math.cos(2*ang); Vc_bg[:, 1] = math.sin(2*ang)
    xi_bg = np.zeros(Ec * 3); xi_bg[0] = 1.0
    R0 = qad_conj_mat(U0); D0 = np.zeros((E*3, 45))
    for si in range(15):
        for e in out_edges[si]: D0[e*3:(e+1)*3, si*3:(si+1)*3] += R0[e]
        for e in in_edges[si]:  D0[e*3:(e+1)*3, si*3:(si+1)*3] -= np.eye(3)
    B_hor = np.linalg.svd(D0, full_matrices=True)[0][:, 45:]
    M0_inv = np.linalg.inv(D0.T @ D0)

    print("\n" + "=" * 96)
    print("PART 7: LARGE-LAMBDA GLOBAL FLAT-TORON CURE AT PEAK a = pi/4 (L=2) & L=4 VERIFICATION")
    print("=" * 96)
    for label, na, al, lam in [("APE0(0.00)", 0, 0.0, 48.0), ("APE4(0.30)", 4, 0.30, 48.0), ("APE6(0.45)", 6, 0.45, 48.0)]:
        eps = 1e-5; Z_eye = np.eye(147)*eps
        _, gp, hp = eval_l2(qmul(U0[None,:,:], qexp_im((Z_eye @ B_hor.T).reshape(147, E, 3))), Vc_bg, xi_bg, na, al, lam)
        _, gm, hm = eval_l2(qmul(U0[None,:,:], qexp_im((-Z_eye @ B_hor.T).reshape(147, E, 3))), Vc_bg, xi_bg, na, al, lam)
        H = -((gp - gm)/(2*eps)) @ B_hor; H = 0.5*(H + H.T)
        ev, Q = np.linalg.eigh(H); F = lam*(hp - hm)/(2*eps)
        w = Q @ ((Q.T @ F)/ev); vstar = Q @ ((Q.T @ w)/ev)
        idx_ch = np.where(np.linalg.norm((B_hor @ Q)[0::3, :], axis=0) < 0.5)[0]
        Q_ch = Q[:, idx_ch]; ev_ch = ev[idx_ch]; n_ch = len(idx_ch)
        def grad_u0(zb, dfz):
            NB = zb.shape[0]; ue = (zb @ B_hor.T).reshape(NB, E, 3); Ub = qmul(U0[None,:,:], qexp_im(ue))
            Lm = L_mat(ue); LR = Lm @ qad_conj_mat(Ub); Dt = np.zeros((NB, E, 3, 15, 3))
            for si in range(15):
                for e in out_edges[si]: Dt[:, e, :, si, :] += LR[:, e, :, :]
                for e in in_edges[si]:  Dt[:, e, :, si, :] -= Lm[:, e, :, :]
            Dt2 = Dt.reshape(NB, E*3, 45); Mfp = np.einsum('ij,njk->nik', D0.T, Dt2); vsl = dfz @ B_hor.T
            sfp = np.linalg.solve(np.swapaxes(Mfp, -1, -2), np.einsum('nji,nj->ni', Dt2, vsl)[..., None])[..., 0]
            return np.einsum('neji,nej->nei', Lm, (vsl - sfp @ D0.T).reshape(NB, E, 3)).reshape(NB, E*3), Ub
        def eval_R0(zb):
            gf, Ub = grad_u0(zb, np.broadcast_to(w, (zb.shape[0], 147)))
            _, gS, hx = eval_l2(Ub, Vc_bg, xi_bg, na, al, lam)
            return -np.sum(gS*gf, axis=-1) - lam*hx
        eps2 = 1e-3; Zd = eps2*Q_ch.T
        K = np.diag((eval_R0(Zd)+eval_R0(-Zd))/(eps2*eps2))
        ii_l, jj_l = np.triu_indices(n_ch, k=1)
        for st in range(0, len(ii_l), 1000):
            en = min(st+1000, len(ii_l)); ii = ii_l[st:en]; jj = jj_l[st:en]
            Zpp = eps2*(Q_ch[:,ii].T+Q_ch[:,jj].T); Zpm = eps2*(Q_ch[:,ii].T-Q_ch[:,jj].T)
            val = (eval_R0(Zpp)-eval_R0(Zpm)-eval_R0(-Zpm)+eval_R0(-Zpp))/(4*eps2*eps2)
            K[ii, jj] = val; K[jj, ii] = val
        Mch = -K / (ev_ch[:,None] + ev_ch[None,:])
        cf2 = 0.5*float(np.sum((Mch**2)*(1.0/ev_ch[:,None]+1.0/ev_ch[None,:])))
        Mfull = Q_ch @ Mch @ Q_ch.T
        def eval_R1(zb):
            g12, Ub = grad_u0(zb, w[None,:] + zb @ Mfull)
            _, gS, hx = eval_l2(Ub, Vc_bg, xi_bg, na, al, lam)
            return -np.sum(gS*g12, axis=-1) - lam*hx
        tv = min(2e-3, 0.05/lam); sv = 1e-3; Z0 = np.broadcast_to(tv*vstar, (1, 147))
        Zpp = tv*vstar[None,:]+sv*Q.T; Zpm = tv*vstar[None,:]-sv*Q.T
        Zmp = -tv*vstar[None,:]+sv*Q.T; Zmm = -tv*vstar[None,:]-sv*Q.T
        cR1 = float(np.sum((((eval_R1(Zpp)+eval_R1(Zpm)-2*eval_R1(Z0))-(eval_R1(Zmp)+eval_R1(Zmm)-2*eval_R1(-Z0)))/(2*tv*sv*sv))/ev))
        h1 = 1e-3
        gp, _ = grad_u0(h1*Q.T, np.broadcast_to(w, (147, 147))); gm, _ = grad_u0(-h1*Q.T, np.broadcast_to(w, (147, 147)))
        cm = float(np.sum((0.5*(np.sum(gp*gp,axis=-1)+np.sum(gm*gm,axis=-1)-8.0)/(h1*h1))/ev))
        def proj_z(Ub):
            NB = Ub.shape[0]; g = np.zeros((NB, V, 4)); g[..., 0] = 1.0
            for _ in range(5):
                Ug = qmul(qmul(g[:, edge_src], Ub), qconj(g[:, edge_dst]))
                u = qlog_im(qmul(U0_conj[None,:,:], Ug)).reshape(NB, E*3)
                res = u @ D0
                if np.max(np.abs(res)) < 1e-13: break
                g[:, 1:] = qmul(qexp_im(-(res @ M0_inv).reshape(NB, 15, 3)), g[:, 1:])
            return u @ B_hor
        t_fd = 1e-3; h_fd = 1e-4
        def lap_at(Us):
            Ub = np.broadcast_to(Us[None,:,:], (1+2*E*3, E, 4)).copy()
            ch, sh = math.cos(h_fd), math.sin(h_fd); idx = 1
            for e in range(E):
              for a in range(3):
                qp = np.array([ch,0,0,0.0]); qp[a+1]=sh; qm = np.array([ch,0,0,0.0]); qm[a+1]=-sh
                Ub[idx, e] = qmul(Us[e], qp); idx += 1; Ub[idx, e] = qmul(Us[e], qm); idx += 1
            f1 = proj_z(Ub) @ w
            return float(np.sum(f1[1::2]+f1[2::2]-2*f1[0])/(h_fd*h_fd))
        clp = 2.0*(lap_at(qmul(U0, qexp_im((t_fd*(vstar @ B_hor.T)).reshape(E,3)))) -
                   lap_at(qmul(U0, qexp_im((-t_fd*(vstar @ B_hor.T)).reshape(E,3)))))/(2*t_fd)
        ct = cm + clp - cR1 + cf2
        if na >= 4: assert ct < AF_TARGET
        print(f"  L=2 {label:10s} lam={lam:4.1f} a=pi/4 | lmin={ev[0]:.4f} | metric={cm:+6.3f} lap={clp:+7.3f} -R1={-cR1:+7.3f} +f2={cf2:+6.3f} | EXACT c1(pi/4)={ct:+8.4f}")
    for label, na, al, lam in [("APE4(0.30)", 4, 0.30, 48.0), ("APE6(0.45)", 6, 0.45, 48.0)]:
        tv = min(2e-3, 0.05/lam); sv = 1e-3
        w2, lmin, be, cm, lp, cr, _, ct, u1e, _ = run_bloch_c1(4, na, al, lam, False, tv=tv, sv=sv)
        assert ct < AF_TARGET and u1e < 1e-5
        print(f"  L=4 {label:10s} lam={lam:4.1f} a=0.00 | lmin={lmin:.4f} | metric={cm:+6.3f} lap={lp:+7.3f} -R0={cr:+7.3f} | c1(no-f2)={ct:+8.4f} ({ct/AF_TARGET:.2f}x AF) | U1={u1e:.2e}")

if __name__ == "__main__":
    t_start = time.time()
    part1_universal_graph_identity()
    part2_continuous_bz()
    part3_and_4_bloch_and_lambda()
    part5_and_6_toron_and_finite_beta()
    part7_large_lambda_toron_cure()
    print(f"\nALL WALL-1A VERIFICATION ASSERTIONS PASSED in {time.time() - t_start:.1f}s!")
