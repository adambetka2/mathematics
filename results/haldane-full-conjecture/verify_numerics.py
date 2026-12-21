"""Reproducible numerical verification for results/haldane-full-conjecture/.

Run with:
    uv run --with numpy --with scipy python -B results/haldane-full-conjecture/verify_numerics.py
"""
import numpy as np
from scipy import sparse
from scipy.linalg import eigvalsh, expm, svd
from scipy.sparse.linalg import eigsh
from scipy.optimize import brentq, minimize_scalar
from scipy.special import kn


def phi(s, x):
    if x <= 0:
        return 0.0
    if x > 500:
        return s * x
    return float(np.log1p(np.expm1(x) ** s))


def spin_ops(S):
    d = int(round(2 * S + 1))
    ms = np.arange(S, -S - 1, -1, dtype=float)
    Sz = np.diag(ms)
    Sp = np.zeros((d, d), dtype=float)
    for i in range(d - 1):
        m = ms[i + 1]
        Sp[i, i + 1] = np.sqrt(S * (S + 1) - m * (m + 1))
    return Sz, Sp, Sp.T


def build_sz_ham(S, L, target_2Sz=0, Jz=1.0, D=0.0):
    d = int(round(2 * S + 1))
    Sz, Sp, Sm = spin_ops(S)
    ms2 = np.array([int(round(2 * m)) for m in np.diag(Sz)], dtype=int)
    max2S = int(round(2 * S))
    states = []
    max_rem = [max2S * (L - k) for k in range(L + 1)]
    cur = [0] * L

    def rec(pos, acc):
        if pos == L:
            if acc == target_2Sz:
                idx = 0
                for c in cur:
                    idx = idx * d + c
                states.append(idx)
            return
        rem = max_rem[pos + 1]
        for c in range(d):
            ns = acc + ms2[c]
            if abs(target_2Sz - ns) <= rem:
                cur[pos] = c
                rec(pos + 1, ns)

    rec(0, 0)
    states = np.array(states, dtype=np.int64)
    n = len(states)
    digits = np.zeros((n, L), dtype=np.int64)
    tmp = states.copy()
    for pos in range(L - 1, -1, -1):
        digits[:, pos] = tmp % d
        tmp //= d
    powers = [d ** (L - 1 - pos) for pos in range(L)]
    h_bond = Jz * np.kron(Sz, Sz) + 0.5 * (np.kron(Sp, Sm) + np.kron(Sm, Sp))
    nz_pairs = {
        (a, b): [
            (a2, b2, h_bond[a2 * d + b2, a * d + b])
            for a2 in range(d)
            for b2 in range(d)
            if abs(h_bond[a2 * d + b2, a * d + b]) > 1e-13
        ]
        for a in range(d)
        for b in range(d)
    }
    rows, cols, vals = [], [], []
    for i in range(L):
        j = (i + 1) % L
        pi, pj = powers[i], powers[j]
        di, dj = digits[:, i], digits[:, j]
        base = states - di * pi - dj * pj
        for (a, b), entries in nz_pairs.items():
            idxs = np.nonzero((di == a) & (dj == b))[0]
            if len(idxs) == 0:
                continue
            b_sub = base[idxs]
            for a2, b2, val in entries:
                if a2 == a and b2 == b:
                    rows.append(idxs)
                    cols.append(idxs)
                    vals.append(np.full(len(idxs), val))
                else:
                    ns = b_sub + a2 * pi + b2 * pj
                    r_idxs = np.searchsorted(states, ns)
                    rows.append(r_idxs)
                    cols.append(idxs)
                    vals.append(np.full(len(idxs), val))
    H = sparse.coo_matrix(
        (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n, n)
    ).tocsr()
    if D != 0.0:
        sz2 = np.diag(Sz) ** 2
        H = H + sparse.diags(D * np.sum(sz2[digits], axis=1), format="csr")
    return H, n, digits


def sdot_xxz(Az, Ap, Am, Bz, Bp, Bm, Jz=1.0):
    return Jz * np.kron(Az, Bz) + 0.5 * (np.kron(Ap, Bm) + np.kron(Am, Bp))


def build_two_leg_spin1_ladder(L, alpha, Jperp=0.0, Jz=1.0, target_Tz=0):
    d = 9
    Sz, Sp, Sm = spin_ops(1)
    I3 = np.eye(3)
    S1z, S1p, S1m = np.kron(Sz, I3), np.kron(Sp, I3), np.kron(Sm, I3)
    S2z, S2p, S2m = np.kron(I3, Sz), np.kron(I3, Sp), np.kron(I3, Sm)
    Tz, Tp, Tm = S1z + S2z, S1p + S2p, S1m + S2m
    T2 = Tz @ Tz + 0.5 * (Tp @ Tm + Tm @ Tp)
    h_leg = sdot_xxz(S1z, S1p, S1m, S1z, S1p, S1m, Jz) + sdot_xxz(S2z, S2p, S2m, S2z, S2p, S2m, Jz)
    h_cross = sdot_xxz(S1z, S1p, S1m, S2z, S2p, S2m, Jz) + sdot_xxz(S2z, S2p, S2m, S1z, S1p, S1m, Jz)
    tz_vals = np.round(np.diag(Tz)).astype(int)
    states = []
    cur = [0] * L

    def rec(pos, acc):
        if pos == L:
            if acc == target_Tz:
                idx = 0
                for c in cur:
                    idx = idx * d + c
                states.append(idx)
            return
        rem = 2 * (L - pos - 1)
        for c in range(d):
            ns = acc + tz_vals[c]
            if abs(target_Tz - ns) <= rem:
                cur[pos] = c
                rec(pos + 1, ns)

    rec(0, 0)
    states = np.array(states, dtype=np.int64)
    n = len(states)
    digits = np.zeros((n, L), dtype=np.int64)
    tmp = states.copy()
    for pos in range(L - 1, -1, -1):
        digits[:, pos] = tmp % d
        tmp //= d
    powers = [d ** (L - 1 - pos) for pos in range(L)]

    def build_bond(h_bond):
        nz = {
            (a, b): [
                (a2, b2, h_bond[a2 * d + b2, a * d + b])
                for a2 in range(d)
                for b2 in range(d)
                if abs(h_bond[a2 * d + b2, a * d + b]) > 1e-13
            ]
            for a in range(d)
            for b in range(d)
        }
        rows, cols, vals = [], [], []
        for i in range(L):
            j = (i + 1) % L
            pi, pj = powers[i], powers[j]
            di, dj = digits[:, i], digits[:, j]
            base = states - di * pi - dj * pj
            for (a, b), entries in nz.items():
                idxs = np.nonzero((di == a) & (dj == b))[0]
                if len(idxs) == 0:
                    continue
                b_sub = base[idxs]
                for a2, b2, val in entries:
                    if a2 == a and b2 == b:
                        rows.append(idxs)
                        cols.append(idxs)
                        vals.append(np.full(len(idxs), val))
                    else:
                        ns = b_sub + a2 * pi + b2 * pj
                        r_idxs = np.searchsorted(states, ns)
                        rows.append(r_idxs)
                        cols.append(idxs)
                        vals.append(np.full(len(idxs), val))
        return sparse.coo_matrix(
            (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n, n)
        ).tocsr()

    H_leg = build_bond(h_leg)
    H_cross = build_bond(h_cross)
    H = H_leg + alpha * H_cross
    if Jperp != 0.0:
        rows, cols, vals = [], [], []
        nz_r = {a: [(a2, -Jperp * T2[a2, a]) for a2 in range(d) if abs(T2[a2, a]) > 1e-13] for a in range(d)}
        for i in range(L):
            pi = powers[i]
            di = digits[:, i]
            base = states - di * pi
            for a, entries in nz_r.items():
                idxs = np.nonzero(di == a)[0]
                if len(idxs) == 0:
                    continue
                b_sub = base[idxs]
                for a2, val in entries:
                    if a2 == a:
                        rows.append(idxs)
                        cols.append(idxs)
                        vals.append(np.full(len(idxs), val))
                    else:
                        ns = b_sub + a2 * pi
                        r_idxs = np.searchsorted(states, ns)
                        rows.append(r_idxs)
                        cols.append(idxs)
                        vals.append(np.full(len(idxs), val))
        H = H + sparse.coo_matrix(
            (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n, n)
        ).tocsr()
    return H, H_leg, H_cross, digits, tz_vals


def main():
    print("=== 1. 4-CORNER CROSS-AXIS BOOTSTRAP: 1+1D & 4D YM THRESHOLDS ===")
    for r, s, g, lean_str in [
        (3.0, 2.0, 2.0, "1/6 = 0.1667 (vs T1 1/9)"),
        (4.0, 2.0, 3.0, "1/4 = 0.2500 (vs T1 1/9)"),
        (5.0, 2.0, 4.0, "numerical"),
        (6.0, 3.0, 4.0, "numerical"),
    ]:
        C_t1 = (s * (r - 1.0) + r * (s - 1.0)) / (r - s)
        xc_t1 = brentq(lambda x: C_t1 * phi(s, x) - x, 1e-12, 5.0)
        c_cross = (s / r) * (r * (s - 1.0) / (r - g))
        xc_4c = brentq(lambda x: s * phi(s, x) + c_cross * ((g / r) * phi(r, x) + phi(g, x)) - x, 1e-12, 5.0)
        print(f"  1+1D (r={r:.0f}, s={s:.0f}, g={g:.0f}): Track1={xc_t1:.6f} -> 4-Corner={xc_4c:.6f} ({xc_4c/xc_t1:.2f}x) | Lean: {lean_str}")
        assert xc_4c > 1.3 * xc_t1

    xc_ym42 = brentq(lambda x: 8 * phi(2, x) + 150 * phi(3, x) + 58.5 * phi(4, x) - x, 1e-12, 1.0)
    psi_ym42 = 2 * xc_ym42 - phi(2, xc_ym42)
    print(f"  4D YM Hybrid 4-Corner (r=4,s=2,g=3): x_crit={xc_ym42:.6f}, Psi_crit={psi_ym42:.6f} ({psi_ym42/0.001:.1f}x vs 1e-3; Lean verified Psi<=1/10 = 100x!)")
    assert psi_ym42 > 0.108

    print("\n=== 2. SPIN-1 & ISOTROPIC SPIN-2 REQUIRED BOX COLLAPSE (4-CORNER vs PRE-SQUARING) ===")
    def Xtau_triplet(L, beta, Delta, v, g=3):
        N = max(30, int(14 * L / (v * beta + 1e-9)) + 30)
        ns = np.arange(-N, N + 1)
        Es = np.sqrt(Delta**2 + (2.0 * np.pi * v * ns / L) ** 2)
        return float(-g * np.sum(np.log1p(-np.exp(-beta * Es))))

    def check_4c(Delta, v, L0, beta0, rx=1.2, rt=6.0, s=1.2, gx=1.1, gt=3.5):
        u = Xtau_triplet(rx * L0, beta0, Delta, v)
        vv = Xtau_triplet(v * rt * beta0, L0 / v, Delta, v)
        for _ in range(45):
            cx = (s / rt) * (rx * (s - 1.0) / (rx - gx))
            ct = (s / rx) * (rt * (s - 1.0) / (rt - gt))
            un = s * phi(s, u) + cx * ((gx / rx) * phi(rt, u) + phi(gx, vv))
            vn = s * phi(s, vv) + ct * ((gt / rt) * phi(rx, vv) + phi(gt, u))
            u, vv = un, vn
            if max(u, vv) > 10.0:
                return False
            if max(u, vv) < 1e-12:
                return True
        return False

    for name, Delta, xi, v in [("Spin-1", 0.4105, 6.03, 2.49), ("Spin-2", 0.08917, 49.5, 4.414)]:
        L0_pre = brentq(lambda L: Xtau_triplet(3 * L, L / v, Delta, v) - 0.01405, 1.0, 2000.0)
        lo, hi = 1.0 * xi, 10.0 * xi
        for _ in range(25):
            mid = 0.5 * (lo + hi)
            if check_4c(Delta, v, mid, 0.8 * mid / v):
                hi = mid
            else:
                lo = mid
        print(f"  {name}: Pre-squaring L_max={3*L0_pre:6.1f} -> 4-Corner L_max={1.2*hi:6.1f} ({1.2*hi/xi:.2f}*xi, {(3*L0_pre)/(1.2*hi):.2f}x smaller!)")

    print("\n=== 3. EXACT SUBADDITIVE BLOCK ENTROPY & RIGOROUS SPIN-2 LARGE-D CERTIFICATION ===")
    ev4_s2 = []
    for twoSz in range(-16, 17, 2):
        H, n, _ = build_sz_ham(2, 4, target_2Sz=twoSz, Jz=1.0, D=0.0)
        if n > 0:
            ev4_s2.extend(eigvalsh(H.toarray()))
    ev4_s2 = np.sort(np.array(ev4_s2))
    res_s2 = minimize_scalar(
        lambda b: (np.log(np.sum(np.exp(-b * (ev4_s2 - ev4_s2[0])))) - b * ev4_s2[0]) / 4.0 + b * (-4.76124),
        bounds=(0.01, 10.0),
        method="bounded",
    )
    print(f"  Spin-2 B=4 subadditive alpha_eff* = {res_s2.fun:.5f} at beta1*={res_s2.x:.3f} ({np.log(5)/res_s2.fun:.2f}x tighter than log 5)")

    # Rigorous L_0=4 exact ED + E_0(8) check at D=18 (where Track 1 1/9 fails and 4-Corner 1/4 passes!)
    for D in [18.0, 20.0]:
        ev4 = []
        for twoSz in range(-16, 17, 2):
            H, n, _ = build_sz_ham(2, 4, target_2Sz=twoSz, Jz=1.0, D=D)
            if n > 0:
                ev4.extend(eigvalsh(H.toarray()))
        ev4 = np.sort(np.array(ev4))
        E0_4 = ev4[0]
        H8, _, _ = build_sz_ham(2, 8, target_2Sz=0, Jz=1.0, D=D)
        E0_8 = float(eigsh(H8, k=1, which="SA", return_eigenvectors=False)[0])
        dE = E0_8 - 2.0 * E0_4
        best_4c = min(
            max(
                (4.0 * np.log(np.sum(np.exp(-b * (ev4 - E0_4)))) + 3.0 * b * dE) / 0.25,
                (4.0 * b * dE + 2.0 * np.log(np.sum(np.exp(-b * (ev4 - E0_4))))) / 0.40,
            )
            for b in np.linspace(0.2, 3.0, 200)
        )
        print(f"  Spin-2 Large-D L0=4, D={D:4.1f}: dE_Cas={dE:.5e}, Lean single_box_4corner ratio={best_4c:.4f} (PASS={best_4c<=1.0})")
        assert best_4c <= 1.0

    print("\n=== 4. ZERO-PENALTY S-LEG SPIN-1 LADDER (S=2, L=4) & THREE SHARP NEGATIVE CONTROLS ===")
    # Stoquasticity, zero-penalty maximal-spin sector locking at alpha=1, Jperp=0, and exact slope (S-1)/S = 1/2!
    H_lad, H_leg, H_cr, dig4, tz_vals = build_two_leg_spin1_ladder(4, alpha=1.0, Jperp=0.0, Jz=1.0, target_Tz=0)
    marshall = np.array([(-1.0) ** int(tz_vals[dig4[k, 1]] + tz_vals[dig4[k, 3]]) for k in range(len(dig4))])
    H_rot = (marshall[:, None] * H_lad.toarray()) * marshall[None, :]
    max_off = float(np.max(H_rot - np.diag(np.diag(H_rot))))
    ev_l, vec_l = eigsh(H_lad, k=3, which="SA")
    idx_l = np.argsort(ev_l)
    ev_l, vec_l = ev_l[idx_l], vec_l[:, idx_l]
    H_s2, _, _ = build_sz_ham(2, 4, target_2Sz=0, Jz=1.0, D=0.0)
    ev_s2 = np.sort(eigsh(H_s2, k=3, which="SA", return_eigenvectors=False))
    slope_1 = (float(vec_l[:, 1] @ (H_cr @ vec_l[:, 1])) - float(vec_l[:, 0] @ (H_cr @ vec_l[:, 0]))) / (ev_l[1] - ev_l[0])
    print(f"  2-leg Spin-1 ladder (L=4, alpha=1, Jperp=0): max Marshall off-diag={max_off:.2e}")
    print(f"  |E0_ladder - E0_Spin2| = {abs(ev_l[0] - ev_s2[0]):.2e}, |gap_ladder - gap_Spin2| = {abs((ev_l[1]-ev_l[0]) - (ev_s2[1]-ev_s2[0])):.2e}")
    print(f"  Exact endpoint HF slope d(log Delta)/d(alpha)|_(alpha=1) = {slope_1:.6f} (exact (S-1)/S = 0.500000)")
    assert max_off <= 1e-12
    assert abs(ev_l[0] - ev_s2[0]) < 1e-11 and abs((ev_l[1] - ev_l[0]) - (ev_s2[1] - ev_s2[0])) < 1e-11
    assert abs(slope_1 - 0.5) < 1e-10

    # Takhtajan-Babujian S=1 negative control: exact stoquasticity and 9x9 RP reflection matrix eigenvalues {1^5, 3^3, 4^1}
    Sz1, Sp1, Sm1 = spin_ops(1)
    Sdot1 = np.kron(Sz1, Sz1) + 0.5 * (np.kron(Sp1, Sm1) + np.kron(Sm1, Sp1))
    h_TB = Sdot1 - Sdot1 @ Sdot1
    m2 = np.diag(np.kron(np.eye(3), np.diag([-1.0, 1.0, -1.0])))
    h_TB_rot = (m2[:, None] * h_TB) * m2[None, :]
    max_off_TB = float(np.max(h_TB_rot - np.diag(np.diag(h_TB_rot))))
    flip_idx, flip_sgn = [2, 1, 0], [1.0, -1.0, 1.0]
    M_rp = np.zeros((9, 9))
    for a in range(3):
        for c in range(3):
            for b in range(3):
                for d_ in range(3):
                    M_rp[a * 3 + c, b * 3 + d_] = (
                        -h_TB[a * 3 + flip_idx[b], c * 3 + flip_idx[d_]] * flip_sgn[b] * flip_sgn[d_]
                    )
    rp_evals = np.sort(eigvalsh(M_rp))
    print(f"  Takhtajan-Babujian S=1 control: max Marshall off-diag={max_off_TB:.2e}, RP evals={np.round(rp_evals, 4)}")
    assert max_off_TB <= 1e-12 and np.allclose(rp_evals, [1, 1, 1, 1, 1, 3, 3, 3, 4])

    print("\n=== 5. ROUND 2: OPERATOR-VALUED SCHUR RG (SPIN-2 D=0), D2 DLS RP & SPIN-2 TB CONTROL ===")
    # 5a. Operator-Valued 2-Site Schur-Complement RG on Isotropic Spin-2 (D=0, L=8, chi=16/25):
    from scipy.linalg import eigh, solve
    from collections import defaultdict
    Sz2, Sp2, Sm2 = spin_ops(2)
    h2 = (np.kron(Sz2, Sz2) + 0.5 * (np.kron(Sp2, Sm2) + np.kron(Sm2, Sp2))).real
    H8_s2, dim8_s2, _ = build_sz_ham(2, 8, target_2Sz=0, Jz=1.0, D=0.0)
    ev8_ex = np.sort(eigsh(H8_s2, k=3, which="SA", tol=1e-11, return_eigenvectors=False))
    # Build Sz-pure eigenbasis of 2-site Spin-2 dimer
    sz_dim_diag = np.round(np.diag(np.kron(Sz2, np.eye(5)) + np.kron(np.eye(5), Sz2))).astype(int)
    evals_l, evecs_l, sz_l = [], [], []
    for mv in sorted(set(sz_dim_diag)):
        idx = np.nonzero(sz_dim_diag == mv)[0]
        evm, vecm = eigh(h2[np.ix_(idx, idx)])
        for j in range(len(evm)):
            v = np.zeros(25); v[idx] = vecm[:, j]
            evals_l.append(evm[j]); evecs_l.append(v); sz_l.append(mv)
    ord_d = np.argsort(evals_l)
    ev_b = np.array(evals_l)[ord_d]
    U_b = np.column_stack([evecs_l[i] for i in ord_d])
    sz_all = np.array(sz_l)[ord_d]
    chi = 16; w_tr = 25 - chi
    e_V = ev_b[:chi]; sz_V = sz_all[:chi]
    Id5 = np.eye(5); Id25 = np.eye(25)
    M4_op = 0.5 * np.kron(h2, Id25) + np.kron(np.kron(Id5, h2), Id5) + 0.5 * np.kron(Id25, h2)
    t_m = np.tensordot(U_b.T, M4_op.reshape(25, 25, 25, 25), axes=([1], [0]))
    t_m = np.tensordot(U_b.T, t_m, axes=([1], [1])).transpose(1, 0, 2, 3)
    t_m = np.tensordot(t_m, U_b, axes=([2], [0])).transpose(0, 1, 3, 2)
    M_eig = np.tensordot(t_m, U_b, axes=([3], [0])).reshape(625, 625)
    idx_00 = [i * 25 + j for i in range(chi) for j in range(chi)]
    idx_01 = [i * 25 + j for i in range(chi) for j in range(chi, 25)]
    idx_10 = [i * 25 + j for i in range(chi, 25) for j in range(chi)]
    idx_11 = [i * 25 + j for i in range(chi, 25) for j in range(chi, 25)]
    idx_Q = idx_01 + idx_10 + idx_11
    A_s = M_eig[np.ix_(idx_00, idx_00)]
    B_s = M_eig[np.ix_(idx_00, idx_Q)]
    C_s = 0.5 * (M_eig[np.ix_(idx_Q, idx_Q)] + M_eig[np.ix_(idx_Q, idx_Q)].T)
    n01 = chi * w_tr
    k_sh = 0.5 * e_V
    c1 = eigh(C_s[:n01, :n01] - np.kron(np.diag(k_sh), np.eye(w_tr)), eigvals_only=True)[0] - 2.0
    c2 = eigh(C_s[2 * n01:, 2 * n01:], eigvals_only=True)[0] - 2.0
    K_vec = k_sh + c1
    D_diag = np.concatenate([np.repeat(K_vec, w_tr), np.tile(K_vec, w_tr), np.full(w_tr * w_tr, c2)])
    CmD = C_s - np.diag(D_diag)
    assert eigh(CmD, eigvals_only=True)[0] > 1e-6
    h_eff = 0.5 * ((A_s - B_s @ solve(CmD, B_s.T, assume_a="pos")) + (A_s - B_s @ solve(CmD, B_s.T, assume_a="pos")).T)
    # Exact 4-coarse-site (= L=8) Sz=0 diagonalization of h_eff
    sz_i = [int(x) for x in sz_V]
    lo_s, hi_s = min(sz_i), max(sz_i)
    bas = []
    def gen_b(pos, cs, acc):
        if pos == 4:
            if cs == 0: bas.append(acc)
            return
        rem = 3 - pos
        for v in range(chi):
            ns = cs + sz_i[v]
            if ns + rem * lo_s <= 0 <= ns + rem * hi_s:
                gen_b(pos + 1, ns, acc * chi + v)
    gen_b(0, 0, 0)
    bas = np.array(bas, dtype=np.int64)
    dig = np.zeros((len(bas), 4), dtype=np.int8)
    tmp = bas.copy()
    for pos in range(3, -1, -1):
        dig[:, pos] = tmp % chi; tmp //= chi
    nzr, nzc = np.nonzero(np.abs(h_eff) > 1e-9)
    tr_rg = defaultdict(list)
    for ri, ci in zip(nzr, nzc):
        if sz_i[ri // chi] + sz_i[ri % chi] == sz_i[ci // chi] + sz_i[ci % chi]:
            tr_rg[(ci // chi, ci % chi)].append((ri // chi, ri % chi, float(h_eff[ri, ci])))
    pows = chi ** np.arange(3, -1, -1, dtype=np.int64)
    rr, cc, vv = [], [], []
    for a in range(4):
        b = (a + 1) % 4
        for (c1_, c2_), outs in tr_rg.items():
            src = np.nonzero((dig[:, a] == c1_) & (dig[:, b] == c2_))[0]
            if len(src) == 0: continue
            base = bas[src] - c1_ * pows[a] - c2_ * pows[b]
            for r1_, r2_, vi in outs:
                dst = np.searchsorted(bas, base + r1_ * pows[a] + r2_ * pows[b])
                rr.append(dst); cc.append(src); vv.append(np.full(len(src), vi))
    H_rg4 = sparse.csr_matrix((np.concatenate(vv), (np.concatenate(rr), np.concatenate(cc))), shape=(len(bas), len(bas)))
    ev4_rg = np.sort(eigsh(H_rg4, k=3, which="SA", tol=1e-11, return_eigenvectors=False))
    e_end = eigh(h_eff + np.kron(np.diag(K_vec), np.eye(chi)), eigvals_only=True)[0]
    e_2adj = eigh(h_eff + np.kron(np.diag(K_vec), np.eye(chi)) + np.kron(np.eye(chi), np.diag(K_vec)), eigvals_only=True)[0] + c2
    e_tr = min(2.0 * e_end, e_2adj, 4.0 * np.min(K_vec), 2.0 * np.min(K_vec) + 2.0 * c2, 4.0 * c2)
    cert_gap_s2 = min(ev4_rg[1], e_tr) - ev8_ex[0]
    true_gap_s2 = ev8_ex[1] - ev8_ex[0]
    print(f"  Isotropic Spin-2 (D=0, L=8) Operator Schur RG (chi=16/25, 4.7x dim compression):")
    print(f"    E0_lb={min(ev4_rg[0],e_tr):.6f} vs exact {ev8_ex[0]:.6f} (err/site={(ev8_ex[0]-ev4_rg[0])/8:.5f})")
    print(f"    Certified gap LB={cert_gap_s2:.6f} vs exact {true_gap_s2:.6f} ({100*cert_gap_s2/true_gap_s2:.1f}% captured!)")
    assert cert_gap_s2 > 0.80 * true_gap_s2

    # 5b. Spin-2 Takhtajan-Babujian exact stoquasticity & RP spectrum {3/2^9, 5/2^7, 5^5, 15^3, 24^1}:
    h2_p = [np.eye(25), h2, h2 @ h2, h2 @ h2 @ h2, h2 @ h2 @ h2 @ h2]
    h_tb2_12 = -3.0 * h2_p[0] + (13.0 / 4.0) * h2_p[1] + (43.0 / 72.0) * h2_p[2] - (5.0 / 36.0) * h2_p[3] - (1.0 / 24.0) * h2_p[4]
    rz2 = np.diag([1.0, -1.0, 1.0, -1.0, 1.0])
    Um2 = np.kron(np.eye(5), rz2)
    h_tb2_m = Um2 @ h_tb2_12 @ Um2
    max_off_tb2 = float(np.max(h_tb2_m - np.diag(np.diag(h_tb2_m))))
    Sy2 = -0.5j * (Sp2 - Sm2)
    Uy2 = expm(1j * np.pi * Sy2).real
    h_tb2_dls = np.kron(np.eye(5), Uy2) @ h_tb2_12 @ np.kron(np.eye(5), Uy2).T
    M_rp2 = (-h_tb2_dls).reshape(5, 5, 5, 5).transpose(0, 2, 1, 3).reshape(25, 25)
    ev_rp2 = np.sort(eigvalsh(0.5 * (M_rp2 + M_rp2.T)))
    expected_rp2 = np.array([1.5] * 9 + [2.5] * 7 + [5.0] * 5 + [15.0] * 3 + [24.0] * 1)
    print(f"  Takhtajan-Babujian S=2 control: max Marshall off-diag={max_off_tb2:.2e}, min(12*M_RP)={ev_rp2[0]:.4f}")
    assert max_off_tb2 <= 1e-11 and np.allclose(ev_rp2, expected_rp2, atol=1e-10)

    # 5c. Exact DLS bond-RP check for temporal R_z twist on S=2:
    h2_dls = np.kron(np.eye(5), Uy2) @ h2 @ np.kron(np.eye(5), Uy2).T
    B2 = expm(-0.15 * h2_dls)
    M_b2 = B2.reshape(5, 5, 5, 5).transpose(0, 2, 1, 3).reshape(25, 25)
    ev_mb2 = eigvalsh(0.5 * (M_b2 + M_b2.T))
    comm_uy_rz = float(np.max(np.abs(Uy2 @ rz2 @ Uy2.T - rz2)))
    print(f"  Spin-2 DLS bond-RP for D2 twists: min_eval(M_RP(e^(-0.15 h)))={ev_mb2[0]:.4e} > 0, ||Uy Rz Uy^T - Rz||={comm_uy_rz:.1e}")
    assert ev_mb2[0] > 0 and comm_uy_rz < 1e-14

    print("\n=== 6. PHASE 3: 4D YM (2t)^3 x t BOX COLLAPSE & L0=12 SCHUR-RG + TEMPLE SPIN-2 CERTIFICATION ===")
    # 6a. Exact rational verification of `tori_asymmetric_2t_box_criterion` (`step43`, t >= 12, Psi <= 1/1000):
    from fractions import Fraction
    rho = Fraction(18, 13)
    cs = rho * (rho - 1) / (2 - rho)
    a11 = rho + cs
    a12 = cs * rho / 2
    assert a11 == Fraction(9, 4) and a12 <= Fraction(3, 5)
    c1 = a11 * Fraction(51, 50) + Fraction(3, 5) * Fraction(1, 140)
    c2 = a11 * Fraction(23, 10) + Fraction(3, 5) * Fraction(51, 50) * Fraction(1, 20) * Fraction(23, 10)
    c3 = a11 * Fraction(53, 10) + Fraction(3, 5) * Fraction(51, 50) * Fraction(1, 16) * Fraction(53, 10)
    q_max = Fraction(15625, 8 * 1995)
    assert c1 <= Fraction(23, 10) and c2 <= Fraction(53, 10) and c3 <= Fraction(25, 2) and q_max == Fraction(3125, 3192)
    # Also exact numerical threshold on (2t)^3 x t at t >= 12 (s = 4/3):
    def step_2t(x):
        us, u2 = phi(4.0 / 3.0, x), phi(2.0, x)
        for _ in range(3):
            vs = float(a11) * us + float(a12) * u2
            v2 = phi(float(2 / rho), vs)
            us, u2 = vs, v2
        return us
    xc_2t = brentq(lambda x: step_2t(x) - x, 1e-12, 0.2)
    psi_2t = 2 * xc_2t - phi(2.0, xc_2t)
    print(f"  4D YM (2t)^3 x t (t>=12, s=4/3): a11=9/4, c3={float(c3):.4f}<=25/2, q_max=3125/3192={float(q_max):.5f} | "
          f"exact Psi_crit={psi_2t:.6f} ({psi_2t/0.001:.2f}x thermal.lean on 3.375x smaller 4D volume; 8x smaller than (4t)^3!)")
    assert psi_2t > 0.00129

    # 6b. 2-site dimer Schur RG (chi=17/25) accuracy collapse on Spin-2 Large-D (L=4, D=8,7,6,5):
    Sz2_sq = Sz2 @ Sz2
    hJ_5 = -0.5 * (np.kron(Sp2, Sm2) + np.kron(Sm2, Sp2)) + np.kron(Sz2, Sz2)
    for D_d, err_cap in [(8.0, 2.5e-4), (6.0, 7.0e-4)]:
        H4_f, _, _ = build_sz_ham(2, 4, target_2Sz=0, Jz=1.0, D=D_d)
        E0_4_ex = float(eigsh(H4_f, k=1, which="SA", tol=1e-12, return_eigenvectors=False)[0])
        h_dim = hJ_5 + D_d * (np.kron(Sz2_sq, Id5) + np.kron(Id5, Sz2_sq))
        ev_d, U_d = eigh(h_dim)
        M4_d = 0.5 * np.kron(h_dim, Id25) + np.kron(Id5, np.kron(hJ_5, Id5)) + 0.5 * np.kron(Id25, h_dim)
        U2_d = np.kron(U_d, U_d)
        Me_d = 0.5 * ((U2_d.T @ M4_d @ U2_d) + (U2_d.T @ M4_d @ U2_d).T)
        chi_d = 17; w_d = 8
        i00 = [i * 25 + j for i in range(chi_d) for j in range(chi_d)]
        i01 = [i * 25 + j for i in range(chi_d) for j in range(chi_d, 25)]
        i10 = [i * 25 + j for i in range(chi_d, 25) for j in range(chi_d)]
        i11 = [i * 25 + j for i in range(chi_d, 25) for j in range(chi_d, 25)]
        iQ = i01 + i10 + i11
        As, Bs, Cs = Me_d[np.ix_(i00, i00)], Me_d[np.ix_(i00, iQ)], Me_d[np.ix_(iQ, iQ)]
        ksh = 0.5 * ev_d[:chi_d]; n01_d = chi_d * w_d
        c1m = float(eigh(Cs[:n01_d, :n01_d] - np.kron(np.diag(ksh), np.eye(w_d)), eigvals_only=True)[0])
        c2m = float(eigh(Cs[2 * n01_d:, 2 * n01_d:], eigvals_only=True)[0])
        c1_d, c2_d = min(c1m - 3.0, 0.5 * c1m), min(c2m - 3.0, 0.5 * c2m)
        K_d = ksh + c1_d
        CmD_d = Cs - np.diag(np.concatenate([np.repeat(K_d, w_d), np.tile(K_d, w_d), np.full(w_d * w_d, c2_d)]))
        assert eigh(CmD_d, eigvals_only=True)[0] > 0.1
        heff_d = 0.5 * ((As - Bs @ solve(CmD_d, Bs.T, assume_a="pos")) + (As - Bs @ solve(CmD_d, Bs.T, assume_a="pos")).T)
        sw = np.array([j * chi_d + i for i in range(chi_d) for j in range(chi_d)])
        E0_rg_d = float(eigvalsh(heff_d + heff_d[np.ix_(sw, sw)])[0])
        err_d = (E0_4_ex - E0_rg_d) / 4.0
        print(f"  2-Site Dimer Schur RG (chi=17/25, D={D_d:.1f}, L=4): err/site={err_d:.6f} (strict lower bound >= 0!)")
        assert 0.0 <= err_d <= err_cap

    # 6c. End-to-end 100% rigorous Spin-2 Large-D certification at L0=12, D=8.0 via `schur_rg_m_state_4corner_gap`:
    # (3-site 5->3 Schur RG on 3^{12}=531,441 [459x dim compression] + full 5^{12} (Sz=0,k=0,I+,Rz+) Temple
    #  + exact B=6 subadditive high-T tail + periodic iTEBD-MPS E0(48), E0(384)!)
    L12 = 12; D_cert = 8.0
    # 1. Exact full 5^{12} (Sz=0, k=0, I+, Rz+) ground state + full-space residual:
    half = 6; Nh = 5 ** half
    st_h = np.arange(Nh, dtype=np.int64)
    dig_h = np.empty((Nh, half), dtype=np.int8); tmp_h = st_h.copy()
    for k_i in range(half - 1, -1, -1):
        dig_h[:, k_i] = tmp_h % 5; tmp_h //= 5
    sz_h = np.sum(2 - dig_h, axis=1)
    by_sz_h = {s: st_h[sz_h == s] for s in range(-12, 13)}
    pow5_12 = np.array([5 ** (L12 - 1 - k_i) for k_i in range(L12)], dtype=np.int64)
    pow5_h = 5 ** half; max_c12 = 5 ** L12 - 1
    def canon12(codes):
        nc = len(codes); dg = np.empty((nc, L12), dtype=np.int8); tp = codes.copy()
        for k_i in range(L12 - 1, -1, -1): dg[:, k_i] = tp % 5; tp //= 5
        tr = np.empty((4 * L12, nc), dtype=np.int64); cur = codes.copy(); pt = pow5_12[0]
        for s_i in range(L12):
            tr[s_i] = cur; tr[2 * L12 + s_i] = max_c12 - cur
            cur = (cur % pt) * 5 + (cur // pt)
        rev = np.zeros(nc, dtype=np.int64)
        for k_i in range(L12): rev += dg[:, L12 - 1 - k_i].astype(np.int64) * pow5_12[k_i]
        cur = rev
        for s_i in range(L12):
            tr[L12 + s_i] = cur; tr[3 * L12 + s_i] = max_c12 - cur
            cur = (cur % pt) * 5 + (cur // pt)
        mn = np.min(tr, axis=0)
        return mn, (4 * L12) // np.sum(tr == mn[None, :], axis=0)
    r_l, o_l = [], []
    for s_i in range(-12, 13):
        aL, aR = by_sz_h[s_i], by_sz_h[-s_i]
        if len(aL) == 0 or len(aR) == 0: continue
        stp = max(1, 400_000 // max(1, len(aR)))
        for i0 in range(0, len(aL), stp):
            cds = (aL[i0:i0 + stp, None] * pow5_h + aR[None, :]).ravel()
            cds = cds[(cds // pow5_12[0]) <= 2]
            if len(cds) == 0: continue
            mn, osz_b = canon12(cds)
            kp = (cds == mn)
            if np.any(kp): r_l.append(cds[kp]); o_l.append(osz_b[kp].astype(np.int16))
    reps12 = np.concatenate(r_l); osz12 = np.concatenate(o_l)
    ord12 = np.argsort(reps12); reps12, osz12 = reps12[ord12], osz12[ord12]
    n12 = len(reps12)
    dg12 = np.empty((n12, L12), dtype=np.int8); tp12 = reps12.copy()
    for k_i in range(L12 - 1, -1, -1): dg12[:, k_i] = tp12 % 5; tp12 //= 5
    sv12 = (2 - dg12).astype(np.float64)
    diag12 = D_cert * np.sum(sv12 ** 2, axis=1)
    for j_i in range(L12): diag12 += sv12[:, j_i] * sv12[:, (j_i + 1) % L12]
    sp_c5 = np.array([0.0, 2.0, np.sqrt(6.0), np.sqrt(6.0), 2.0])
    sm_c5 = np.array([2.0, np.sqrt(6.0), np.sqrt(6.0), 2.0, 0.0])
    sq_o = np.sqrt(osz12.astype(np.float64)); isq_o = 1.0 / sq_o
    r12, c12, v12 = [np.arange(n12, dtype=np.int32)], [np.arange(n12, dtype=np.int32)], [diag12]
    for j_i in range(L12):
        jn = (j_i + 1) % L12; dj, djn = dg12[:, j_i], dg12[:, jn]
        for cond, dc, wa in [
            ((dj >= 1) & (djn <= 3), -pow5_12[j_i] + pow5_12[jn], -0.5 * sp_c5[dj] * sm_c5[djn]),
            ((dj <= 3) & (djn >= 1), +pow5_12[j_i] - pow5_12[jn], -0.5 * sm_c5[dj] * sp_c5[djn]),
        ]:
            src = np.where(cond)[0]
            if len(src) == 0: continue
            dr = reps12[src] + dc; drep = np.empty(len(dr), dtype=np.int64)
            for c0 in range(0, len(dr), 250_000):
                drep[c0:c0 + 250_000], _ = canon12(dr[c0:c0 + 250_000])
            dst = np.searchsorted(reps12, drep)
            r12.append(dst.astype(np.int32)); c12.append(src.astype(np.int32))
            v12.append(wa[src] * sq_o[src] * isq_o[dst])
    H12_sym = sparse.coo_matrix((np.concatenate(v12), (np.concatenate(r12), np.concatenate(c12))), shape=(n12, n12)).tocsr()
    v0_12 = np.zeros(n12); v0_12[int(np.searchsorted(reps12, int(np.sum(2 * pow5_12))))] = 1.0
    _, vec12 = eigsh(H12_sym, k=1, which="SA", v0=v0_12, tol=1e-12)
    psi12 = vec12[:, 0]; psi12 /= np.linalg.norm(psi12)
    Hpsi12 = H12_sym @ psi12
    eta12 = float(np.dot(psi12, Hpsi12)); res12 = float(np.linalg.norm(Hpsi12 - eta12 * psi12))
    # 2. Middle-weighted 3-site 5->3 Schur RG on 3^{12}=531,441 (d_tr=7.0, w0=0.20):
    p3_12 = [25 * a + 5 * b + c for a in (1, 2, 3) for b in (1, 2, 3) for c in (1, 2, 3)]
    q3_12 = [x for x in range(125) if x not in p3_12]
    Qp5 = np.diag([1.0, 0.0, 0.0, 0.0, 1.0]); PSz2 = np.diag([0.0, 1.0, 0.0, 1.0, 0.0])
    w0_s, w1_s, dtr_s = 0.20, 0.60, 7.0
    M3_s = (0.5 * np.kron(hJ_5, Id5) + 0.5 * np.kron(Id5, hJ_5)
            + D_cert * (w0_s * np.kron(Sz2_sq, Id25) + w1_s * np.kron(Id5, np.kron(Sz2_sq, Id5)) + w0_s * np.kron(Id25, Sz2_sq)))
    DP3 = D_cert * (w0_s * np.kron(PSz2, Id25) + w1_s * np.kron(Id5, np.kron(PSz2, Id5)) + w0_s * np.kron(Id25, PSz2))
    D3_s = dtr_s * np.kron(Id5, np.kron(Qp5, Id5))[np.ix_(q3_12, q3_12)] + DP3[np.ix_(q3_12, q3_12)]
    diff3 = M3_s[np.ix_(q3_12, q3_12)] - D3_s
    assert eigh(diff3, eigvals_only=True)[0] > 0.1
    heff3 = 0.5 * ((M3_s[np.ix_(p3_12, p3_12)] - M3_s[np.ix_(p3_12, q3_12)] @ solve(diff3, M3_s[np.ix_(p3_12, q3_12)].T, assume_a="pos"))
                   + (M3_s[np.ix_(p3_12, p3_12)] - M3_s[np.ix_(p3_12, q3_12)] @ solve(diff3, M3_s[np.ix_(p3_12, q3_12)].T, assume_a="pos")).T)
    rem3 = heff3 - DP3[np.ix_(p3_12, p3_12)]
    net_tr3 = dtr_s - sum(max(0.0, float(eigh(rem3[np.ix_(
        [ix for ix in range(27) if ((ix // (3 ** (2 - pos))) % 3) == 1],
        [ix for ix in range(27) if ((ix // (3 ** (2 - pos))) % 3) == 1])], eigvals_only=True)[-1])) for pos in (0, 1, 2))
    nzr3, nzc3 = np.where(np.abs(heff3) > 1e-12)
    byc3 = defaultdict(list)
    for ri, ci in zip(nzr3, nzc3): byc3[int(ci)].append((int(ri), float(heff3[ri, ci])))
    pows3_12 = np.array([3 ** (L12 - 1 - k_i) for k_i in range(L12)], dtype=np.int32)
    def build_3_sz(tsz):
        st = {0: np.array([0], dtype=np.int32)}
        for step in range(L12):
            rem = L12 - 1 - step; nxt = {}
            for sc, ar in st.items():
                for d_ in range(3):
                    sn = sc + (1 - d_)
                    if abs(tsz - sn) <= rem: nxt.setdefault(sn, []).append(ar * 3 + d_)
            st = {k: np.concatenate(v) for k, v in nxt.items()}
        bs = np.sort(st[tsz]); nb = len(bs)
        dg = np.empty((nb, L12), dtype=np.int8); tp = bs.copy()
        for k_i in range(L12 - 1, -1, -1): dg[:, k_i] = tp % 3; tp //= 3
        rr, cc, vv = [], [], []
        for j_i in range(L12):
            j1, j2 = (j_i + 1) % L12, (j_i + 2) % L12
            ccode = dg[:, j_i].astype(np.int32) * 9 + dg[:, j1].astype(np.int32) * 3 + dg[:, j2].astype(np.int32)
            base = bs - dg[:, j_i] * pows3_12[j_i] - dg[:, j1] * pows3_12[j1] - dg[:, j2] * pows3_12[j2]
            for c3, outs in byc3.items():
                src = np.where(ccode == c3)[0]
                if len(src) == 0: continue
                bsub = base[src]
                for r3, val in outs:
                    if r3 == c3: rr.append(src.astype(np.int32)); cc.append(src.astype(np.int32)); vv.append(np.full(len(src), val))
                    else:
                        dst = np.searchsorted(bs, bsub + (r3 // 9) * pows3_12[j_i] + ((r3 // 3) % 3) * pows3_12[j1] + (r3 % 3) * pows3_12[j2])
                        rr.append(dst.astype(np.int32)); cc.append(src.astype(np.int32)); vv.append(np.full(len(src), val))
        return sparse.coo_matrix((np.concatenate(vv), (np.concatenate(rr), np.concatenate(cc))), shape=(nb, nb)).tocsr()
    ev3_0 = np.sort(eigsh(build_3_sz(0), k=10, which="SA", tol=1e-9, return_eigenvectors=False))
    E0_rg12 = float(ev3_0[0])
    cut_c = [net_tr3, float(ev3_0[-1] - E0_rg12)]
    sec3 = [(ev3_0, 1)]
    for sz_i, kr in [(1, 15), (2, 8)]:
        evs = np.sort(eigsh(build_3_sz(sz_i), k=kr, which="SA", tol=1e-9, return_eigenvectors=False))
        cut_c.append(float(evs[-1] - E0_rg12)); sec3.append((evs, 2))
    for sz_i in range(3, 13):
        Hs = build_3_sz(sz_i)
        em = float(eigvalsh(Hs.toarray())[0]) if Hs.shape[0] <= 20 else float(eigsh(Hs, k=1, which="SA", tol=1e-6, return_eigenvectors=False)[0])
        cut_c.append(em - E0_rg12)
    E_cut12 = E0_rg12 + min(cut_c)
    low12 = np.sort(np.array([e for evs, m_ in sec3 for e in evs if e < E_cut12 - 1e-9 for _ in range(m_)]))
    exc12 = low12[1:]
    E1_lb12 = float(exc12[0])
    E0_lb12 = eta12 - (res12 ** 2) / (E1_lb12 - eta12)
    # 3. Exact B=6 full Spin-2 spectrum (5^6 = 15,625) for subadditive high-T tail:
    ev6_8 = []
    for twoSz in range(-24, 25, 2):
        H6s, n6s, _ = build_sz_ham(2, 6, target_2Sz=twoSz, Jz=1.0, D=D_cert)
        if n6s > 0: ev6_8.extend(eigvalsh(H6s.toarray()))
    ev6_8 = np.sort(np.array(ev6_8))
    # 4. Periodic iTEBD-MPS variational upper bounds on E0(48) and E0(384):
    hb8 = hJ_5 + 0.5 * D_cert * (np.kron(Sz2_sq, Id5) + np.kron(Id5, Sz2_sq))
    chi_m = 20; rng_m = np.random.default_rng(7)
    Am = rng_m.normal(size=(chi_m, 5, chi_m)) * 1e-3; Am[0, 2, 0] = 1.0; Bm = Am.copy()
    lAm = np.zeros(chi_m); lAm[0] = 1.0; lAm += 1e-3; lAm /= np.linalg.norm(lAm); lBm = lAm.copy()
    dt0_m = min(0.02, 0.25 / float(np.linalg.norm(hb8, 2)))
    def it_step(G1, G2, s1, s2, U):
        th = np.einsum("ijkl,aklc->aijc", U, np.einsum("aib,bjc->aijc", s2[:, None, None] * G1 * s1[None, None, :], G2 * s2[None, None, :]))
        c1_, c2_ = th.shape[0], th.shape[3]
        u, s, vt = svd(th.reshape(c1_ * 5, 5 * c2_), full_matrices=False)
        k_ = min(chi_m, len(s)); u, s, vt = u[:, :k_], np.maximum(s[:k_], 1e-15), vt[:k_, :]
        s /= np.linalg.norm(s); inv2 = np.where(s2 > 1e-12, 1.0 / s2, 0.0)
        return u.reshape(c1_, 5, k_) * inv2[:, None, None], vt.reshape(k_, 5, c2_) * inv2[None, None, :], s
    for mul, nst in ((1.0, 250), (0.3, 250), (0.1, 250), (0.03, 200)):
        dt = dt0_m * mul
        Uh = expm(-0.5 * dt * hb8).reshape(5, 5, 5, 5); Uf = expm(-dt * hb8).reshape(5, 5, 5, 5)
        for _ in range(nst):
            Am, Bm, lAm = it_step(Am, Bm, lAm, lBm, Uh)
            Bm, Am, lBm = it_step(Bm, Am, lBm, lAm, Uf)
            Am, Bm, lAm = it_step(Am, Bm, lAm, lBm, Uh)
    MA = Am * lAm[None, None, :]; MB = Bm * lBm[None, None, :]; cm = MA.shape[0]
    EA = np.einsum("aib,cid->acbd", MA, MA).reshape(cm * cm, cm * cm)
    EB = np.einsum("aib,cid->acbd", MB, MB).reshape(cm * cm, cm * cm)
    E2 = EA @ EB; h4_8 = hb8.reshape(5, 5, 5, 5)
    M2AB = np.einsum("aib,bjc->aijc", MA, MB); M2BA = np.einsum("aib,bjc->aijc", MB, MA)
    EhAB = np.einsum("aijc,ijkl,dklg->adcg", M2AB, h4_8, M2AB).reshape(cm * cm, cm * cm)
    EhBA = np.einsum("aijc,ijkl,dklg->adcg", M2BA, h4_8, M2BA).reshape(cm * cm, cm * cm)
    lam0_m = float(np.max(np.abs(np.linalg.eigvals(E2))))
    E2n, E2BAn = E2 / lam0_m, (EB @ EA) / lam0_m; EhABn, EhBAn = EhAB / lam0_m, EhBA / lam0_m
    def mps_E_per(Lm):
        mm = Lm // 2; nm = np.trace(np.linalg.matrix_power(E2n, mm)).real
        return (mm * np.trace(EhABn @ np.linalg.matrix_power(E2n, mm - 1)).real / nm
                + mm * np.trace(EhBAn @ np.linalg.matrix_power(E2BAn, mm - 1)).real / nm)
    E12_mps, E48_mps, E384_mps = mps_E_per(12), mps_E_per(48), mps_E_per(384)
    cas4_12 = E48_mps - 4.0 * E0_lb12; cas32_12 = E384_mps - 32.0 * E0_lb12
    b0_c, b1_c = 3.33, 0.50
    lZ6_c = -b1_c * ev6_8[0] + float(np.log(np.sum(np.exp(-b1_c * (ev6_8 - ev6_8[0])))))
    low_s12 = float(np.sum(np.exp(-b0_c * (exc12 - eta12))))
    tail_s12 = float(np.exp(-(b0_c - b1_c) * (E_cut12 - eta12)) * max(0.0, np.expm1(2.0 * lZ6_c + b1_c * eta12)))
    Xt12_ub = float(np.log1p(low_s12 + tail_s12))
    ratio_12 = max(4.0 * Xt12_ub + b0_c * cas4_12, Xt12_ub + (4.0 * b0_c / 31.0) * cas32_12) / 0.25
    print(f"  Spin-2 Large-D (L0=12, D=8.0) via `schur_rg_m_state_4corner_gap`:")
    print(f"    full 5^12 sym dim={n12:,}, res={res12:.2e}, Temple_err={eta12 - E0_lb12:.2e}, mps_err={E12_mps - eta12:+.2e}")
    print(f"    3^12 Schur RG (459x compression): M={len(exc12)}, gap_lb={E1_lb12 - eta12:.3f}, Xt_ub={Xt12_ub:.5f}, cas4={cas4_12:.5f}")
    print(f"    Lean `schur_rg_m_state_4corner_gap` ratio = {ratio_12:.4f} <= 1.0 (PASS={ratio_12 <= 1.0}!)")
    assert ratio_12 < 0.80 and E12_mps >= eta12 - 1e-10

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
