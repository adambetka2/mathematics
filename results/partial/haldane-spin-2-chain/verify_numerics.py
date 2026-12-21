"""Reproducible numerical verification for results/haldane-spin-2-chain/.

Run with:
    uv run --with numpy --with scipy python -B results/haldane-spin-2-chain/verify_numerics.py
"""
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh
from scipy.optimize import brentq


def spin_ops(S):
    d = int(round(2 * S + 1))
    ms = np.arange(S, -S - 1, -1, dtype=float)
    Sz = np.diag(ms)
    Sp = np.zeros((d, d), dtype=float)
    for i in range(d - 1):
        m = ms[i + 1]
        Sp[i, i + 1] = np.sqrt(S * (S + 1) - m * (m + 1))
    Sm = Sp.T
    return Sz, Sp, Sm


def two_site_projectors(S):
    Sz, Sp, Sm = spin_ops(S)
    d = int(round(2 * S + 1))
    SdotS = np.kron(Sz, Sz) + 0.5 * (np.kron(Sp, Sm) + np.kron(Sm, Sp))
    Jmax = int(round(2 * S))
    evals_J = {J: 0.5 * (J * (J + 1) - 2 * S * (S + 1)) for J in range(Jmax + 1)}
    projs = {}
    I = np.eye(d * d)
    for J in range(Jmax + 1):
        P = I.copy()
        for K in range(Jmax + 1):
            if K != J:
                P = P @ (SdotS - evals_J[K] * I) / (evals_J[J] - evals_J[K])
        projs[J] = P
    return SdotS, projs, Sz, Sp, Sm


def build_sz_ham(S, L, target_2Sz=0, Jz=1.0, D=0.0, h_custom=None):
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
    h_bond = (
        h_custom
        if h_custom is not None
        else (Jz * np.kron(Sz, Sz) + 0.5 * (np.kron(Sp, Sm) + np.kron(Sm, Sp)))
    )
    nz_pairs = {}
    for a in range(d):
        for b in range(d):
            col = a * d + b
            nz_pairs[(a, b)] = [
                (a2, b2, h_bond[a2 * d + b2, col])
                for a2 in range(d)
                for b2 in range(d)
                if abs(h_bond[a2 * d + b2, col]) > 1e-13
            ]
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
                    new_s = b_sub + a2 * pi + b2 * pj
                    r_idxs = np.searchsorted(states, new_s)
                    valid = (r_idxs < n) & (states[np.minimum(r_idxs, n - 1)] == new_s)
                    rows.append(r_idxs[valid])
                    cols.append(idxs[valid])
                    vals.append(np.full(np.sum(valid), val))
    H = sparse.coo_matrix(
        (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n, n)
    ).tocsr()
    if D != 0.0:
        sz2 = np.diag(Sz) ** 2
        H = H + sparse.diags(D * np.sum(sz2[digits], axis=1), format="csr")
    return H, n, digits


def main():
    print("=== 1. EXACT SPIN-2 PROJECTOR ALGEBRA & STOQUASTICITY CHECK ===")
    SdotS2, projs2, Sz2, _, _ = two_site_projectors(2)
    h_aklt_aligned = 3.0 * projs2[3] + 7.0 * projs2[4]
    v_pert = -(3.0 * projs2[0] + 2.0 * projs2[1])
    err_decomp = np.linalg.norm((SdotS2 + 3.0 * np.eye(25)) - (h_aklt_aligned + v_pert))
    err_pos = np.linalg.norm(
        (SdotS2 + 6.0 * np.eye(25))
        - (projs2[1] + 3.0 * projs2[2] + 6.0 * projs2[3] + 10.0 * projs2[4])
    )
    print(f"  Aligned AKLT decomposition error: {err_decomp:.3e}")
    print(f"  Positive-shift decomposition error: {err_pos:.3e}")
    assert err_decomp < 1e-13 and err_pos < 1e-13

    print("\n=== 2. EXACT DISCRETE DOOB DIRICHLET & STRAIN CHECK (SPIN-2 H(D), L=4) ===")
    H0_heis, n0, digits = build_sz_ham(2, 4, target_2Sz=0, Jz=1.0, D=0.0)
    Sz_vals = np.diag(Sz2)
    marshall = np.array([(-1.0) ** int(digits[k, 1] + digits[k, 3]) for k in range(n0)])
    U_M = np.diag(marshall)
    V_D = np.diag(np.sum((Sz_vals[digits]) ** 2, axis=1))
    D_val = 2.0
    H_stoq = U_M @ H0_heis.toarray() @ U_M + D_val * V_D
    off = H_stoq - np.diag(np.diag(H_stoq))
    assert np.max(off) <= 1e-12
    W_rate = -off
    ev, U_s = np.linalg.eigh(H_stoq)
    Omega = U_s[:, 0] * (1.0 if U_s[0, 0] > 0 else -1.0)
    psi1 = U_s[:, 1]
    h = psi1 / Omega
    c_mat = W_rate * np.outer(Omega, Omega)
    dirichlet = 0.5 * np.sum(c_mat * (h[:, None] - h[None, :]) ** 2)
    eps = 1e-6
    _, Up = np.linalg.eigh(H_stoq + eps * V_D)
    Om_p = Up[:, 0] * (1.0 if Up[0, 0] > 0 else -1.0)
    _, Um = np.linalg.eigh(H_stoq - eps * V_D)
    Om_m = Um[:, 0] * (1.0 if Um[0, 0] > 0 else -1.0)
    ldot = (np.log(Om_p) - np.log(Om_m)) / (2 * eps)
    doob_strain = -0.5 * np.sum(c_mat * (ldot[:, None] - ldot[None, :]) * (h[:, None] ** 2 - h[None, :] ** 2))
    hf_deriv = float(psi1 @ (V_D @ psi1) - Omega @ (V_D @ Omega))
    print(f"  |Dirichlet - Gap| = {abs(dirichlet - (ev[1] - ev[0])):.3e}")
    print(f"  |DoobStrain - HF| = {abs(doob_strain - hf_deriv):.3e}")
    assert abs(dirichlet - (ev[1] - ev[0])) < 1e-12
    assert abs(doob_strain - hf_deriv) < 1e-8

    print("\n=== 3. EXACT 4D YM & 1+1D POST-SQUARING LOG-CONVEXITY BOOTSTRAP THRESHOLDS ===")
    for d, r, s, label in [
        (3, 3, 2, "4D YM (r=3, s=2) [same box as thermal.lean]"),
        (3, 4, 2, "4D YM (r=4, s=2)"),
        (3, 6, 2, "4D YM (r=6, s=2)"),
        (3, 8, 3, "4D YM (r=8, s=3)"),
    ]:
        M = (s * (r - 1.0) / (r - s)) ** d
        xc = brentq(lambda x: M * np.log1p(np.expm1(x) ** s) - x, 1e-12, 5.0)
        psic = 2.0 * xc - np.log1p(np.expm1(xc) ** 2)
        print(f"  {label:44s}: x_crit={xc:.6f}, Psi_crit={psic:.6f} ({psic/0.001:5.1f}x vs 1e-3)")

    for r, s, label in [
        (3, 2, "1+1D Non-Self-Dual (r=3, s=2)"),
        (4, 2, "1+1D Non-Self-Dual (r=4, s=2)"),
        (5, 2.5, "1+1D Non-Self-Dual (r=5, s=2.5)"),
    ]:
        C = (s * (r - 1.0) + r * (s - 1.0)) / (r - s)
        xc = brentq(lambda x: C * np.log1p(np.expm1(x) ** s) - x, 1e-12, 5.0)
        print(f"  {label:44s}: C_post={C:4.2f}, x_crit={xc:.6f}")

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
