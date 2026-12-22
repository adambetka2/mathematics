python3 - <<'EOF'
import numpy as np


def build_A39(tau_V, tau_X, sigma):
    A = np.zeros((39, 39), dtype=int)
    A[0,1]=A[1,0]=A[0,2]=A[2,0]=A[1,2]=A[2,1]=1
    for i in range(12):
        A[0, 3+i] = A[3+i, 0] = 1
        A[1, 15+i] = A[15+i, 1] = 1
        A[2, 27+i] = A[27+i, 2] = 1
    for m in range(6):
        A[3+2*m, 3+2*m+1] = A[3+2*m+1, 3+2*m] = 1
    for i in range(12):
        A[15+i, 15+tau_V[i]] = 1
        A[27+i, 27+tau_X[i]] = 1
    for i in range(12):
        A[3+i, 15+i] = A[15+i, 3+i] = 1
        A[3+i, 27+i] = A[27+i, 3+i] = 1
        A[15+i, 27+sigma[i]] = A[27+sigma[i], 15+i] = 1
    return A

def random_fpf_involution(n, rng):
    p = rng.permutation(n)
    inv = np.empty(n, dtype=int)
    for i in range(0, n, 2):
        inv[p[i]] = p[i+1]
        inv[p[i+1]] = p[i]
    return inv

rng = np.random.default_rng(42)
n_valid_nonneg = 0
n_valid_psd = 0
min_eigs = []
for trial in range(500):
    tau_V = random_fpf_involution(12, rng)
    tau_X = random_fpf_involution(12, rng)
    sigma = rng.permutation(12)
    A39 = build_A39(tau_V, tau_X, sigma)
    G39 = 12 * np.eye(39) + 2 * np.ones((39, 39)) - A39 - A39 @ A39
    assert np.allclose(G39[:3, :], 0)
    G36 = G39[3:, 3:]
    if np.min(G36) >= -1e-9:
        n_valid_nonneg += 1
        ev = np.linalg.eigvalsh(G36)
        min_eigs.append(ev[0])
        if ev[0] >= -1e-9:
            n_valid_psd += 1

print(f"500 random (tau_V, tau_X, sigma): nonneg G36 = {n_valid_nonneg}, PSD G36 = {n_valid_psd}")
if min_eigs:
    print(f"Min eigenvalue range of nonneg G36: [{min(min_eigs):.4f}, {max(min_eigs):.4f}]")

print("\n=== CHECKING EXACT NUMBER OF VARIABLES IN 84-VERTEX H = G[M(u)] ===")
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
cats = {}
for idx1 in range(84):
    a, b = pairs[idx1]
    s1 = {a, b}; e1 = {a//2, b//2}
    for idx2 in range(idx1+1, 84):
        c, d = pairs[idx2]
        s2 = {c, d}; e2 = {c//2, d//2}
        key = (len(s1 & s2), len(e1 & e2))
        cats[key] = cats.get(key, 0) + 1
for k, cnt in sorted(cats.items()):
    print(f"  (|vtx_ov|, |edge_ov|) = {k}: {cnt} pairs")
EOF
