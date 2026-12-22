mkdir -p .scratch/conway99_attack && python3 - <<'EOF'
import numpy as np

v, k, lam, mu = 99, 14, 1, 2
pairs = []
for i in range(14):
    for j in range(i+1, 14):
        if (i // 2) != (j // 2):
            pairs.append((i, j))
assert len(pairs) == 84

B = np.zeros((14, 84), dtype=float)
for idx, (i, j) in enumerate(pairs):
    B[i, idx] = 1.0
    B[j, idx] = 1.0

A_N = np.zeros((14, 14), dtype=float)
for m in range(7):
    A_N[2*m, 2*m+1] = 1.0
    A_N[2*m+1, 2*m] = 1.0

BBt = B @ B.T
expected_BBt = 11 * np.eye(14) + np.ones((14, 14)) - A_N
print("B B^T exact match:", np.allclose(BBt, expected_BBt))
print("Eigenvalues of B B^T:", np.round(np.linalg.eigvalsh(BBt), 4))

R = 12 * np.eye(84) + 2 * np.ones((84, 84)) - B.T @ B
eigR = np.linalg.eigvalsh(R)
vals, counts = np.unique(np.round(eigR, 6), return_counts=True)
print("Eigenvalues of A_M^2 + A_M = 12 I + 2 J - B^T B:")
for val, cnt in zip(vals, counts):
    disc = 1 + 4 * val
    roots = ((-1 + np.sqrt(disc))/2, (-1 - np.sqrt(disc))/2) if disc >= -1e-9 else None
    print(f"  val = {val:8.4f} (mult {cnt:2d}) -> roots of x^2+x=val: {roots}")

RHS_N = (2 * np.ones((14, 84)) - (A_N + np.eye(14)) @ B) @ B.T
M_target = 2 * np.ones((14, 84)) - (A_N + np.eye(14)) @ B
C_14 = np.ones((14, 14)) - A_N - np.eye(14)
print("Exact B A_M = C_14 B?:", np.allclose(M_target, C_14 @ B))
print("Eigenvalues of C_14 (forced eigenvalues of A_M on 14-dim col(B^T)):", np.round(np.linalg.eigvalsh(C_14), 4))
print("FORCED EXACT SPECTRUM OF 84-vertex induced subgraph H = G[M(u)]:")
print("  On col(B^T) (dim 14): 12^1, 0^7, (-2)^6")
print("  On ker(B)   (dim 70): 3^40, (-4)^30")
print("  Check trace:", 12*1 + 0*7 + (-2)*6 + 3*40 + (-4)*30)
print("  Check trace(A_M^2):", 144 + 24 + 360 + 480, "vs 84*12 =", 84*12)

A_M_on_B = B.T @ np.linalg.solve(BBt, C_14 @ B)
vals_B = np.unique(np.round(A_M_on_B, 8))
print("Exact entries of A_M_on_B (projection of A_M onto col(B^T)):", vals_B)
for (i1, j1) in [(0, 2)]:
    idx1 = pairs.index((i1, j1))
    by_rel = {}
    for idx2, (i2, j2) in enumerate(pairs):
        s1, s2 = {i1, j1}, {i2, j2}
        e1, e2 = {i1//2, j1//2}, {i2//2, j2//2}
        rel = (len(s1 & s2), len(e1 & e2))
        by_rel.setdefault(rel, set()).add(round(A_M_on_B[idx1, idx2], 6))
    print("A_M_on_B entries by (|vertex overlap|, |edge overlap|):", by_rel)
EOF
