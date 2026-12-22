python3 - <<'EOF'
import numpy as np

pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
assert len(pairs) == 84

rels = [(2,2), (1,2), (1,1), (0,2), (0,1), (0,0)]
D = {r: np.zeros((84, 84), dtype=float) for r in rels}
for x, (a, b) in enumerate(pairs):
    sx, ex = {a, b}, {a//2, b//2}
    for y, (c, d) in enumerate(pairs):
        sy, ey = {c, d}, {c//2, d//2}
        r = (len(sx & sy), len(ex & ey))
        D[r][x, y] = 1.0

comm_err = max(np.max(np.abs(D[r1] @ D[r2] - D[r2] @ D[r1])) for r1 in rels for r2 in rels)
print("B_7 6-class scheme commutativity error:", comm_err)
for r in rels:
    print(f"  valency k_{r} = {int(D[r][0].sum())}")

rng = np.random.default_rng(123)
M_rand = sum(rng.normal() * D[r] for r in rels)
evals, evecs = np.linalg.eigh(M_rand)

clusters = []
used = np.zeros(84, dtype=bool)
for i in range(84):
    if used[i]: continue
    idx = np.where(np.abs(evals - evals[i]) < 1e-7)[0]
    used[idx] = True
    clusters.append(idx)

print(f"\nNumber of common eigenspaces: {len(clusters)} (dimensions: {[len(c) for c in clusters]})")
P = np.zeros((len(clusters), len(rels)))
for ci, c in enumerate(clusters):
    v = evecs[:, c[0]]
    for ri, r in enumerate(rels):
        P[ci, ri] = float(v @ (D[r] @ v))

print("P-matrix (rows = eigenspaces [dim], cols = (2,2), (1,2), (1,1), (0,2), (0,1), (0,0)):")
for ci, c in enumerate(clusters):
    print(f"  V_{ci} (dim {len(c):2d}): " + "  ".join(f"{P[ci, ri]:6.1f}" for ri in range(len(rels))))

B = np.zeros((14, 84))
for idx, (a, b) in enumerate(pairs):
    B[a, idx] = B[b, idx] = 1.0
BtB = B.T @ B
print("Check B^T B = 2 I + D_{12} + D_{11}:", np.allclose(BtB, 2*D[(2,2)] + D[(1,2)] + D[(1,1)]))

for ci, c in enumerate(clusters):
    v = evecs[:, c[0]]
    eig_BtB = float(v @ (BtB @ v))
    print(f"  V_{ci} (dim {len(c):2d}): eig(B^T B) = {eig_BtB:6.1f}  ({'col(B^T)' if eig_BtB > 0.5 else 'ker(B)'})")

print("\n=== EIGENVALUES OF bar(A_M)(x=p12, y=p02) ON EVERY EIGENSPACE ===")
for ci, c in enumerate(clusters):
    c0 = P[ci,2]/10 + P[ci,4]/10 + 8*P[ci,5]/40
    cx = P[ci,1] - P[ci,2]/10 - P[ci,4]/10 + 2*P[ci,5]/40
    cy = P[ci,3] - P[ci,4]/10 + P[ci,5]/40
    print(f"  V_{ci} (dim {len(c):2d}): eig(bar A_M) = {c0:7.4f} + ({cx:7.4f})*p12 + ({cy:7.4f})*p02")


print("\nKey insight: Every C_4 of (1,2)-edges inside Q_{ij} is an induced K_3 □ K_3 = srg(9,4,1,2)!")
print("Wait: Can srg(99,14,1,2) contain an induced srg(9,4,1,2)?!")
print("Haemers bound on ANY 9-vertex induced subgraph S of srg(99,14,1,2): avg_deg(S) <= (9*14 + 90*3)/99 = 4.0000 EXACTLY!")
print("Wait: EVERY vertex in S=srg(9,4,1,2) has 10 edges to V\\S (90 vertices), so EVERY vertex outside S has EXACTLY 1 neighbor in S!")
EOF
