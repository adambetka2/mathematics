python3 - <<'EOF'
import numpy as np
from itertools import combinations

n_K4 = 0
n_diam = 0
n_C4 = 2079
n_Paw = 231 * 36
n_Claw = 99 * 280
n_K3K1 = 231 * 60
n_P4 = 693 * 132
n_2K2 = 693 * 666 // 2 - 2 * n_C4 - n_P4
n_P3K1 = 8316 * 96 - (4*n_C4 + 2*n_Paw + 3*n_Claw + 2*n_P4)
n_K2_2K1 = (49896 * 96 - (1*n_Paw + 3*n_K3K1 + 2*n_P4 + 4*n_2K2 + 2*n_P3K1)) // 2
total_4 = 99*98*97*96 // 24
n_I4 = total_4 - (n_K4 + n_diam + n_C4 + n_Paw + n_Claw + n_K3K1 + n_P4 + n_2K2 + n_P3K1 + n_K2_2K1)

counts4 = {
    'K4': n_K4, 'Diam': n_diam, 'C4': n_C4, 'Paw': n_Paw,
    'Claw': n_Claw, 'K3+K1': n_K3K1, 'P4': n_P4, '2K2': n_2K2,
    'P3+K1': n_P3K1, 'K2+2K1': n_K2_2K1, 'I4': n_I4
}
print("=== ALL 11 FOUR-VERTEX SUBGRAPH COUNTS (100% FORCED!) ===")
for k, val in counts4.items():
    print(f"  {k:8s}: {val:10d}")
i3_check = 1*n_Claw + 1*n_P3K1 + 2*n_K2_2K1 + 4*n_I4
print("I3 consistency check:", i3_check, "vs 98406 * 96 =", 98406 * 96, "match:", i3_check == 98406 * 96)
e_sum = 4*n_C4 + 4*n_Paw + 3*n_Claw + 3*n_K3K1 + 3*n_P4 + 2*n_2K2 + 2*n_P3K1 + 1*n_K2_2K1
print("Edge sum check:", e_sum, "vs 693 * C(97,2) =", 693 * 97 * 96 // 2, "match:", e_sum == 693 * 97 * 96 // 2)


print("\n=== CHECKING B^T A_N B MOD 2 (F_2 SCHUR COMPLEMENT ON 84 VERTICES) ===")
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
B = np.zeros((14, 84), dtype=int)
for idx, (i, j) in enumerate(pairs):
    B[i, idx] = 1
    B[j, idx] = 1
A_N = np.zeros((14, 14), dtype=int)
for m in range(7):
    A_N[2*m, 2*m+1] = A_N[2*m+1, 2*m] = 1

def rank_mod2(M):
    A = (M.copy() % 2).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = np.where(A[r:, c] == 1)[0]
        if len(piv) == 0:
            continue
        p = r + piv[0]
        A[[r, p]] = A[[p, r]]
        mask = A[:, c] == 1
        mask[r] = False
        A[mask] ^= A[r]
        r += 1
    return r

print("rank_{F_2}(B) =", rank_mod2(B))
print("rank_{F_2}(B^T A_N B) =", rank_mod2(B.T @ A_N @ B))
EOF
