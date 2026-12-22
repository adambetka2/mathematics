python3 - <<'EOF'
import numpy as np
from fractions import Fraction


v, k, lam, mu = 99, 14, 1, 2

def triple_counts(e_uv, e_uw, e_vw):
    d_u = k - e_uv - e_uw
    d_v = k - e_uv - e_vw
    d_w = k - e_uw - e_vw
    c_uv = (lam if e_uv else mu) - e_uw * e_vw
    c_uw = (lam if e_uw else mu) - e_uv * e_vw
    c_vw = (lam if e_vw else mu) - e_uv * e_uw
    valid = []
    for t in range(0, 5):
        n111 = t
        n110 = c_uv - t
        n101 = c_uw - t
        n011 = c_vw - t
        n100 = d_u - n111 - n110 - n101
        n010 = d_v - n111 - n110 - n011
        n001 = d_w - n111 - n101 - n011
        n000 = (v - 3) - (n111 + n110 + n101 + n011 + n100 + n010 + n001)
        arr = [n111, n110, n101, n011, n100, n010, n001, n000]
        if all(x >= 0 for x in arr):
            valid.append((t, dict(zip(['111','110','101','011','100','010','001','000'], arr))))
    return valid

for name, edges in [("Triangle (3)", (1,1,1)), ("Path P3 (2)", (1,0,1)), ("Edge+iso (1)", (1,0,0)), ("Indep (0)", (0,0,0))]:
    print(f"\n{name}:")
    for t, d in triple_counts(*edges):
        print(f"  n111={t}: {d}")


print("\n=== EXACT 2-ADIC / F_2 DECOMPOSITION ===")
print("63 * P_54 = 36 I + 9 A - 2 J  (63 is odd => P_54 in Z_2^{99x99} => rank_{F_2}(A) = 54 EXACTLY!)")
print("77 * P_44 = 33 I - 11 A + J   (77 is odd => P_44 in Z_2^{99x99} => rank_{F_2}(I+A+J) = 44 EXACTLY!)")
print("99 * P_1  = J                 (99 is odd => P_1  in Z_2^{99x99} => rank_{F_2}(J) = 1 EXACTLY!)")


A15 = np.zeros((15, 15), dtype=int)
for i in range(1, 15):
    A15[0, i] = A15[i, 0] = 1
for m in range(7):
    A15[1 + 2*m, 2 + 2*m] = A15[2 + 2*m, 1 + 2*m] = 1

N15 = (A15 - 3 * np.eye(15, dtype=int)) % 7
def rank_mod_p(M, p):
    A = M.copy() % p
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), -1, p)
        A[r] = (A[r] * inv) % p
        for i in range(rows):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r

print("\n=== MOD 7 RANK OF 15x15 SUBMATRIX {u} U N(u) ===")
print("rank_{F_7}((A - 3I)[u U N(u)]) =", rank_mod_p(N15, 7))
B_int = np.zeros((14, 84), dtype=int)
pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if i//2 != j//2]
for idx, (i, j) in enumerate(pairs):
    B_int[i, idx] = 1
    B_int[j, idx] = 1
N_15_99 = np.zeros((15, 99), dtype=int)
N_15_99[:, :15] = N15
N_15_99[1:15, 15:] = B_int % 7
print("rank_{F_7}((A - 3I)[u U N(u), all 99]) =", rank_mod_p(N_15_99, 7))

print("rank_{F_3}((A - 3I)[u U N(u), all 99]) =", rank_mod_p((np.block([[A15 - 3*np.eye(15, dtype=int), np.vstack([np.zeros((1,84), dtype=int), B_int])]])), 3))
EOF
