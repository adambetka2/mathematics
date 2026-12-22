python3 - <<'EOF'
import numpy as np
from itertools import combinations, product
from math import comb


print("=== CHECKING SPARSE PAVING MATROIDS: CAN h_{r-1} > min(m, r) * h_r?! ===")

steiner_systems = [
    ("Fano S(2,3,7)", 2, 3, 7),
    ("PG(2,3) S(2,4,13)", 2, 4, 13),
    ("PG(2,4) S(2,5,21)", 2, 5, 21),
    ("AG(2,3) S(2,3,9)", 2, 3, 9),
    ("AG(3,2) S(3,4,8)", 3, 4, 8),
    ("S(3,4,10) inversive", 3, 4, 10),
    ("S(3,4,14)", 3, 4, 14),
    ("S(3,5,17) inversive", 3, 5, 17),
    ("S(3,6,22) Witt", 3, 6, 22),
    ("S(4,5,11) Witt M11", 4, 5, 11),
    ("S(4,7,23) Witt M23", 4, 7, 23),
    ("S(5,6,12) Witt M12", 5, 6, 12),
    ("S(5,8,24) Witt M24", 5, 8, 24),
    ("PG(3,2) planes S(3,7,15)? no, PG(2,q)", 2, 6, 31),
    ("S(3,5,26) inversive", 3, 5, 26),
    ("S(3,6,26)? wait S(3,q+1,q^2+1) q=7", 3, 8, 50),
    ("S(3,q+1,q^2+1) q=5", 3, 6, 26),
    ("S(3,q+1,q^2+1) q=4", 3, 5, 17),
    ("S(2,q,q^2) AG(2,q) q=5", 2, 5, 25),
    ("S(2,q+1,q^2+q+1) PG(2,5)", 2, 6, 31),
]

for name, t, k, n in steiner_systems:
    r = t + 1
    m = n - r
    if comb(n, t) % comb(k, t) != 0:
        continue
    b = comb(n, t) // comb(k, t)
    dep_r = b * comb(k, r)
    f_r = comb(n, r) - dep_r
    h_prev = comb(n - 2, r - 1)
    h_r = comb(n - 1, r) - dep_r
    max_h_prev_from_hr = min(m, r) * h_r
    ratio = h_prev / max_h_prev_from_hr if max_h_prev_from_hr > 0 else float('inf')
    print(f"  {name:30s}: r={r}, m={m:2d}, h_{{r-1}}={h_prev:8d}, h_r={h_r:8d}, ratio h_{{r-1}}/(min(m,r)*h_r) = {ratio:.4f}")
EOF
