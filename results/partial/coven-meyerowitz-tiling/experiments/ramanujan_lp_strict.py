import sys
sys.path.insert(0, '.scratch/cm398_exp')
import time
import numpy as np
from ramanujan_lp import check_ramanujan_t2, get_t2_targets

print("=== STRICT (S_A cap S_B = empty, Fhat_s >= 1 for s in S_B, Ghat_s >= 1 for s in S_A) ===")
print("\n--- M = 36 ---")
for S_A, S_B in [([4, 9], [2, 3]), ([2, 3], [4, 9]), ([4, 3], [2, 9])]:
    for d_star in get_t2_targets(S_A):
        res, divs, K = check_ramanujan_t2(36, S_A, S_B, d_star, require_int=False, use_gap=True, time_limit=5.0)
        if res.success:
            D = len(divs)
            f = res.x[:D]; b = res.x[D:2*D]
            Fhat = K @ f; Ghat = K @ b
            print(f"  S_A={S_A}, d*={d_star:2d}: FEASIBLE! max Fhat_d*={Fhat[divs.index(d_star)]:.4f}")
            print(f"    f = {[(divs[j], round(f[j],3)) for j in range(D) if f[j]>1e-5]}")
            print(f"    b = {[(divs[j], round(b[j],3)) for j in range(D) if b[j]>1e-5]}")
            print(f"    zero(Fhat)={[divs[i] for i in range(D) if Fhat[i]<1e-5]}")
            print(f"    zero(Ghat)={[divs[i] for i in range(D) if Ghat[i]<1e-5]}")
        else:
            print(f"  S_A={S_A}, d*={d_star:2d}: INFEASIBLE! ({res.message})")

print("\n--- M = 72 ---")
for S_A, S_B in [([8, 9], [2, 4, 3]), ([2, 4, 9], [8, 3]), ([4, 8, 9], [2, 3]), ([2, 3], [4, 8, 9])]:
    for d_star in get_t2_targets(S_A):
        res, divs, K = check_ramanujan_t2(72, S_A, S_B, d_star, require_int=False, use_gap=True, time_limit=5.0)
        print(f"  S_A={S_A}, d*={d_star:2d}: {'FEASIBLE max='+f'{-res.fun:.4f}' if res.success else 'INFEASIBLE'}")

print("\n--- M = 900 ---")
for S_A, S_B in [([4, 9, 25], [2, 3, 5]), ([2, 3, 5], [4, 9, 25]), ([4, 9, 5], [2, 3, 25])]:
    for d_star in get_t2_targets(S_A):
        t0 = time.time()
        res, divs, K = check_ramanujan_t2(900, S_A, S_B, d_star, require_int=False, use_gap=True, time_limit=10.0)
        dt = time.time() - t0
        if res.success:
            print(f"  S_A={S_A}, d*={d_star:3d}: FEASIBLE max={-res.fun:.4f} ({dt:.2f}s)")
        else:
            print(f"  S_A={S_A}, d*={d_star:3d}: INFEASIBLE/STATUS={res.status} ({res.message[:40]}) ({dt:.2f}s)")
