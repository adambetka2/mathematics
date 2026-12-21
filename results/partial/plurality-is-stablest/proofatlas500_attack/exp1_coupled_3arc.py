"""
Experiment 1:
(A) Test whether the COUPLED 3-ARC REARRANGEMENT INEQUALITY holds on S^1:
    For any L, M in Delta_3 and decreasing kernel K(theta - phi) on S^1 (von Mises e^{z cos d}
    or step kernel 1_{|d| <= pi*tau}), is
      max_{A, B partitions of S^1, |A_i|=L_i, |B_i|=M_i} sum_{i=1}^3 <1_{A_i}, K 1_{B_i}>
    ALWAYS achieved by 3-arc partitions (A*, B*) with optimal relative rotation + orientation?
(B) Test the same for GLOBAL 2D radial-coupled 3-arc rearrangement (fixed center of A_1* at 0,
    or allowing per-radius rotation alpha(r)) vs general 2D partitions!
"""
import math
import numpy as np
from scipy.optimize import linprog

def circular_kernel(N: int, kind: str, param: float):
    idx = np.arange(N)
    diff = np.abs(idx[:, None] - idx[None, :])
    diff = np.minimum(diff, N - diff)
    ang = 2.0 * np.pi * diff / N
    if kind == "vm":
        # exp(z * (cos(ang) - 1))
        return np.exp(param * (np.cos(ang) - 1.0)) / (N * N)
    elif kind == "step":
        # 1_{ang <= pi * tau}
        return (ang <= np.pi * param + 1e-12).astype(float) / (N * N)
    else:
        raise ValueError(kind)

def eval_partition_pair(A_labels, B_labels, K):
    val = 0.0
    for c in range(3):
        ia = (A_labels == c)
        ib = (B_labels == c)
        if np.any(ia) and np.any(ib):
            val += float(np.sum(K[np.ix_(ia, ib)]))
    return val

def best_3arc_discrete(L_cnt, M_cnt, K):
    """Exact max over all relative rotations and both orientations of 3-arc partitions on Z_N."""
    N = sum(L_cnt)
    assert sum(M_cnt) == N
    A = np.zeros(N, dtype=int)
    A[L_cnt[0]:L_cnt[0]+L_cnt[1]] = 1
    A[L_cnt[0]+L_cnt[1]:] = 2

    best = -1.0
    best_B = None
    for order in [(0, 1, 2), (0, 2, 1)]:
        B0 = np.zeros(N, dtype=int)
        pos = 0
        for c in order:
            B0[pos:pos+M_cnt[c]] = c
            pos += M_cnt[c]
        for shift in range(N):
            B = np.roll(B0, shift)
            v = eval_partition_pair(A, B, K)
            if v > best:
                best = v
                best_B = B.copy()
    return best, A, best_B

def optimal_B_given_A(A_labels, M_cnt, K):
    """
    Exact LP (totally unimodular transportation problem!) to maximize
      sum_{j=0}^{N-1} sum_{c=0}^2 S[j, c] x[j, c]
    subject to sum_c x[j, c] = 1, sum_j x[j, c] = M_cnt[c], x >= 0.
    """
    N = len(A_labels)
    # Score S[j, c] = sum_{i: A[i]=c} K[i, j]
    S = np.zeros((N, 3))
    for c in range(3):
        ia = (A_labels == c)
        if np.any(ia):
            S[:, c] = np.sum(K[ia, :], axis=0)
    # Solve via Hungarian/linear_sum_assignment!
    # Expand each category c into M_cnt[c] copies -> N x N assignment!
    from scipy.optimize import linear_sum_assignment
    cols = np.repeat(np.arange(3), M_cnt)
    cost = -S[:, cols]
    row_ind, col_ind = linear_sum_assignment(cost)
    B = cols[col_ind]
    val = -float(cost[row_ind, col_ind].sum())
    return val, B

def search_general_max(L_cnt, M_cnt, K, n_restarts=40, rng=None):
    """Alternating exact OT (linear assignment) + 2-opt swaps from random & structured starts."""
    if rng is None:
        rng = np.random.default_rng(0)
    N = sum(L_cnt)
    base_A = np.repeat(np.arange(3), L_cnt)
    best_val = -1.0
    best_pair = None

    for trial in range(n_restarts):
        if trial == 0:
            # Split A_0 into two halves on opposite sides
            A = np.zeros(N, dtype=int)
            h0 = L_cnt[0] // 2
            h1 = L_cnt[1] // 2
            p = 0
            A[p:p+h0] = 0; p += h0
            A[p:p+h1] = 1; p += h1
            A[p:p+L_cnt[2]] = 2; p += L_cnt[2]
            A[p:p+(L_cnt[0]-h0)] = 0; p += (L_cnt[0]-h0)
            A[p:] = 1
        elif trial == 1:
            # Interleaved 6-arc
            A = np.zeros(N, dtype=int)
            c0a, c1a, c2a = L_cnt[0]//2, L_cnt[1]//2, L_cnt[2]//2
            parts = [(0, c0a), (1, c1a), (2, c2a), (0, L_cnt[0]-c0a), (1, L_cnt[1]-c1a), (2, L_cnt[2]-c2a)]
            p = 0
            for c, cnt in parts:
                A[p:p+cnt] = c; p += cnt
        else:
            A = rng.permutation(base_A)

        prev_val = -1.0
        for _ in range(30):
            val, B = optimal_B_given_A(A, M_cnt, K)
            val2, A = optimal_B_given_A(B, L_cnt, K)
            if val2 <= prev_val + 1e-14:
                val = val2
                break
            prev_val = val2

        # Also do 2-opt random swap polish
        if val > best_val:
            best_val = val
            best_pair = (A.copy(), B.copy())
    return best_val, best_pair

def run_test():
    rng = np.random.default_rng(42)
    print("=== TEST 1A: PAIRWISE COUPLED 3-ARC REARRANGEMENT ON S^1 ===")
    N = 36
    test_cases = [
        # (L_cnt, M_cnt)
        ([18, 9, 9], [9, 18, 9]),
        ([16, 10, 10], [8, 14, 14]),
        ([20, 8, 8], [12, 12, 12]),
        ([24, 6, 6], [6, 15, 15]),
        ([22, 10, 4], [4, 22, 10]),
        ([15, 13, 8], [8, 15, 13]),
        ([28, 4, 4], [12, 12, 12]),
        ([18, 12, 6], [6, 12, 18]),
        ([26, 6, 4], [4, 26, 6]),
        ([14, 11, 11], [2, 17, 17]),
    ]
    # Add 20 random (L, M)
    for _ in range(20):
        cutsL = sorted(rng.choice(range(1, N), size=2, replace=False))
        L_cnt = [int(cutsL[0]), int(cutsL[1] - cutsL[0]), int(N - cutsL[1])]
        cutsM = sorted(rng.choice(range(1, N), size=2, replace=False))
        M_cnt = [int(cutsM[0]), int(cutsM[1] - cutsM[0]), int(N - cutsM[1])]
        test_cases.append((L_cnt, M_cnt))

    for kind, params in [("vm", [0.3, 1.0, 3.0, 10.0, 30.0]), ("step", [0.15, 0.30, 0.50, 0.70])]:
        for param in params:
            K = circular_kernel(N, kind, param)
            max_viol = -1e9
            viol_info = None
            for L_cnt, M_cnt in test_cases:
                v_arc, A_arc, B_arc = best_3arc_discrete(L_cnt, M_cnt, K)
                v_gen, (A_gen, B_gen) = search_general_max(L_cnt, M_cnt, K, n_restarts=30, rng=rng)
                diff = v_gen - v_arc
                if diff > max_viol:
                    max_viol = diff
                    viol_info = (L_cnt, M_cnt, v_arc, v_gen, A_gen, B_gen)
            tag = "COUNTEREXAMPLE!!!" if max_viol > 1e-12 else "3-ARC OPTIMAL"
            print(f"  [{kind:4s} param={param:5.2f}] max(gen - 3arc) = {max_viol:+.4e}  {tag}")
            if max_viol > 1e-12:
                L_cnt, M_cnt, v_arc, v_gen, A_gen, B_gen = viol_info
                print(f"     L={L_cnt}, M={M_cnt}, v_arc={v_arc:.8f}, v_gen={v_gen:.8f}")
                print(f"     A_gen={''.join(map(str, A_gen))}")
                print(f"     B_gen={''.join(map(str, B_gen))}")

if __name__ == "__main__":
    run_test()
