import itertools
import numpy as np
from scipy.optimize import linprog

def build_m0n(n=9):
    divs, div_idx = [], {}
    for k in range(2, n // 2 + 1):
        for S in itertools.combinations(range(n), k):
            if 2 * k == n and 0 not in S: continue
            div_idx[S] = len(divs)
            divs.append(S)
    ndiv = len(divs)
    def canon(S):
        if len(S) > n // 2 or (2 * len(S) == n and 0 not in S):
            S = tuple(i for i in range(n) if i not in S)
        return tuple(sorted(S))
    def gen_parts(idx, blocks):
        if idx == n:
            if len(blocks) == 4: yield tuple(tuple(b) for b in blocks)
            return
        if n - idx > 4 - len(blocks):
            for i in range(len(blocks)):
                blocks[i].append(idx)
                yield from gen_parts(idx + 1, blocks)
                blocks[i].pop()
        if len(blocks) < 4:
            blocks.append([idx])
            yield from gen_parts(idx + 1, blocks)
            blocks.pop()
    f_rows = []
    for A, B, C, D in gen_parts(0, []):
        v = np.zeros(ndiv, dtype=np.int8)
        for S in (A+B, A+C, A+D):
            cS = canon(S)
            if 2 <= len(cS) <= n - 2: v[div_idx[cS]] += 1
        for S in (A, B, C, D):
            if len(S) >= 2: v[div_idx[canon(S)]] -= 1
        f_rows.append(v)
    return divs, div_idx, canon, np.array(f_rows, dtype=float)


for n_test in [6, 9]:
    divs, div_idx, canon, F = build_m0n(n_test)
    _, Svals, Vt = np.linalg.svd(F, full_matrices=False)
    rk = int(np.sum(Svals > 1e-8))
    print(f"Mbar_{{0,{n_test}}}: ndiv={len(divs)}, nF={len(F)}, rank(F)={rk} (expected {2**(n_test-1) - n_test*(n_test-1)//2 - 1})")
    K = Vt[rk:]

    f_sum = F.sum(axis=0)

    rng = np.random.default_rng(42)
    A_eq = np.vstack([K, f_sum[None, :]])
    b_eq = np.zeros(len(K) + 1); b_eq[-1] = 1.0

    ntrials = 10 if n_test == 6 else 25
    non_eff = 0
    min_eff_margin = 1e9
    for t_i in range(ntrials):
        if t_i < 5:
            c = np.zeros(len(divs))
            target_sz = [2, 3, 4, 2, 3][t_i]
            for j, S in enumerate(divs):
                if len(S) == target_sz:
                    c[j] = 1.0 if (t_i < 3) else rng.choice([-1.0, 1.0])
        else:
            c = rng.standard_normal(len(divs))
        res = linprog(c, A_ub=-F, b_ub=np.zeros(len(F)), A_eq=A_eq, b_eq=b_eq, bounds=[(None, None)] * len(divs), method='highs')
        if not res.success:
            continue
        d = res.x
        nK = len(K)
        c2 = np.zeros(nK + 1); c2[-1] = -1.0
        A2 = np.hstack([-K.T, np.ones((len(divs), 1))])
        b2 = d
        res2 = linprog(c2, A_ub=A2, b_ub=b2, bounds=[(None, None)] * (nK + 1), method='highs')
        margin = -res2.fun if res2.success else -999.0
        if margin < min_eff_margin:
            min_eff_margin = margin
        if margin < -1e-7:
            non_eff += 1
            print(f"  [n={n_test} trial {t_i}] NON-EFFECTIVE-BOUNDARY F-NEF RAY FOUND! margin={margin:.6e}")
    print(f"  Summary n={n_test}: tested {ntrials} extremal F-nef rays, non-effective-boundary = {non_eff}, min margin = {min_eff_margin:+.6e}")
