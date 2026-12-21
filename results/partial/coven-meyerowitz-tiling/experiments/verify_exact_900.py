import math
import numpy as np
from fractions import Fraction
from sympy import divisors, factorint, totient, mobius
import scipy.optimize as opt
from scipy.sparse import lil_matrix

def ramanujan_matrix(M):
    divs = divisors(M)
    D = len(divs)
    K = np.zeros((D, D), dtype=np.float64)
    for i, d in enumerate(divs):
        for j, g in enumerate(divs):
            q = d // math.gcd(d, g)
            K[i, j] = float(mobius(q)) / float(totient(q))
    return divs, K

def check_exact(M, S_A, S_B, d_star, min_gap=1.0, time_limit=15.0):
    divs, K = ramanujan_matrix(M)
    D = len(divs)
    idx = {d: i for i, d in enumerate(divs)}
    size_A = 1
    for s in S_A: size_A *= list(factorint(s).keys())[0]
    size_B = M // size_A

    # Use tighter big-M and tight feasibility tol!
    n_vars = 4 * D
    lb = np.zeros(n_vars); ub = np.zeros(n_vars); integrality = np.zeros(n_vars)
    for j, g in enumerate(divs):
        phi_Mg = int(totient(M // g))
        if g == M:
            lb[j] = ub[j] = float(size_A)
            lb[D + j] = ub[D + j] = float(size_B)
        else:
            ub[j] = float(min(size_A * (size_A - 1), size_A * phi_Mg))
            ub[D + j] = float(min(size_B * (size_B - 1), size_B * phi_Mg))
        lb[2*D + j] = 0.0; ub[2*D + j] = 1.0; integrality[2*D + j] = 1
        lb[3*D + j] = 0.0; ub[3*D + j] = 1.0; integrality[3*D + j] = 1

    for s in S_A: lb[3*D + idx[s]] = ub[3*D + idx[s]] = 1.0
    for s in S_B: lb[3*D + idx[s]] = ub[3*D + idx[s]] = 0.0
    lb[3*D + idx[d_star]] = ub[3*D + idx[d_star]] = 0.0

    rows, lhs_list, rhs_list = [], [], []
    def add_row(entries, lo, hi):
        rows.append(entries); lhs_list.append(lo); rhs_list.append(hi)

    add_row([(j, 1.0) for j in range(D)], float(size_A**2), float(size_A**2))
    add_row([(D + j, 1.0) for j in range(D)], float(size_B**2), float(size_B**2))

    for j, g in enumerate(divs):
        if g < M:
            add_row([(j, 1.0), (2*D + j, -ub[j])], -np.inf, 0.0)
            add_row([(D + j, 1.0), (2*D + j, ub[D + j])], -np.inf, ub[D + j])

    for i, d in enumerate(divs):
        if d == 1: continue
        f_entries = [(j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        b_entries = [(D + j, K[i, j]) for j in range(D) if abs(K[i, j]) > 1e-12]
        if d == d_star:
            add_row(f_entries, min_gap, np.inf)
            add_row(b_entries, 0.0, 0.0)
        elif d in S_A:
            add_row(f_entries, 0.0, 0.0)
            add_row(b_entries, min_gap, np.inf)
        elif d in S_B:
            add_row(f_entries, min_gap, np.inf)
            add_row(b_entries, 0.0, 0.0)
        else:
            add_row(f_entries, 0.0, np.inf)
            add_row(f_entries + [(3*D + i, float(size_A**2))], -np.inf, float(size_A**2))
            add_row(b_entries, 0.0, np.inf)
            add_row(b_entries + [(3*D + i, -float(size_B**2))], -np.inf, 0.0)

    A_mat = lil_matrix((len(rows), n_vars), dtype=np.float64)
    for r_idx, entries in enumerate(rows):
        for col, val in entries: A_mat[r_idx, col] += val
    c = np.zeros(n_vars)
    i_star = idx[d_star]
    for j in range(D): c[j] = -K[i_star, j]

    res = opt.milp(c=c, integrality=integrality, bounds=opt.Bounds(lb, ub),
                   constraints=opt.LinearConstraint(A_mat.tocsc(), np.array(lhs_list), np.array(rhs_list)),
                   options={'time_limit': time_limit})
    if not res.success:
        print(f"M={M}, S_A={S_A}, d*={d_star:3d}: status={res.status} ({res.message[:40]})")
        return
    xp_bin = np.round(res.x[2*D:3*D]).astype(int)
    yf_bin = np.round(res.x[3*D:4*D]).astype(int)
    
    # Now solve EXACT ZERO-SLACK LP for f and b separately!
    f_lb = np.zeros(D); f_ub = np.array([ub[j] if (divs[j]==M or xp_bin[j]==1) else 0.0 for j in range(D)])
    f_lb[idx[M]] = f_ub[idx[M]] = float(size_A)
    A_eq_f, b_eq_f = [np.ones(D)], [float(size_A**2)]
    A_ub_f, b_ub_f = [], []
    for i, d in enumerate(divs):
        if d == 1: continue
        if d in S_A or (d != d_star and d not in S_B and yf_bin[i] == 1):
            A_eq_f.append(K[i]); b_eq_f.append(0.0)
        elif d == d_star or d in S_B:
            A_ub_f.append(-K[i]); b_ub_f.append(-min_gap)
        else:
            A_ub_f.append(-K[i]); b_ub_f.append(0.0)
    rf = opt.linprog(-K[idx[d_star]], A_ub=np.array(A_ub_f), b_ub=np.array(b_ub_f),
                     A_eq=np.array(A_eq_f), b_eq=np.array(b_eq_f), bounds=list(zip(f_lb, f_ub)), method='highs')

    b_lb = np.zeros(D); b_ub = np.array([ub[D+j] if (divs[j]==M or xp_bin[j]==0) else 0.0 for j in range(D)])
    b_lb[idx[M]] = b_ub[idx[M]] = float(size_B)
    A_eq_b, b_eq_b = [np.ones(D)], [float(size_B**2)]
    A_ub_b, b_ub_b = [], []
    for i, d in enumerate(divs):
        if d == 1: continue
        if d in S_B or d == d_star or (d not in S_A and yf_bin[i] == 0):
            A_eq_b.append(K[i]); b_eq_b.append(0.0)
        elif d in S_A:
            A_ub_b.append(-K[i]); b_ub_b.append(-min_gap)
        else:
            A_ub_b.append(-K[i]); b_ub_b.append(0.0)
    rb = opt.linprog(np.zeros(D), A_ub=np.array(A_ub_b), b_ub=np.array(b_ub_b),
                     A_eq=np.array(A_eq_b), b_eq=np.array(b_eq_b), bounds=list(zip(b_lb, b_ub)), method='highs')

    print(f"M={M}, S_A={S_A}, d*={d_star:3d}: MILP_ok, exact_f={rf.success}, exact_b={rb.success}")
    if rf.success and rb.success:
        f = rf.x; b = rb.x
        Fhat = K @ f; Ghat = K @ b
        ov_p = max(f[j]*b[j] for j in range(D) if divs[j] < M)
        ov_f = max(Fhat[i]*Ghat[i] for i in range(D) if divs[i] > 1)
        print(f"  EXACT PD WEAK TILING! Fhat[d*]={Fhat[idx[d_star]]:.4f}, ov_phys={ov_p:.2e}, ov_four={ov_f:.2e}")
        print(f"  f = {[(divs[j], round(f[j], 4)) for j in range(D) if f[j] > 1e-6]}")
        print(f"  b = {[(divs[j], round(b[j], 4)) for j in range(D) if b[j] > 1e-6]}")
        print(f"  Fhat>0 = {[(divs[i], round(Fhat[i], 4)) for i in range(D) if Fhat[i] > 1e-6]}")
        print(f"  Ghat>0 = {[(divs[i], round(Ghat[i], 4)) for i in range(D) if Ghat[i] > 1e-6]}")

for S_A, S_B, d_star in [
    ([4, 9, 25], [2, 3, 5], 36),
    ([4, 9, 5], [2, 3, 25], 20),
    ([4, 9, 5], [2, 3, 25], 36),
    ([4, 9, 5], [2, 3, 25], 45),
    ([4, 9, 5], [2, 3, 25], 180),
]:
    check_exact(900, S_A, S_B, d_star, min_gap=1.0, time_limit=10.0)
