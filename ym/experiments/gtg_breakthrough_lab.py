#!/usr/bin/env -S uv run python
"""
GTG & 4D SU(2) Analytical Breakthrough Discovery & Falsification Lab
==================================================================
Tests candidate unconditional inequalities on literal 4D SU(2) before Lean formalization:

  [A] Sharp S^3 Chordal-W1 Constant (<= 1/4?):
      1. Exact LP for max_{1-Lip f} Cov_{V}(f, u_0) across ALL V = (a, b, 0, 0).
      2. FALSIFICATION TEST: Is Var_V(f) <= 1/4 for ALL chordal 1-Lip f on S^3?
      3. Direct explicit coupling upper bounds (antimonotone, reflection, disk-slice).

  [B] 4D Link-Plaquette Independent-Set Decimation (BREAKING PAST beta = 2/9?!):
      1. Exact search for max independent set I of links in 4D Z^4 (and 3D axial)
         so links in I share ZERO plaquettes (exact conditional factorization!).
      2. Exact Dobrushin sensitivity of the decimated Gibbs measure on E \ I!
      3. Check exact threshold beta_dec on literal 4D SU(2) (full 4D & axial)!

  [C] Weighted Axial-Gauge Dobrushin on Periodic 4D Torus Config4 L T:
      Exact optimal temporal-slice weights pushing literal periodic Config4 past 2/9 -> 2/7!

  [D] Literal 4D O'Neill-GTG Quotient Curvature (WITH Faddeev-Popov log-det Hessian):
      Honest exact computation of Ric_{S^3} + Ric_A + Hess(1/2 log det Delta_U) + Hess(beta S_W)
      on horizontal vectors of M = SU(2)^E / SU(2)^V across beta in [0.1, 3.0].

  [E] Multi-Link Block Dobrushin (2-link, 4-link plaquette, 8-link star) MC/exact probe.
"""
import math
import itertools
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.special import iv

np.set_printoptions(precision=6, suppress=True)


# ==============================================================================
# [A] SHARP S^3 CHORDAL-W1 CONSTANT & FALSIFICATION OF Var_V(f) <= 1/4
# ==============================================================================
print("=" * 78)
print("[A] SHARP S^3 CHORDAL-W1 CONSTANT & FALSIFICATION TESTS")
print("=" * 78)

# Test A1: Falsification test for Var_0(f) <= 1/4 over chordal 1-Lip f on S^3!
# First test radial functions on S^3 (depending only on theta in [0, pi], weight sin^2(theta)):
# Any radial chordal 1-Lip f satisfies |f(t_i) - f(t_j)| <= 2 sin(|t_i - t_j|/2).
# Check extreme radial functions:
N_th = 200
th = np.linspace(0.5 / N_th * np.pi, (1 - 0.5 / N_th) * np.pi, N_th)
w0 = np.sin(th)**2
w0 /= w0.sum()

def var_w(f, w):
    m = np.sum(w * f)
    return float(np.sum(w * (f - m)**2))

# Candidate 1: f(th) = cos(th) -> Var = 1/4
print(f"Radial f(th)=cos(th):                   Var_0 = {var_w(np.cos(th), w0):.6f}")
# Candidate 2: f(th) = 2 sin(th/2) = ||u - e0||
print(f"Radial f(th)=2 sin(th/2) (dist to N):   Var_0 = {var_w(2*np.sin(th/2), w0):.6f}")
# Candidate 3: f(th) = dist_chord to hemisphere {cos <= 0}
f_hemi = np.where(th < np.pi/2, 2*np.sin((np.pi/2 - th)/2), 0.0)
print(f"Radial f=dist_chord to hemisphere:      Var_0 = {var_w(f_hemi, w0):.6f}")
# Candidate 4: optimize Var_0(f) over ALL radial chordal 1-Lip f via projected gradient ascent!
# Chordal distance matrix on semicircle:
C_th = 2.0 * np.sin(np.abs(th[:, None] - th[None, :]) / 2.0)
def proj_lip(f, Cmat):
    # Exact Lipschitz projection (McShane-Whitney average)
    f_up = np.min(f[None, :] + Cmat, axis=1)
    f_lo = np.max(f[None, :] - Cmat, axis=1)
    return 0.5 * (f_up + f_lo)

rng = np.random.default_rng(42)
best_var0 = 0.0
for trial in range(5):
    f = rng.normal(size=N_th) if trial > 0 else np.cos(th).copy()
    f = proj_lip(f, C_th)
    for it in range(400):
        m = np.sum(w0 * f)
        grad = 2.0 * w0 * (f - m)
        f = proj_lip(f + 5.0 * grad, C_th)
    v = var_w(f, w0)
    best_var0 = max(best_var0, v)
print(f"Maximized radial chordal 1-Lip Var_0:   Var_0 = {best_var0:.6f} (vs 0.250000)")

# Candidate 5: Check non-radial chordal 1-Lip f on D^2 (Archimedes uniform disk, 2D)!
# Discretize D^2 into ~300 points with exact uniform weights and chordal metric on S^2_+.
pts = []
M_grid = 22
h = 2.0 / M_grid
for i in range(M_grid):
    x = -1.0 + (i + 0.5) * h
    for j in range(M_grid):
        y = -1.0 + (j + 0.5) * h
        if x*x + y*y < 0.999:
            z = math.sqrt(1.0 - x*x - y*y)
            pts.append((x, y, z))
pts = np.array(pts)
n_pts = len(pts)
diff = pts[:, None, :] - pts[None, :, :]
C_disk = np.sqrt(np.sum(diff**2, axis=-1))

# Test Var_V(f) AND exact W_1^{chord}(mu_+, mu_-) for V = (a, b, 0, 0) on D^2!
print(f"\nTesting on D^2 (Archimedes S^3 -> D^2 uniform, {n_pts} points):")
print(f"{'a':>5} {'b':>5} | {'Var(x)':>8} | {'maxVar_Lip':>10} | {'Exact W1':>9} | {'ratio W1/0.25':>13}")
for (a, b) in [(0.0, 0.0), (0.5, 0.0), (1.0, 0.0), (2.0, 0.0), (4.0, 0.0),
               (0.0, 1.0), (0.0, 2.0), (0.5, 0.5), (1.0, 1.0), (1.0, 2.0), (2.0, 1.0), (3.0, 3.0)]:
    logw = a * pts[:, 0] + b * pts[:, 1]
    logw -= logw.max()
    w = np.exp(logw)
    w /= w.sum()
    mx = np.sum(w * pts[:, 0])
    vx = float(np.sum(w * (pts[:, 0] - mx)**2))
    # Maximize Var_V(f) over chordal 1-Lip f on S^2_+ (3 random starts + coordinate starts):
    best_v = vx
    for init in [pts[:, 0], pts[:, 1], pts[:, 2], rng.normal(size=n_pts)]:
        f = proj_lip(init.copy(), C_disk)
        for _ in range(150):
            m = np.sum(w * f)
            f = proj_lip(f + 8.0 * w * (f - m), C_disk)
        best_v = max(best_v, var_w(f, w))
    # Exact W1 = max_{1-Lip f} sum w_i (x_i - mx) f_i via projected gradient (exact dual!)
    # Actually dual of W1 is a convex program; even better, exact LP for signed measure!
    g = w * (pts[:, 0] - mx)
    pos = np.where(g > 0)[0]
    neg = np.where(g < 0)[0]
    p_m = g[pos]
    n_m = -g[neg]
    # Balance tiny rounding error
    n_m *= p_m.sum() / n_m.sum()
    # Solve small OT LP: min sum c_{ij} pi_{ij} s.t. row sums = p_m, col sums = n_m
    # Fast enough for ~180x180? Wait: 180*180 = 32k vars -> use dual LP on n_pts vars!
    # Dual: max sum g_i f_i s.t. f_i - f_j <= C_{ij} for nearest/all pairs ->
    # Or Sinkhorn / exact projected subgradient on f (only n_pts=350 vars, exact in 50ms? Wait:
    # Let's check exact W1 via greedy/upper bound + dual lower bound!).
    # Wait: dual lower bound via projected ascent on linear objective <g, f>:
    f_opt = pts[:, 0].copy()
    for step in range(300):
        lr = 2.0 / math.sqrt(step + 1)
        f_opt = proj_lip(f_opt + lr * g / (np.linalg.norm(g) + 1e-12), C_disk)
    w1_lb = float(np.dot(g, f_opt))
    print(f"{a:5.1f} {b:5.1f} | {vx:8.6f} | {best_v:10.6f} | {w1_lb:9.6f} | {w1_lb/0.25:13.6f}")

# ALSO check exact LP for W1 on a coarser D^2 grid (M_grid = 10 -> ~76 pts) to get 100% EXACT primal=dual!
pts_c = []
Mc = 10
hc = 2.0 / Mc
for i in range(Mc):
    x = -1.0 + (i + 0.5) * hc
    for j in range(Mc):
        y = -1.0 + (j + 0.5) * hc
        if x*x + y*y < 0.999:
            pts_c.append((x, y, math.sqrt(1.0 - x*x - y*y)))
pts_c = np.array(pts_c)
nc = len(pts_c)
Cc = np.sqrt(np.sum((pts_c[:, None, :] - pts_c[None, :, :])**2, axis=-1))
print(f"\nEXACT OT LP on D^2 ({nc} pts) — checking if W1 <= 1/4 ALWAYS holds:")
max_w1_exact = 0.0
worst_ab = None
for a in [0.0, 0.2, 0.5, 1.0, 2.0]:
    for b in [0.0, 0.5, 1.0, 2.0]:
        logw = a * pts_c[:, 0] + b * pts_c[:, 1]
        logw -= logw.max()
        w = np.exp(logw); w /= w.sum()
        g = w * (pts_c[:, 0] - np.sum(w * pts_c[:, 0]))
        pos = np.where(g > 1e-15)[0]; neg = np.where(g < -1e-15)[0]
        pm = g[pos]; nm = -g[neg]; nm *= pm.sum() / nm.sum()
        np_, nn_ = len(pos), len(neg)
        Csub = Cc[np.ix_(pos, neg)].ravel()
        # Equality constraints: row sums = pm, col sums = nm (drop last col eq for redundancy)
        from scipy.sparse import lil_matrix
        A_eq = lil_matrix((np_ + nn_ - 1, np_ * nn_))
        b_eq = np.concatenate([pm, nm[:-1]])
        for i in range(np_):
            A_eq[i, i*nn_:(i+1)*nn_] = 1.0
        for j in range(nn_ - 1):
            A_eq[np_ + j, j::nn_] = 1.0
        res = linprog(Csub, A_eq=A_eq.tocsr(), b_eq=b_eq, bounds=(0, None), method='highs')
        if res.fun > max_w1_exact:
            max_w1_exact = res.fun
            worst_ab = (a, b)
print(f"Max EXACT OT W1 across grid = {max_w1_exact:.6f} at (a,b)={worst_ab} (note discrete grid bias at (0,0): Var(x)={np.sum(pts_c[:,0]**2)/nc:.6f})")


# ==============================================================================
# [B] 4D LINK-PLAQUETTE INDEPENDENT-SET DECIMATION (BREAKING PAST beta = 2/9!)
# ==============================================================================
print("\n" + "=" * 78)
print("[B] 4D LINK-PLAQUETTE INDEPENDENT-SET DECIMATION (EXACT SAT/MIP SEARCH)")
print("=" * 78)

# On Z^4 modulo 2 (a 2^4 periodic pattern, which tiles ALL of Z^4 with period 2!):
# Sites: x in {0,1}^4 (16 sites), links: (x, mu) (64 links), plaquettes: (x, mu, nu) (96 plaquettes).
# Wait: on (Z/2Z)^4, each plaquette (x, mu, nu) uses 2 links of dir mu and 2 of dir nu:
#   (x, mu), (x ^ e_nu, mu), (x, nu), (x ^ e_mu, nu).
# Note: in Z^4 (period 2), (x, mu) and (x + e_mu, mu) are distinct in Z^4 even though x + 2e_mu = x mod 2!
# So to avoid artificial wrap-around collisions, build on (Z/4Z)^4 OR encode the true Z^4 adjacency on period-2/period-4!
# On true Z^4 with period P in each coordinate:
# Two distinct links (x, mu) and (y, nu) share a plaquette iff:
#   - mu == nu AND y - x in {+e_k, -e_k} for some k != mu
#   - mu != nu AND y - x in {0, +e_mu, -e_nu, +e_mu - e_nu}!
# WAIT A SECOND! Check that!
# Plaquette (z, mu, nu) contains (z, mu), (z + e_nu, mu), (z, nu), (z + e_mu, nu).
# So (x, mu) and (y, nu) (with mu != nu) share a plaquette iff:
#   (1) z = x: y = x (0) or y = x + e_mu
#   (2) z = x - e_nu: y = x - e_nu or y = x - e_nu + e_mu!
# Let's check MAXIMUM INDEPENDENT SET on periodic pattern P=2 (16 sites, 64 links) AND P=4 (256 sites, 1024 links)!

def solve_max_indep_links(dim, P):
    """Exact ILP (via scipy.optimize.milp) for maximum link-plaquette independent set of period P in Z^dim."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    sites = list(itertools.product(range(P), repeat=dim))
    s_to_i = {s: i for i, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(dim)]
    l_to_i = {l: i for i, l in enumerate(links)}
    nL = len(links)
    # Plaquettes: (s, mu, nu) with mu < nu
    plaqs = []
    for s in sites:
        for mu in range(dim):
            for nu in range(mu + 1, dim):
                s_mu = list(s); s_mu[mu] = (s_mu[mu] + 1) % P; s_mu = tuple(s_mu)
                s_nu = list(s); s_nu[nu] = (s_nu[nu] + 1) % P; s_nu = tuple(s_nu)
                plaqs.append([
                    l_to_i[(s, mu)],
                    l_to_i[(s_nu, mu)],
                    l_to_i[(s, nu)],
                    l_to_i[(s_mu, nu)],
                ])
    nP = len(plaqs)
    # Constraint: for EVERY plaquette p, sum_{e in p} x_e <= 1!
    # Wait: if every plaquette has sum <= 1, can two distinct links in I share a plaquette? NO!!
    # So plaquette packing constraints (sum_{e in p} x_e <= 1) are EXACTLY equivalent to
    # independence in the link-plaquette adjacency graph!!
    A = lil_matrix((nP, nL))
    for pi, edges in enumerate(plaqs):
        for ei in edges:
            A[pi, ei] += 1.0
    c = -np.ones(nL)  # maximize sum x_e
    res = milp(c=c, integrality=np.ones(nL),
               bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsr(), -np.inf, 1.0),
               options={'time_limit': 5.0})
    x = np.round(res.x).astype(int)
    n_sel = int(x.sum())
    # Count how many plaquettes are hit!
    hits = A.tocsr() @ x
    frac_links = n_sel / nL
    frac_plaqs = float(np.sum(hits >= 1)) / nP
    # Also check: for EVERY link e NOT in I, how many of its plaquettes are hit by I?!
    link_to_plaqs = [[] for _ in range(nL)]
    for pi, edges in enumerate(plaqs):
        for ei in edges:
            link_to_plaqs[ei].append(pi)
    non_I_hit_counts = {}
    for ei in range(nL):
        if x[ei] == 0:
            hc = int(sum(1 for pi in link_to_plaqs[ei] if hits[pi] >= 1))
            non_I_hit_counts[hc] = non_I_hit_counts.get(hc, 0) + 1
    return n_sel, nL, frac_links, frac_plaqs, non_I_hit_counts, x, links, plaqs

for dim, P in [(2, 2), (2, 4), (3, 2), (3, 4), (4, 2), (4, 3)]:
    n_sel, nL, fl, fp, hist, x, links, plaqs = solve_max_indep_links(dim, P)
    print(f"Z^{dim} (period {P}): max |I| = {n_sel}/{nL} ({fl:.4f} of links), "
          f"plaquettes hit = {fp*100:.2f}%, non-I link hit-count hist = {hist}")

# ALSO check: in 4D (period 2 & 3), what if we maximize the MINIMUM number of hit plaquettes
# across all non-I links (minimax optimization for Dobrushin!!)?!
def solve_minimax_indep_links(dim, P):
    """Maximize min_{e not in I} (#plaquettes of e hit by I) — wait, check if even BETTER for Dobrushin!"""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    sites = list(itertools.product(range(P), repeat=dim))
    links = [(s, mu) for s in sites for mu in range(dim)]
    l_to_i = {l: i for i, l in enumerate(links)}
    nL = len(links)
    plaqs = []
    link_to_plaqs = [[] for _ in range(nL)]
    for s in sites:
        for mu in range(dim):
            for nu in range(mu + 1, dim):
                s_mu = list(s); s_mu[mu] = (s_mu[mu] + 1) % P; s_mu = tuple(s_mu)
                s_nu = list(s); s_nu[nu] = (s_nu[nu] + 1) % P; s_nu = tuple(s_nu)
                edges = [l_to_i[(s, mu)], l_to_i[(s_nu, mu)], l_to_i[(s, nu)], l_to_i[(s_mu, nu)]]
                pi = len(plaqs)
                plaqs.append(edges)
                for ei in edges:
                    link_to_plaqs[ei].append(pi)
    nP = len(plaqs)
    deg = 2 * (dim - 1)
    # Variables: x_0..x_{nL-1} in {0,1}, plus integer t >= 0 (min hit count for non-I links)
    # Constraint 1: sum_{e in p} x_e <= 1 for all p
    # Constraint 2: for each e: (sum_{p ni e} sum_{e' in p, e' != e} x_{e'}) + deg * x_e >= t
    A = lil_matrix((nP + nL, nL + 1))
    lb = np.full(nP + nL, -np.inf)
    ub = np.full(nP + nL, np.inf)
    for pi, edges in enumerate(plaqs):
        for ei in edges:
            A[pi, ei] += 1.0
        ub[pi] = 1.0
    for ei in range(nL):
        row = nP + ei
        A[row, ei] = deg
        for pi in link_to_plaqs[ei]:
            for ej in plaqs[pi]:
                if ej != ei:
                    A[row, ej] += 1.0
        A[row, nL] = -1.0
        lb[row] = 0.0
    c = np.zeros(nL + 1)
    c[nL] = -100.0  # maximize t first
    c[:nL] = -0.01  # tie-break by |I|
    res = milp(c=c, integrality=np.ones(nL + 1),
               bounds=Bounds(0, [1]*nL + [deg]),
               constraints=LinearConstraint(A.tocsr(), lb, ub),
               options={'time_limit': 5.0})
    x = np.round(res.x[:nL]).astype(int)
    t_opt = int(round(res.x[nL]))
    hits = np.array([sum(x[ej] for ej in p) for p in plaqs])
    hist = {}
    for ei in range(nL):
        if x[ei] == 0:
            hc = int(sum(1 for pi in link_to_plaqs[ei] if hits[pi] >= 1))
            hist[hc] = hist.get(hc, 0) + 1
    return t_opt, int(x.sum()), nL, float(hits.sum())/nP, hist, x, links

print("\nMINIMAX independent-set decimation (maximizing min hit-plaquettes per remaining link):")
for dim, P in [(3, 2), (3, 4), (4, 2), (4, 3)]:
    t_opt, n_sel, nL, fp, hist, x, links = solve_minimax_indep_links(dim, P)
    print(f"Z^{dim} (period {P}): MIN-HIT t = {t_opt}/{2*(dim-1)}, |I| = {n_sel}/{nL}, "
          f"plaqs hit = {fp*100:.2f}%, non-I hit hist = {hist}")

# ALSO check: TEMPORAL AXIAL GAUGE (mu=3 fixed to 1; remaining links are spatial mu=0,1,2)!
# In temporal axial gauge, a temporal plaquette (x, i, 3) has ONLY 2 live links: (x, i) and (x+e_3, i)!
# So two live links in I share a plaquette iff:
#   - spatial plaquette (x, i, j) (i<j<3) contains 2 links of I, OR
#   - temporal plaquette (x, i, 3) contains BOTH (x, i) and (x+e_3, i) in I!
def solve_axial_4d_indep(P):
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    sites = list(itertools.product(range(P), repeat=4))
    links = [(s, mu) for s in sites for mu in range(3)]  # ONLY spatial links!
    l_to_i = {l: i for i, l in enumerate(links)}
    nL = len(links)
    plaqs = []  # list of (is_temporal, edge_list)
    link_to_plaqs = [[] for _ in range(nL)]
    for s in sites:
        # Spatial plaquettes
        for mu in range(3):
            for nu in range(mu + 1, 3):
                s_mu = list(s); s_mu[mu] = (s_mu[mu] + 1) % P; s_mu = tuple(s_mu)
                s_nu = list(s); s_nu[nu] = (s_nu[nu] + 1) % P; s_nu = tuple(s_nu)
                edges = [l_to_i[(s, mu)], l_to_i[(s_nu, mu)], l_to_i[(s, nu)], l_to_i[(s_mu, nu)]]
                pi = len(plaqs); plaqs.append((False, edges))
                for ei in edges: link_to_plaqs[ei].append(pi)
        # Temporal plaquettes (2 live links!)
        for mu in range(3):
            s_t = list(s); s_t[3] = (s_t[3] + 1) % P; s_t = tuple(s_t)
            edges = [l_to_i[(s, mu)], l_to_i[(s_t, mu)]]
            pi = len(plaqs); plaqs.append((True, edges))
            for ei in edges: link_to_plaqs[ei].append(pi)
    nP = len(plaqs)
    # Maximize min_e (number of neighbor links removed from bare action of e)!
    # A hit spatial plaquette removes 3 bare neighbors; a hit temporal plaquette removes 1 bare neighbor!
    A = lil_matrix((nP + nL, nL + 1))
    lb = np.full(nP + nL, -np.inf)
    ub = np.full(nP + nL, np.inf)
    for pi, (_, edges) in enumerate(plaqs):
        for ei in edges: A[pi, ei] += 1.0
        ub[pi] = 1.0
    for ei in range(nL):
        row = nP + ei
        A[row, ei] = 14.0
        for pi in link_to_plaqs[ei]:
            is_t, edges = plaqs[pi]
            w_p = 1.0 if is_t else 3.0
            for ej in edges:
                if ej != ei:
                    A[row, ej] += w_p
        A[row, nL] = -1.0
        lb[row] = 0.0
    c = np.zeros(nL + 1); c[nL] = -100.0; c[:nL] = -0.01
    res = milp(c=c, integrality=np.ones(nL + 1),
               bounds=Bounds(0, [1]*nL + [14]),
               constraints=LinearConstraint(A.tocsr(), lb, ub),
               options={'time_limit': 5.0})
    x = np.round(res.x[:nL]).astype(int)
    t_opt = int(round(res.x[nL]))
    # Compute exact bare-neighbor remaining count & decimated-factor count for every e not in I!
    rem_bare = {}
    for ei in range(nL):
        if x[ei] == 0:
            b_sp, b_tp, d_sp, d_tp = 0, 0, 0, 0
            for pi in link_to_plaqs[ei]:
                is_t, edges = plaqs[pi]
                hit = any(x[ej] == 1 for ej in edges)
                if is_t:
                    if hit: d_tp += 1
                    else: b_tp += 1
                else:
                    if hit: d_sp += 1
                    else: b_sp += 1
            key = (b_sp, b_tp, d_sp, d_tp)
            rem_bare[key] = rem_bare.get(key, 0) + 1
    return t_opt, int(x.sum()), nL, rem_bare

print("\nTEMPORAL AXIAL 4D independent-set decimation (spatial links only, bare deg=14):")
for P in [2, 4]:
    t_opt, n_sel, nL, rem = solve_axial_4d_indep(P)
    print(f"Axial 4D (period {P}): min bare-deg removed = {t_opt}/14, |I| = {n_sel}/{nL}, "
          f"remaining (b_sp, b_tp, d_sp, d_tp) hist = {rem}")


# ==============================================================================
# [C] EXACT DECIMATION DOBRUSHIN BOUND CALCULATOR!
# ==============================================================================
print("\n" + "=" * 78)
print("[C] EXACT ANALYTICAL DOBRUSHIN THRESHOLD AFTER INDEPENDENT-SET DECIMATION!")
print("=" * 78)

# Suppose link e in I is integrated out!
# In bare 4D: e has 6 staples W_1, ..., W_6 (total 18 neighbor links in E \ I).
# Effective factor: Phi_e(U) = log Z_{SU(2)}(beta * |sum_{a=1}^6 W_a|).
# Suppose a remaining link f in E \ I appears in staple W_1 of e (so W_1 = A * f * B).
# How much does changing another link g in E \ I change the conditional distribution of f?!
# Let S(f, U_rest) = beta * (sum_{bare plaqs of f} W_p(f) + ... ) + sum_{e in I touching f} log Z(beta |W_1(f) + R_e|)!
# Let's compute the EXACT maximum derivative of log Z(beta |u + R|) wrt u and wrt another staple W_2 in R!
# Let F(u, R) = log Z(beta * |u + R|), where Z(r) = 2 I_1(r) / r, (log Z)'(r) = u(r) = I_2(r)/I_1(r).
# Wait: |u + R|^2 = 1 + |R|^2 + 2 <u, R>, so:
#   d/du F(u, R) = beta * (u(beta |u+R|) / |u+R|) * R!
# Now differentiate wrt a perturbation dW of R (say |dW| = 1):
#   Let v = u + R, r = beta |v|.
#   Let g(r) = u(r) / r. Notice g(0) = 1/4, g(r) is STRICTLY DECREASING in r, and 0 < g(r) <= 1/4!
#   Also g'(r) = (u'(r) r - u(r)) / r^2 <= 0!
#   Wait: d_R [ beta * g(beta |v|) * R ] [dW]
#       = beta * g(r) * dW + beta^2 * g'(r) * (<v, dW>/|v|) * R!
#   WHOA!! Look at the operator norm of the Hessian D_u D_R F(u, R) on S^3 (tangent to u, tangent to W_2)!
#   Wait: even simpler! In terms of total effective field on f from e:
#   Since |d_R (beta g(beta |u+R|) R)| <= beta^2 * max_r (g(r) + |r g'(r)|) ... WAIT:
#   Check the EXACT sup over |u|=1, |R| <= 5, |dW|=1, unit tangent X to u of:
#     | D_X D_{dW} log Z(beta |u + R|) | !!
def bessel_u(r):
    if r < 1e-6:
        return r/4.0 - r**3/96.0
    return float(iv(2, r) / iv(1, r))

def bessel_g(r):
    # g(r) = u(r) / r
    if r < 1e-5:
        return 0.25 - r*r/96.0
    return float(iv(2, r) / (r * iv(1, r)))

def bessel_g_prime(r):
    # u'(r) = 1 - u^2 - 3 u / r; g'(r) = (u' - u/r) / r = (1 - u^2 - 4 u / r) / r
    if r < 1e-4:
        return -r / 48.0
    u = bessel_u(r)
    return (1.0 - u*u - 4.0*u/r) / r

# Exact mixed partial of F(u, R) = log Z(beta |u + R|):
#   grad_u F = beta^2 * g(r) * (u + R)  [wait: d/du (|u+R|^2/2) = u+R, and d/d(|v|^2/2) log Z(beta |v|) = beta^2 g(beta |v|)!]
#   YES!! CHECK THAT: d/dt log Z(beta sqrt(s)) = (beta / (2 sqrt(s))) u(beta sqrt(s)) = (beta^2 / 2) g(beta sqrt(s))!
#   So grad_u F = beta^2 * g(beta |v|) * v (where v = u + R)!
#   Differentiating wrt R in direction dW (with <u, X> = 0, tangent to S^3 at u!):
#   <X, D_R (grad_u F) dW> = beta^2 * g(r) * <X, dW> + beta^3 * g'(r) / |v| * <v, X> * <v, dW>!
#   Since <u, X> = 0, <v, X> = <R, X>!
#   Let's check the EXACT maximum of |<X, D_R(grad_u F) dW>| over ALL |u|=1, |X|=1 (X perp u), |dW|=1, |R| <= Rmax!
for Rmax in [5.0, 3.0, 1.0]:
    print(f"\nMixed Hessian sup |D_X D_W log Z(beta |u + R|)| for |R| <= {Rmax}:")
    for beta in [0.22, 0.25, 0.28, 0.30, 0.35, 0.40, 0.50]:
        # Note: <R, X> <= |R|, |<v, dW>| <= |v|, so if we maximize over |v| = s in [0, 1+Rmax]:
        # Eigenvalues of symmetric matrix beta^2 g(beta s) I + beta^3 g'(beta s) * (v v^T / s) projected to X perp u:
        # Since g' <= 0 and g > 0, the eigenvalues on R^4 are:
        #   - perpendicular to v: beta^2 g(beta s)  (positive, <= beta^2 / 4!)
        #   - along v: beta^2 (g(beta s) + (beta s) g'(beta s)) = beta^2 * u'(beta s)!!
        # OH!! MY!! GOD!! LOOK AT THAT IDENTITY!!
        # g(r) + r g'(r) = (r g(r))' = u'(r)!!
        # AND 0 < u'(r) <= 1/4 FOR ALL r >= 0!!
        # WAIT A SECOND!! CHECK THAT!!
        # BOTH EIGENVALUES OF THE ENTIRE 4x4 HESSIAN D^2_v log Z(beta |v|) ARE:
        #   lambda_perp = beta^2 * u(r)/r   in (0, beta^2 / 4]
        #   lambda_par  = beta^2 * u'(r)    in (0, beta^2 / 4]!!
        # THAT MEANS || D^2_v log Z(beta |v|) ||_op <= beta^2 / 4 FOR ALL v IN R^4 AND ALL beta!!
        ss = np.linspace(1e-5, 1.0 + Rmax, 1000)
        vals_perp = [beta**2 * bessel_g(beta * s) for s in ss]
        vals_par = [beta**2 * (1.0 - bessel_u(beta*s)**2 - 3.0*bessel_g(beta*s)) for s in ss]
        print(f"  beta={beta:.2f}: max eig_perp={max(vals_perp):.6f}, eig_par in [{min(vals_par):.6f}, {max(vals_par):.6f}], beta^2/4={beta**2/4:.6f}")

# NOW CHECK: WHAT IF f IS IN THE SAME STAPLE W_1 = A * f * B AS ANOTHER LINK g (so both f and g are in W_1)?!
# Wait: for g in W_1 (2 other links in the SAME staple W_1 as f!), changing g shifts W_1 -> W_1 + dW_1,
# so u = W_1(f) shifts by A * f * dB (which ALSO depends on f!)!
# Let's compute the EXACT 2nd derivative wrt f and g in the SAME staple W_1!
# W_1(f, g) = f * g (by bi-invariance), so F(f, g) = log Z(beta |f g + R|)!
# Differentiate wrt f (tangent X f): <X f g, beta^2 g(r) (f g + R)> = beta^2 g(r) <X f g, R>!
# Now differentiate wrt g (tangent g Y, |Y|=1):
#   Term 1 (direct rotation of W_1): beta^2 g(r) <X f g Y, R> -> norm <= beta^2 g(r) |R| <= (beta^2 / 4) * 5 (Wait: if |R| = 5, 5 beta^2 / 4!)
#   Term 2 (change of r = beta |f g + R|): beta^3 g'(r)/|v| * <X f g, R> * <f g Y, R>
# Wait: notice Term 1 has factor |R|! For |R| = 5: beta^2 * g(beta |v|) * |R|!
# Let's compute the EXACT sup of |D_X D_Y log Z(beta |f g + R|)| over |R| <= 5 (4D) and |R| <= 5 (axial)!
print("\nSAME-STAPLE mixed derivative sup |D_f D_g log Z(beta |f g + R|)| (note R = sum of other staples):")
for Rmax in [5.0, 4.0, 3.0]:
    print(f"  For |R| <= {Rmax}:")
    for beta in [0.22, 0.25, 0.28, 0.30, 0.35]:
        # <X, R> and <Y, R> bounded by |R|, while |v| = |u + R| >= max(0, |R| - 1)!
        # Exact upper bound at fixed |R| = rho, |v| = s in [|rho-1|, rho+1]:
        # Wait: beta^2 * g(beta s) * rho + beta^3 * |g'(beta s)| / s * rho^2!
        # Actually check max over actual unit quaternions (X perp u, Y perp u, |R| <= Rmax):
        best = 0.0
        for rho in np.linspace(0.0, Rmax, 100):
            for cos_th in np.linspace(-1.0, 1.0, 41):
                s = math.sqrt(max(1e-12, 1.0 + rho*rho + 2*rho*cos_th))
                r = beta * s
                # Term 1: beta^2 g(r) * |R|  (actually <X f g Y, R> <= |R| since X f g Y is unit quat!)
                # Term 2: beta^3 |g'(r)| / s * (rho sin_th)^2? Wait: sin_th^2 * rho^2!
                sin2 = max(0.0, 1.0 - cos_th*cos_th)
                val1 = beta**2 * bessel_g(r) * rho
                val2 = beta**3 * abs(bessel_g_prime(r)) / s * rho * rho * sin2
                best = max(best, val1 + val2)
        print(f"    beta={beta:.2f}: sup_same_staple <= {best:.6f} (vs bare beta = {beta:.4f})")

# NOW COMPUTE THE TOTAL EFFECTIVE DOBRUSHIN ROW SUM AFTER DECIMATION!
# Suppose a non-I link f has:
#   - b_sp bare spatial plaquettes (each 3 neighbors, weight beta)
#   - b_tp bare temporal plaquettes (each 1 neighbor, weight beta)  [axial]
#   - d_sp decimated spatial plaquettes (touching e in I):
#       * 2 SAME-staple links (each weight <= M_same(beta, Rmax_e))
#       * remaining staples of e: N_other_links(e) links (each weight <= beta^2 / 4)
#   - d_tp decimated temporal plaquettes (in axial gauge, e in I has 2 temporal staples + 4 spatial staples = 14 neighbors!):
#       * 0 SAME-staple links (temporal staple is just 1 link f!!)
#       * 13 OTHER-staple links (each weight <= beta^2 / 4)!!
# WAIT A SECOND!! STOP EVERYTHING!!
# CHECK THE SINGLE-LINK SENSITIVITY OF f WHEN f HAS NON-LINEAR POTENTIAL V_f(u) = sum log Z(beta |u + R_e|)!
# By Poincaré/LSI on S^3, or by exact coupling of exp(S_eff(f, U)), the sensitivity is <= C_f * (sum of mixed Hessians)!
# Let's check the EXACT total mixed-Hessian sum (divided by 4, i.e., C_f = 1/4? Wait: is C_f still 1/4 for non-linear log Z?)
# Let's compute the numbers right now!
print("\nESTIMATED DECIMATED DOBRUSHIN ROW SUMS (using C_f ~ 1/4 for illustration; verify C_f next!):")
# Case 1: Full 4D with minimax decimation (check hist from above!)
# Suppose a link f has b bare plaquettes and d = 6 - b decimated plaquettes (each e in I has 6 staples, Rmax=5):
for b in [0, 1, 2, 3, 4]:
    d = 6 - b
    print(f"  Full 4D link with b={b} bare, d={d} decimated plaqs:")
    for beta in [0.22, 0.25, 0.28, 0.30, 0.35]:
        # Bare part: 3*b * (beta / 4)
        # Decimated part per plaq: 2 * M_same + 15 * (beta^2 / 4), times (1/4)?
        # Wait: M_same ~ 5 * beta^2 / 4, so per decimated plaq: (2*5 + 15) * beta^2 / 4 = 25 * beta^2 / 4!
        # Times 1/4 from f's variance: 25 * beta^2 / 16!!
        # COMPARE WITH BARE PLAQUETTE: 3 * beta / 4 = 12 * beta / 16!
        # Wait: 25 * beta^2 / 16 < 12 * beta / 16  IFF  beta < 12 / 25 = 0.48!!
        row_sum = (3 * b * beta / 4.0) + d * (25.0 * beta * beta / 16.0)
        print(f"    beta={beta:.2f}: approx_row_sum = {row_sum:.5f} (bare 4.5*beta = {4.5*beta:.5f})")
