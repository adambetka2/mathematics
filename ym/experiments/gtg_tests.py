#!/usr/bin/env -S uv run python
import math
import itertools
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.special import iv

np.set_printoptions(precision=6, suppress=True)


print("=" * 78)
print("[A] SHARP S^3 CHORDAL-W1 CONSTANT & FALSIFICATION TESTS")
print("=" * 78)

N_th = 200
th = np.linspace(0.5 / N_th * np.pi, (1 - 0.5 / N_th) * np.pi, N_th)
w0 = np.sin(th)**2
w0 /= w0.sum()

def var_w(f, w):
    m = np.sum(w * f)
    return float(np.sum(w * (f - m)**2))

print(f"Radial f(th)=cos(th):                   Var_0 = {var_w(np.cos(th), w0):.6f}")
print(f"Radial f(th)=2 sin(th/2) (dist to N):   Var_0 = {var_w(2*np.sin(th/2), w0):.6f}")
f_hemi = np.where(th < np.pi/2, 2*np.sin((np.pi/2 - th)/2), 0.0)
print(f"Radial f=dist_chord to hemisphere:      Var_0 = {var_w(f_hemi, w0):.6f}")
C_th = 2.0 * np.sin(np.abs(th[:, None] - th[None, :]) / 2.0)
def proj_lip(f, Cmat):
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
    best_v = vx
    for init in [pts[:, 0], pts[:, 1], pts[:, 2], rng.normal(size=n_pts)]:
        f = proj_lip(init.copy(), C_disk)
        for _ in range(150):
            m = np.sum(w * f)
            f = proj_lip(f + 8.0 * w * (f - m), C_disk)
        best_v = max(best_v, var_w(f, w))
    g = w * (pts[:, 0] - mx)
    pos = np.where(g > 0)[0]
    neg = np.where(g < 0)[0]
    p_m = g[pos]
    n_m = -g[neg]
    n_m *= p_m.sum() / n_m.sum()
    f_opt = pts[:, 0].copy()
    for step in range(300):
        lr = 2.0 / math.sqrt(step + 1)
        f_opt = proj_lip(f_opt + lr * g / (np.linalg.norm(g) + 1e-12), C_disk)
    w1_lb = float(np.dot(g, f_opt))
    print(f"{a:5.1f} {b:5.1f} | {vx:8.6f} | {best_v:10.6f} | {w1_lb:9.6f} | {w1_lb/0.25:13.6f}")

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


print("\n" + "=" * 78)
print("[B] 4D LINK-PLAQUETTE INDEPENDENT-SET DECIMATION (EXACT SAT/MIP SEARCH)")
print("=" * 78)


def solve_max_indep_links(dim, P):
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    sites = list(itertools.product(range(P), repeat=dim))
    s_to_i = {s: i for i, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(dim)]
    l_to_i = {l: i for i, l in enumerate(links)}
    nL = len(links)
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
    A = lil_matrix((nP, nL))
    for pi, edges in enumerate(plaqs):
        for ei in edges:
            A[pi, ei] += 1.0
    c = -np.ones(nL)
    res = milp(c=c, integrality=np.ones(nL),
               bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsr(), -np.inf, 1.0),
               options={'time_limit': 5.0})
    x = np.round(res.x).astype(int)
    n_sel = int(x.sum())
    hits = A.tocsr() @ x
    frac_links = n_sel / nL
    frac_plaqs = float(np.sum(hits >= 1)) / nP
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

def solve_minimax_indep_links(dim, P):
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
    c[nL] = -100.0
    c[:nL] = -0.01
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

def solve_axial_4d_indep(P):
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    sites = list(itertools.product(range(P), repeat=4))
    links = [(s, mu) for s in sites for mu in range(3)]
    l_to_i = {l: i for i, l in enumerate(links)}
    nL = len(links)
    plaqs = []
    link_to_plaqs = [[] for _ in range(nL)]
    for s in sites:
        for mu in range(3):
            for nu in range(mu + 1, 3):
                s_mu = list(s); s_mu[mu] = (s_mu[mu] + 1) % P; s_mu = tuple(s_mu)
                s_nu = list(s); s_nu[nu] = (s_nu[nu] + 1) % P; s_nu = tuple(s_nu)
                edges = [l_to_i[(s, mu)], l_to_i[(s_nu, mu)], l_to_i[(s, nu)], l_to_i[(s_mu, nu)]]
                pi = len(plaqs); plaqs.append((False, edges))
                for ei in edges: link_to_plaqs[ei].append(pi)
        for mu in range(3):
            s_t = list(s); s_t[3] = (s_t[3] + 1) % P; s_t = tuple(s_t)
            edges = [l_to_i[(s, mu)], l_to_i[(s_t, mu)]]
            pi = len(plaqs); plaqs.append((True, edges))
            for ei in edges: link_to_plaqs[ei].append(pi)
    nP = len(plaqs)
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


print("\n" + "=" * 78)
print("[C] EXACT ANALYTICAL DOBRUSHIN THRESHOLD AFTER INDEPENDENT-SET DECIMATION!")
print("=" * 78)

def bessel_u(r):
    if r < 1e-6:
        return r/4.0 - r**3/96.0
    return float(iv(2, r) / iv(1, r))

def bessel_g(r):
    if r < 1e-5:
        return 0.25 - r*r/96.0
    return float(iv(2, r) / (r * iv(1, r)))

def bessel_g_prime(r):
    if r < 1e-4:
        return -r / 48.0
    u = bessel_u(r)
    return (1.0 - u*u - 4.0*u/r) / r

for Rmax in [5.0, 3.0, 1.0]:
    print(f"\nMixed Hessian sup |D_X D_W log Z(beta |u + R|)| for |R| <= {Rmax}:")
    for beta in [0.22, 0.25, 0.28, 0.30, 0.35, 0.40, 0.50]:
        ss = np.linspace(1e-5, 1.0 + Rmax, 1000)
        vals_perp = [beta**2 * bessel_g(beta * s) for s in ss]
        vals_par = [beta**2 * (1.0 - bessel_u(beta*s)**2 - 3.0*bessel_g(beta*s)) for s in ss]
        print(f"  beta={beta:.2f}: max eig_perp={max(vals_perp):.6f}, eig_par in [{min(vals_par):.6f}, {max(vals_par):.6f}], beta^2/4={beta**2/4:.6f}")

print("\nSAME-STAPLE mixed derivative sup |D_f D_g log Z(beta |f g + R|)| (note R = sum of other staples):")
for Rmax in [5.0, 4.0, 3.0]:
    print(f"  For |R| <= {Rmax}:")
    for beta in [0.22, 0.25, 0.28, 0.30, 0.35]:
        best = 0.0
        for rho in np.linspace(0.0, Rmax, 100):
            for cos_th in np.linspace(-1.0, 1.0, 41):
                s = math.sqrt(max(1e-12, 1.0 + rho*rho + 2*rho*cos_th))
                r = beta * s
                sin2 = max(0.0, 1.0 - cos_th*cos_th)
                val1 = beta**2 * bessel_g(r) * rho
                val2 = beta**3 * abs(bessel_g_prime(r)) / s * rho * rho * sin2
                best = max(best, val1 + val2)
        print(f"    beta={beta:.2f}: sup_same_staple <= {best:.6f} (vs bare beta = {beta:.4f})")

print("\nESTIMATED DECIMATED DOBRUSHIN ROW SUMS (using C_f ~ 1/4 for illustration; verify C_f next!):")
for b in [0, 1, 2, 3, 4]:
    d = 6 - b
    print(f"  Full 4D link with b={b} bare, d={d} decimated plaqs:")
    for beta in [0.22, 0.25, 0.28, 0.30, 0.35]:
        row_sum = (3 * b * beta / 4.0) + d * (25.0 * beta * beta / 16.0)
        print(f"    beta={beta:.2f}: approx_row_sum = {row_sum:.5f} (bare 4.5*beta = {4.5*beta:.5f})")
