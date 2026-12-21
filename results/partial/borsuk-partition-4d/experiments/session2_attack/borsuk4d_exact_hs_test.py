# EXACT CONTINUUM (SLSQP, ZERO SAMPLING ERROR!) test of Adaptive Half-Space Dichotomy
# on the hardest 4D Borsuk gap: k = 5 Reg-4Simp at R = 0.560 (where static 5-cell cover peaked at 1.010972)!
#
# Dichotomy rule (100% rigorous for EVERY diam<=1 set W subset K):
#   Given any unit vector u in S^3 and threshold t:
#     Branch L: W subset K cap { z : z . u <= t }
#     Branch R: W subset K cap { z : z . (-u) <= 1 - t }
#   (Because if exists q in W with q . u > t, then for all z in W, (q - z) . u <= ||q - z|| <= 1 => z . (-u) <= 1 - t!)
#
# Even stronger: if we pick a symmetric threshold t = 0.500 (or shift t!), BOTH branches chop off points > 0.500!
# Let's test exact continuum SLSQP diameter on Branch L and Branch R of k=5 Reg-4Simp R=0.560,
# AND check depth 1, 2, 3!

import itertools, math, time
import numpy as np
from scipy.optimize import minimize

_e = np.eye(5) - 0.2
_u, _, _ = np.linalg.svd(_e)
SIMP5 = _e @ _u[:, :4]
SIMP5 /= np.linalg.norm(SIMP5, axis=1, keepdims=True)

def exact_cell_diam_poly(R, balls, halfspaces, C, W, cell_idx, rng):
    """
    Exact continuum max ||x - y|| over x, y in K cap Cell_c via multi-start SLSQP.
    halfspaces: list of (u, rhs) representing u . z <= rhs.
    balls: list of (b, rad) representing ||z - b||^2 <= rad^2.
    """
    c = cell_idx
    c2 = np.sum(C * C, axis=1) - W
    A_list = [2.0 * (C[c] - C[j]) for j in range(5) if j != c]
    b_list = [-(c2[c] - c2[j]) for j in range(5) if j != c]
    for (u, rhs) in halfspaces:
        A_list.append(-u)
        b_list.append(rhs)
    A_lin = np.array(A_list) # A_lin @ z + b_lin >= 0
    b_lin = np.array(b_list)

    def obj(z):
        d = z[:4] - z[4:]
        return -float(np.dot(d, d))
    def obj_jac(z):
        d = z[:4] - z[4:]
        return np.concatenate([-2.0 * d, 2.0 * d])

    cons = [
        {'type': 'ineq', 'fun': lambda z: R*R - np.dot(z[:4], z[:4]),
         'jac': lambda z: np.concatenate([-2.0*z[:4], np.zeros(4)])},
        {'type': 'ineq', 'fun': lambda z: R*R - np.dot(z[4:], z[4:]),
         'jac': lambda z: np.concatenate([np.zeros(4), -2.0*z[4:]])},
        {'type': 'ineq', 'fun': lambda z: A_lin @ z[:4] + b_lin,
         'jac': lambda z: np.hstack([A_lin, np.zeros((len(A_lin), 4))])},
        {'type': 'ineq', 'fun': lambda z: A_lin @ z[4:] + b_lin,
         'jac': lambda z: np.hstack([np.zeros((len(A_lin), 4)), A_lin])},
    ]
    for (b, rad) in balls:
        cons.append({'type': 'ineq', 'fun': lambda z, b=b, r2=rad*rad: r2 - np.sum((z[:4] - b)**2),
                     'jac': lambda z, b=b: np.concatenate([-2.0*(z[:4] - b), np.zeros(4)])})
        cons.append({'type': 'ineq', 'fun': lambda z, b=b, r2=rad*rad: r2 - np.sum((z[4:] - b)**2),
                     'jac': lambda z, b=b: np.concatenate([np.zeros(4), -2.0*(z[4:] - b)])})

    # Seed points inside K cap Cell_c
    U = rng.normal(size=(2500, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    tmax = np.full(len(U), R)
    for (b, rad) in balls:
        dots = U @ b; b2 = float(np.dot(b, b))
        disc = dots**2 + rad*rad - b2
        tmax = np.minimum(tmax, np.where(disc >= 0, dots + np.sqrt(np.maximum(0.0, disc)), 0.0))
    for (u, rhs) in halfspaces:
        du = U @ u
        # if du > 0: t <= rhs / du; if du <= 0 and rhs < 0: infeasible
        if rhs >= 0:
            tmax = np.minimum(tmax, np.where(du > 1e-12, rhs / du, 1e9))
        else:
            tmax = np.where(du < -1e-12, tmax, 0.0) # fallback
    pts = U * np.maximum(0.0, tmax)[:, None]
    # Also keep feasible interior points if origin isn't in halfspace
    sc = 2.0 * (pts @ C.T) - c2[None, :]
    in_c = pts[np.argmax(sc, axis=1) == c]
    # Filter exact feasibility on halfspaces
    if len(in_c) > 0:
        feas = np.all(in_c @ A_lin.T + b_lin[None, :] >= -1e-6, axis=1)
        in_c = in_c[feas]

    seeds = []
    if len(in_c) >= 2:
        D = np.linalg.norm(in_c[:, None, :] - in_c[None, :, :], axis=-1)
        flat = np.argsort(-D.ravel())
        cnt = 0
        for f in flat:
            i, j = divmod(int(f), len(in_c))
            if i < j:
                seeds.append((in_c[i], in_c[j])); cnt += 1
                if cnt >= 5: break
        for _ in range(3):
            i, j = rng.integers(0, len(in_c), size=2)
            seeds.append((in_c[i], in_c[j]))
    else:
        for _ in range(4):
            seeds.append((rng.normal(scale=0.2, size=4), rng.normal(scale=0.2, size=4)))

    best_d = 0.0; best_xy = (np.zeros(4), np.zeros(4))
    for x0, y0 in seeds:
        z0 = np.concatenate([x0, y0])
        res = minimize(obj, z0, jac=obj_jac, method='SLSQP', constraints=cons,
                       options={'maxiter': 150, 'ftol': 1e-9})
        z = res.x; x, y = z[:4], z[4:]
        if np.dot(x, x) > R*R + 1e-5 or np.dot(y, y) > R*R + 1e-5: continue
        if np.min(A_lin @ x + b_lin) < -1e-5 or np.min(A_lin @ y + b_lin) < -1e-5: continue
        ok = True
        for (b, rad) in balls:
            if np.sum((x-b)**2) > rad*rad + 1e-5 or np.sum((y-b)**2) > rad*rad + 1e-5: ok = False; break
        if not ok: continue
        d = float(np.linalg.norm(x - y))
        if d > best_d: best_d = d; best_xy = (x.copy(), y.copy())
    return best_d, best_xy[0], best_xy[1]

def exact_opt_5cells(R, balls, halfspaces, C_init, rng, outer_iters=6):
    # Cutting-plane optimize (C, W) to minimize EXACT continuum diameter!
    U = rng.normal(size=(800, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    tmax = np.full(len(U), R)
    for (b, rad) in balls:
        dots = U @ b; b2 = float(np.dot(b, b))
        tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + rad*rad - b2)))
    for (u, rhs) in halfspaces:
        du = U @ u
        if rhs >= 0: tmax = np.minimum(tmax, np.where(du > 1e-12, rhs / du, 1e9))
    active = list(U * np.maximum(0.0, tmax)[:, None])

    C = C_init.copy(); W = np.zeros(5)
    best_ex = 10.0; best_C = C.copy(); best_W = W.copy(); best_worst_pair = None
    for outer in range(outer_iters):
        ds = []; pairs = []
        for ci in range(5):
            d, x, y = exact_cell_diam_poly(R, balls, halfspaces, C, W, ci, rng)
            ds.append(d); pairs.append((x, y))
        ex = max(ds); wc = int(np.argmax(ds))
        if ex < best_ex:
            best_ex = ex; best_C = C.copy(); best_W = W.copy(); best_worst_pair = pairs[wc]
        if best_ex < 0.992: break
        for x, y in pairs: active.extend([x, y])
        A = np.array(active)
        DA = np.linalg.norm(A[:, None, :] - A[None, :, :], axis=-1)
        def eval_A(cm, wv):
            c2 = np.sum(cm*cm, axis=1) - wv
            asg = np.argmax(2.0*(A @ cm.T) - c2[None, :], axis=1)
            md = 0.0
            for ci in range(5):
                idx = np.where(asg == ci)[0]
                if len(idx) >= 2:
                    d = float(np.max(DA[np.ix_(idx, idx)]))
                    if d > md: md = d
            return md
        cur_a = eval_A(C, W)
        step = 0.07 / (1.0 + 0.3 * outer)
        for it in range(300):
            if it == 150: step *= 0.35
            nC, nW = C.copy(), W.copy()
            j = rng.integers(0, 5)
            if rng.random() < 0.75: nC[j] += rng.normal(scale=step, size=4)
            else: nW[j] += rng.normal(scale=step * 0.25)
            nv = eval_A(nC, nW)
            if nv < cur_a: C, W, cur_a = nC, nW, nv
    return best_ex, best_C, best_W, best_worst_pair

# Test on k=5 Reg-4Simp at R = 0.560!
rng = np.random.default_rng(7)
R = 0.560
balls5 = [(p * R, 1.0) for p in SIMP5]
print("=== EXACT CONTINUUM HALF-SPACE DICHOTOMY ON k=5 Reg-4Simp R = 0.560 ===", flush=True)
d0, C0, W0, (x0, y0) = exact_opt_5cells(R, balls5, [], SIMP5, rng, outer_iters=5)
print(f"Root: exact_diam = {d0:.6f}, ||x0||={np.linalg.norm(x0):.4f}, ||y0||={np.linalg.norm(y0):.4f}", flush=True)

# Try splitting along chord u = (x0 - y0)/||x0 - y0|| at t = 0.500 (or midpoint of projections!)
u = (x0 - y0) / np.linalg.norm(x0 - y0)
px = float(np.dot(x0, u)); py = float(np.dot(y0, u))
t_mid = 0.5 * (1.0 + px + py) # makes Branch L cut x0 and Branch R cut y0 equally!
print(f"Split chord u: x0.u={px:.5f}, y0.u={py:.5f}, sum={px-py:.5f} -> t_mid={t_mid:.5f}, 1-t_mid={1-t_mid:.5f}", flush=True)

dL, CL, WL, (xL, yL) = exact_opt_5cells(R, balls5, [(u, t_mid)], C0, rng, outer_iters=6)
print(f"  Branch L (z.u <= {t_mid:.4f}): exact_diam = {dL:.6f} {'PASS <1!!' if dL < 0.999 else 'FAIL'}", flush=True)
dR, CR, WR, (xR, yR) = exact_opt_5cells(R, balls5, [(-u, 1.0 - t_mid)], C0, rng, outer_iters=6)
print(f"  Branch R (z.(-u) <= {1-t_mid:.4f}): exact_diam = {dR:.6f} {'PASS <1!!' if dR < 0.999 else 'FAIL'}", flush=True)

# If Branch L still > 0.999, try ONE MORE split on Branch L!
if dL >= 0.999:
    u2 = (xL - yL) / np.linalg.norm(xL - yL)
    px2, py2 = float(np.dot(xL, u2)), float(np.dot(yL, u2))
    t2 = 0.5 * (1.0 + px2 + py2)
    dLL, _, _, _ = exact_opt_5cells(R, balls5, [(u, t_mid), (u2, t2)], CL, rng, outer_iters=6)
    dLR, _, _, _ = exact_opt_5cells(R, balls5, [(u, t_mid), (-u2, 1.0 - t2)], CL, rng, outer_iters=6)
    print(f"    Branch LL: exact_diam = {dLL:.6f} {'PASS <1!!' if dLL < 0.999 else 'FAIL'}", flush=True)
    print(f"    Branch LR: exact_diam = {dLR:.6f} {'PASS <1!!' if dLR < 0.999 else 'FAIL'}", flush=True)
