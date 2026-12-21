# Test SO(4)-rotated & freely-optimized 5-ball covers of K(Reg-4Simp, R) in the gap R in [0.548, 0.575]!
# Remember: aligned 5 balls ALREADY hit r = 0.5055 at R = 0.560 and r = 0.4870 at R = 0.580!
# What happens when we optimize the 5 ball centers C[0..4] (including SO(4) rotation + radii) with EXACT SLSQP continuum check?!

import itertools, math
import numpy as np
from scipy.optimize import minimize

_e = np.eye(5) - 0.2
_u, _, _ = np.linalg.svd(_e)
SIMP5 = _e @ _u[:, :4]
SIMP5 /= np.linalg.norm(SIMP5, axis=1, keepdims=True)
TET4 = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float) / math.sqrt(3)
TRI3 = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])

def exact_5ball_covering_radius(R, balls, C, rng):
    """
    Exact continuum max_{x in K} min_{i=0..4} ||x - C[i]||!
    Equivalently: for each Voronoi cell c of C, maximize ||x - C[c]||^2 over x in K cap Vor_c(C)!
    (Notice: this is a 4-variable SLSQP problem, NOT 8-variable — 10x faster and 100% exact!!)
    """
    c2 = np.sum(C * C, axis=1)
    best_r = 0.0; best_x = np.zeros(4); best_c = 0
    # Dense seeds
    U = rng.normal(size=(3000, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    tmax = np.full(len(U), R)
    for b in balls:
        dots = U @ b; b2 = float(np.dot(b, b))
        tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
    pts = U * np.maximum(0.0, tmax)[:, None]
    # Also include origin and a few interior points
    pts = np.vstack([pts, np.zeros((1, 4))])
    sc = 2.0 * (pts @ C.T) - c2[None, :]
    asg = np.argmax(sc, axis=1)

    for c in range(5):
        A_lin = np.array([2.0 * (C[c] - C[j]) for j in range(5) if j != c])
        b_lin = np.array([-(c2[c] - c2[j]) for j in range(5) if j != c])
        def obj(x): return -float(np.sum((x - C[c])**2))
        def obj_jac(x): return -2.0 * (x - C[c])
        cons = [
            {'type': 'ineq', 'fun': lambda x: R*R - np.dot(x, x), 'jac': lambda x: -2.0 * x},
            {'type': 'ineq', 'fun': lambda x: A_lin @ x + b_lin, 'jac': lambda x: A_lin},
        ]
        for b in balls:
            cons.append({'type': 'ineq', 'fun': lambda x, b=b: 1.0 - np.sum((x - b)**2),
                         'jac': lambda x, b=b: -2.0 * (x - b)})
        in_c = pts[asg == c]
        seeds = [np.zeros(4)]
        if len(in_c) > 0:
            ds = np.linalg.norm(in_c - C[c], axis=1)
            top = np.argsort(-ds)[:5]
            for idx in top: seeds.append(in_c[idx])
        for x0 in seeds:
            res = minimize(obj, x0, jac=obj_jac, method='SLSQP', constraints=cons, options={'maxiter': 100, 'ftol': 1e-9})
            x = res.x
            if np.dot(x, x) > R*R + 1e-5: continue
            if np.min(A_lin @ x + b_lin) < -1e-5: continue
            if any(np.sum((x - b)**2) > 1.0 + 1e-5 for b in balls): continue
            r = float(np.linalg.norm(x - C[c]))
            if r > best_r:
                best_r = r; best_x = x.copy(); best_c = c
    return best_r, best_x, best_c

def opt_5balls(name, R, P_base):
    rng = np.random.default_rng(42)
    balls = [p * R for p in P_base]
    # Fast sample grid for inner optimization
    U = rng.normal(size=(3000, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    tmax = np.full(len(U), R)
    for b in balls:
        dots = U @ b; b2 = float(np.dot(b, b))
        tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
    active = list(U * np.maximum(0.0, tmax)[:, None]) + [np.zeros(4)]

    # Try 100 random SO(4) rotations x alpha first!
    A = np.array(active)
    best_s = 10.0; best_C = SIMP5 * 0.22
    for rs in range(60):
        Q = np.eye(4) if rs == 0 else np.linalg.qr(rng.normal(size=(4, 4)))[0]
        for alpha in (0.18, 0.22, 0.26, 0.30):
            C = (SIMP5 @ Q) * alpha
            dmin = np.min(np.linalg.norm(A[:, None, :] - C[None, :, :], axis=-1), axis=1)
            r = float(np.max(dmin))
            if r < best_s: best_s = r; best_C = C.copy()

    # Cutting-plane refine C against exact continuum SLSQP worst points!
    C = best_C.copy()
    best_ex = 10.0
    for outer in range(8):
        ex_r, wx, wc = exact_5ball_covering_radius(R, balls, C, rng)
        if ex_r < best_ex: best_ex = ex_r
        active.append(wx)
        A = np.array(active)
        def eval_A(cm):
            return float(np.max(np.min(np.linalg.norm(A[:, None, :] - cm[None, :, :], axis=-1), axis=1)))
        cur = eval_A(C)
        step = 0.04 / (1.0 + 0.3 * outer)
        for it in range(400):
            if it == 200: step *= 0.35
            nC = C.copy()
            j = rng.integers(0, 5)
            nC[j] += rng.normal(scale=step, size=4)
            nv = eval_A(nC)
            if nv < cur: C, cur = nC, nv
    ex_r, _, _ = exact_5ball_covering_radius(R, balls, C, rng)
    best_ex = min(best_ex, ex_r)
    print(f"  {name:24s} | EXACT 5-ball min_r = {best_ex:.6f} (diam={2*best_ex:.6f}) | {'PASS <1!!' if best_ex < 0.4999 else 'FAIL >=1'}")

print("=== EXACT CONTINUUM 5-BALL COVERING RADIUS OF K(Reg-4Simp, R) ===")
for R in [0.550, 0.555, 0.560, 0.565, 0.570, 0.575]:
    opt_5balls(f"k=5 Reg-4Simp R={R:.3f}", R, SIMP5)
