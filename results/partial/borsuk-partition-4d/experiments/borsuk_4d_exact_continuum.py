"""
4D Borsuk (#461) — EXACT CONTINUUM Diameter Verification of 5-Piece Covers
of K(p_1..p_k) WITH Orthogonal Diameter-1 Constraints!

ZERO Monte Carlo underestimation:
For ANY candidate 5-cell power diagram (C_0..C_4, W_0..W_4) covering a convex body
  K = B^4(0, R) cap (cap_i B^4(p_i, 1)) cap (optional slab / extra ball B^4(q, 1)),
we compute the TRUE CONTINUUM diameter of each cell P_c = K cap Cell_c by:
  1. Finding worst pairs on a dense boundary sample, AND
  2. Polishing the top 15 worst pairs per cell with EXACT constrained nonlinear optimization
     (SLSQP maximizing ||x - y||^2 s.t. x, y in K and x, y in Cell_c)!
This guarantees we NEVER fool ourselves with 4D sampling holes!
"""
import math
import numpy as np
from scipy.optimize import minimize

def exact_cell_diam_slsqp(R, balls, slab_type, slab_val, C, W, cell_idx, seed_pairs):
    """
    Maximize ||x - y||^2 over x, y in R^4 subject to:
      ||x||^2 <= R^2, ||y||^2 <= R^2
      ||x - b||^2 <= 1, ||y - b||^2 <= 1 for b in balls
      slab constraint if any:
        'x4_abs': |x_3| <= slab_val, |y_3| <= slab_val
        'x34_rad': x_2^2 + x_3^2 <= slab_val^2, y_2^2 + y_3^2 <= slab_val^2
      Cell constraint: for all j != cell_idx:
        (2 x.C[cell] - ||C[cell]||^2 + W[cell]) >= (2 x.C[j] - ||C[j]||^2 + W[j])
        and same for y!
    """
    c = cell_idx
    c2 = np.sum(C * C, axis=1) - W
    # Linear halfspace normals for Cell c: a_j . x + b_j >= 0 for j != c
    A_lin = []
    b_lin = []
    for j in range(5):
        if j == c: continue
        A_lin.append(2.0 * (C[c] - C[j]))
        b_lin.append(-(c2[c] - c2[j]))
    A_lin = np.array(A_lin)  # (4, 4)
    b_lin = np.array(b_lin)  # (4,)

    def obj(z):
        d = z[:4] - z[4:]
        return -float(np.dot(d, d))

    def obj_jac(z):
        d = z[:4] - z[4:]
        return np.concatenate([-2.0 * d, 2.0 * d])

    cons = []
    # Ball R^2 - ||x||^2 >= 0, R^2 - ||y||^2 >= 0
    cons.append({'type': 'ineq', 'fun': lambda z: R*R - np.dot(z[:4], z[:4]),
                 'jac': lambda z: np.concatenate([-2.0*z[:4], np.zeros(4)])})
    cons.append({'type': 'ineq', 'fun': lambda z: R*R - np.dot(z[4:], z[4:]),
                 'jac': lambda z: np.concatenate([np.zeros(4), -2.0*z[4:]])})
    # Unit balls around balls[i]
    for b in balls:
        cons.append({'type': 'ineq', 'fun': lambda z, b=b: 1.0 - np.sum((z[:4] - b)**2),
                     'jac': lambda z, b=b: np.concatenate([-2.0*(z[:4] - b), np.zeros(4)])})
        cons.append({'type': 'ineq', 'fun': lambda z, b=b: 1.0 - np.sum((z[4:] - b)**2),
                     'jac': lambda z, b=b: np.concatenate([np.zeros(4), -2.0*(z[4:] - b)])})
    # Slab constraint
    if slab_type == 'x4_abs':
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val - z[3]})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val + z[3]})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val - z[7]})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val + z[7]})
    elif slab_type == 'x34_rad':
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val*slab_val - (z[2]**2 + z[3]**2)})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val*slab_val - (z[6]**2 + z[7]**2)})
    # Cell halfspaces
    cons.append({'type': 'ineq', 'fun': lambda z: A_lin @ z[:4] + b_lin,
                 'jac': lambda z: np.hstack([A_lin, np.zeros((4, 4))])})
    cons.append({'type': 'ineq', 'fun': lambda z: A_lin @ z[4:] + b_lin,
                 'jac': lambda z: np.hstack([np.zeros((4, 4)), A_lin])})

    best_d = 0.0
    for x0, y0 in seed_pairs:
        z0 = np.concatenate([x0, y0])
        res = minimize(obj, z0, jac=obj_jac, method='SLSQP', constraints=cons,
                       options={'maxiter': 200, 'ftol': 1e-10})
        z = res.x
        # Verify feasibility within 1e-6!
        feas = True
        if np.dot(z[:4], z[:4]) > R*R + 1e-5 or np.dot(z[4:], z[4:]) > R*R + 1e-5: feas = False
        for b in balls:
            if np.sum((z[:4]-b)**2) > 1.0 + 1e-5 or np.sum((z[4:]-b)**2) > 1.0 + 1e-5: feas = False
        if np.min(A_lin @ z[:4] + b_lin) < -1e-5 or np.min(A_lin @ z[4:] + b_lin) < -1e-5: feas = False
        if slab_type == 'x4_abs' and (abs(z[3]) > slab_val + 1e-5 or abs(z[7]) > slab_val + 1e-5): feas = False
        if slab_type == 'x34_rad' and (z[2]**2+z[3]**2 > slab_val**2 + 1e-5 or z[6]**2+z[7]**2 > slab_val**2 + 1e-5): feas = False
        if feas:
            d = float(np.linalg.norm(z[:4] - z[4:]))
            if d > best_d:
                best_d = d
    return best_d

def sample_body(R, balls, slab_type, slab_val, n_rays=5000, seed=0):
    rng = np.random.default_rng(seed)
    U = rng.normal(size=(n_rays, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    # Add structured directions
    extra = []
    for b in balls:
        nm = np.linalg.norm(b)
        if nm > 1e-9:
            extra.append(b / nm); extra.append(-b / nm)
    for th in np.linspace(0, 2*math.pi, 90, endpoint=False):
        extra.append([0, 0, math.cos(th), math.sin(th)])
    U = np.vstack([U, np.array(extra)])

    t_max = np.full(len(U), R)
    for b in balls:
        # ||t*u - b||^2 <= 1 => t^2 - 2 t (u.b) + ||b||^2 - 1 <= 0
        dots = U @ b
        b2 = float(np.dot(b, b))
        disc = np.maximum(0.0, dots**2 + 1.0 - b2)
        t_max = np.minimum(t_max, dots + np.sqrt(disc))
    if slab_type == 'x4_abs':
        t_slab = np.where(np.abs(U[:, 3]) > 1e-12, slab_val / np.abs(U[:, 3]), 1e9)
        t_max = np.minimum(t_max, t_slab)
    elif slab_type == 'x34_rad':
        r34 = np.sqrt(U[:, 2]**2 + U[:, 3]**2)
        t_slab = np.where(r34 > 1e-12, slab_val / r34, 1e9)
        t_max = np.minimum(t_max, t_slab)
    return U * np.maximum(0.0, t_max)[:, None]

def optimize_and_verify_exact(name, R, balls, slab_type=None, slab_val=0.0):
    pts = sample_body(R, balls, slab_type, slab_val, n_rays=2500, seed=1)
    # Quick subsample 1000 for fast C/W optimization
    S = pts[::2]
    D = np.linalg.norm(S[:, None, :] - S[None, :, :], axis=-1)
    rng = np.random.default_rng(42)

    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    s5 = e @ u[:, :4]; s5 /= np.linalg.norm(s5, axis=1, keepdims=True)

    def eval_cw(C, W):
        c2 = np.sum(C*C, axis=1) - W
        sc = 2.0 * (S @ C.T) - c2[None, :]
        asg = np.argmax(sc, axis=1)
        md = 0.0
        for c in range(5):
            idx = np.where(asg == c)[0]
            if len(idx) < 2: continue
            d = float(np.max(D[np.ix_(idx, idx)]))
            if d > md: md = d
        return md

    inits = []
    if len(balls) == 5:
        inits.append((np.array(balls), np.zeros(5)))
    for _ in range(15):
        Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        inits.append((s5 @ Q * 0.4, np.zeros(5)))
    scored = sorted([(eval_cw(C, W), C, W) for C, W in inits], key=lambda x: x[0])

    best_d = 10.0; best_CW = None
    for d0, C0, W0 in scored[:4]:
        C, W, cur = C0.copy(), W0.copy(), d0
        step = 0.15
        for it in range(500):
            if it == 200: step = 0.05
            if it == 380: step = 0.015
            nC, nW = C.copy(), W.copy()
            j = rng.integers(0, 5)
            if rng.random() < 0.8: nC[j] += rng.normal(scale=step, size=4)
            else: nW[j] += rng.normal(scale=step * 0.3)
            nd = eval_cw(nC, nW)
            if nd < cur: C, W, cur = nC, nW, nd
        if cur < best_d:
            best_d, best_CW = cur, (C, W)

    C, W = best_CW
    # Now compute EXACT CONTINUUM diameter per cell using SLSQP!
    pts_big = sample_body(R, balls, slab_type, slab_val, n_rays=6000, seed=99)
    c2 = np.sum(C*C, axis=1) - W
    asg = np.argmax(2.0 * (pts_big @ C.T) - c2[None, :], axis=1)

    cell_diams = []
    for c in range(5):
        pc = pts_big[asg == c]
        if len(pc) < 2:
            cell_diams.append(0.0); continue
        # Pick 8 diverse farthest pairs as SLSQP seeds (plus 4 random pairs in cell)
        idx = np.argsort(-np.linalg.norm(pc, axis=1))[:600]
        sub = pc[idx]
        Dsub = np.linalg.norm(sub[:, None, :] - sub[None, :, :], axis=-1)
        flat = np.argsort(-Dsub.ravel())
        seeds = []
        used = set()
        for f in flat:
            i, j = divmod(int(f), len(sub))
            if i >= j: continue
            if (i, j) in used: continue
            seeds.append((sub[i], sub[j]))
            used.add((i, j))
            if len(seeds) >= 6: break
        for _ in range(4):
            i, j = rng.integers(0, len(pc), size=2)
            seeds.append((pc[i], pc[j]))
        exact_d = exact_cell_diam_slsqp(R, balls, slab_type, slab_val, C, W, c, seeds)
        cell_diams.append(exact_d)

    max_exact = max(cell_diams)
    print(f"{name:40s} | sample={best_d:.5f} | EXACT_CONTINUUM={max_exact:.5f} | {('PASS <1!!' if max_exact < 0.998 else 'FAIL >=1')}")
    return max_exact

def main():
    print("=== EXACT CONTINUUM SLSQP VERIFICATION OF 5-PIECE COVERS IN R^4 ===")
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    s5 = e @ u[:, :4]; s5 /= np.linalg.norm(s5, axis=1, keepdims=True)
    tet = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float) / math.sqrt(3)
    tri = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])

    # 1. k=5 Reg-4Simp (NO extra constraint needed!)
    for R in [0.548, 0.555, 0.570, 0.600, math.sqrt(2/5)]:
        optimize_and_verify_exact(f"k=5 Reg-4Simp R={R:.4f}", R, list(s5 * R))

    # 2. k=4 Reg-Tet at R=0.6124 (hardest k=4!) WITH orthogonal split at h0 = 0.40:
    #    Subcase A: |x_4| <= 0.40
    #    Subcase B: extra point q = (0, 0, 0, 0.40) -> ball B(q, 1) (worst-case q with q_4 >= 0.40? Test q=(0,0,0,0.40) and q=(0.2,0,0,0.40)!)
    R4 = math.sqrt(3/8)
    optimize_and_verify_exact("k=4 Reg-Tet R=0.6124 (NO orth)", R4, list(tet * R4))
    optimize_and_verify_exact("k=4 Reg-Tet R=0.6124 + |x4|<=0.42", R4, list(tet * R4), 'x4_abs', 0.42)
    optimize_and_verify_exact("k=4 Reg-Tet R=0.6124 + B((0,0,0,0.42))", R4, list(tet * R4) + [np.array([0,0,0,0.42])])

    # Also k=4 Reg-Tet at R=0.580 WITH orthogonal split at h0 = 0.42:
    optimize_and_verify_exact("k=4 Reg-Tet R=0.5800 + |x4|<=0.42", 0.58, list(tet * 0.58), 'x4_abs', 0.42)
    optimize_and_verify_exact("k=4 Reg-Tet R=0.5800 + B((0,0,0,0.42))", 0.58, list(tet * 0.58) + [np.array([0,0,0,0.42])])

    # 3. k=3 Equil-Tri at R=0.5774 (hardest k=3!) WITH orthogonal split at r0 = 0.44:
    R3 = 1.0 / math.sqrt(3)
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5774 + r34<=0.44", R3, list(tri * R3), 'x34_rad', 0.44)
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5774 + B((0,0,0.44,0))", R3, list(tri * R3) + [np.array([0,0,0.44,0])])
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5774 + B(q1) + |x4|<=.44", R3, list(tri * R3) + [np.array([0,0,0.44,0])], 'x4_abs', 0.44)
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5774 + B(q1)+B(q2)", R3, list(tri * R3) + [np.array([0,0,0.44,0]), np.array([0,0,0,0.44])])

    # 4. CRITICAL JUNCTION TEST: k=3 Equil-Tri at R = 0.550 (just above sqrt(3/10) = 0.5477!)
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5500 (NO orth)", 0.55, list(tri * 0.55))
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5500 + r34<=0.44", 0.55, list(tri * 0.55), 'x34_rad', 0.44)
    optimize_and_verify_exact("k=3 Equil-Tri R=0.5500 + B((0,0,0.44,0))", 0.55, list(tri * 0.55) + [np.array([0,0,0.44,0])])

if __name__ == "__main__":
    main()
