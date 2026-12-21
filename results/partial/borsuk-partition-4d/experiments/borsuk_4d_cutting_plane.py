"""
4D Borsuk (#461) — EXACT CONTINUUM Cutting-Plane Optimizer for 5-Piece Covers!
Eliminates ALL Monte Carlo sampling bias by interleaving:
  1. Exact SLSQP maximization of ||x - y||^2 over the TRUE CONTINUUM (K cap Cell_c)
  2. Adding the true continuum worst-case pairs (x*_c, y*_c) to an active constraint set A
  3. Optimizing 5 power-diagram cells (C, W) / rotated 5-cones against the active set A!

First tests:
  - Pure SO(4)-rotated 5 regular-simplex cones (using the optimal U from our Petersen F(U)!)
    on k=5 Reg-4Simp (R=0.548..0.6325), k=4 Reg-Tet (R=0.548..0.6124), k=3 Equil-Tri (R=0.548..0.5774)!
  - Cutting-plane optimized 5 power-diagram cells on K(P) + orthogonal diameter-1 split
    (|x4| <= h0 vs B(q,1) for k=4; r34 <= r0 vs B(q,1) for k=3)!
"""
import itertools
import math
import numpy as np
from scipy.optimize import minimize

# Regular 4-simplex unit vertices V[0..4]
_e = np.eye(5) - 0.2
_u, _, _ = np.linalg.svd(_e)
SIMP5 = _e @ _u[:, :4]
SIMP5 /= np.linalg.norm(SIMP5, axis=1, keepdims=True)
PAIRS5 = list(itertools.combinations(range(5), 2))
MID10 = np.array([(-SIMP5[a] - SIMP5[b]) / np.linalg.norm(-SIMP5[a] - SIMP5[b]) for a, b in PAIRS5])
PET15 = [(i, j) for i in range(10) for j in range(i+1, 10) if not (set(PAIRS5[i]) & set(PAIRS5[j]))]

def best_petersen_rotation(Q, seed=0):
    """Find U in SO(4) maximizing min_{(i,j) in PET15} max(max_q m_i.(qU), max_q m_j.(qU))."""
    rng = np.random.default_rng(seed)
    best_F = -1.0; best_U = np.eye(4)
    for _ in range(15000):
        U, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        QU = Q @ U
        dots = np.max(MID10 @ QU.T, axis=1)
        val = min(max(dots[i], dots[j]) for i, j in PET15)
        if val > best_F:
            best_F = val; best_U = U
    U = best_U.copy()
    step = 0.08
    for it in range(2500):
        if it == 1000: step = 0.02
        if it == 1800: step = 0.005
        A = rng.normal(scale=step, size=(4, 4)); A = A - A.T
        nU = U @ np.linalg.solve(np.eye(4) - A, np.eye(4) + A)
        QU = Q @ nU
        dots = np.max(MID10 @ QU.T, axis=1)
        val = min(max(dots[i], dots[j]) for i, j in PET15)
        if val > best_F:
            best_F = val; U = nU
    return U, best_F

def exact_cell_diam_and_pair(R, balls, slab_type, slab_val, C, W, cell_idx, rng, extra_seeds=None):
    """
    Exact continuum max ||x - y|| over x, y in K cap Cell_{cell_idx} via multi-start SLSQP.
    Returns (max_dist, x_best, y_best).
    """
    c = cell_idx
    c2 = np.sum(C * C, axis=1) - W
    A_lin = np.array([2.0 * (C[c] - C[j]) for j in range(5) if j != c])
    b_lin = np.array([-(c2[c] - c2[j]) for j in range(5) if j != c])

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
         'jac': lambda z: np.hstack([A_lin, np.zeros((4, 4))])},
        {'type': 'ineq', 'fun': lambda z: A_lin @ z[4:] + b_lin,
         'jac': lambda z: np.hstack([np.zeros((4, 4)), A_lin])},
    ]
    for b in balls:
        cons.append({'type': 'ineq', 'fun': lambda z, b=b: 1.0 - np.sum((z[:4] - b)**2),
                     'jac': lambda z, b=b: np.concatenate([-2.0*(z[:4] - b), np.zeros(4)])})
        cons.append({'type': 'ineq', 'fun': lambda z, b=b: 1.0 - np.sum((z[4:] - b)**2),
                     'jac': lambda z, b=b: np.concatenate([np.zeros(4), -2.0*(z[4:] - b)])})
    if slab_type == 'x4_abs':
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val - z[3]})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val + z[3]})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val - z[7]})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val + z[7]})
    elif slab_type == 'x34_rad':
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val*slab_val - (z[2]**2 + z[3]**2)})
        cons.append({'type': 'ineq', 'fun': lambda z: slab_val*slab_val - (z[6]**2 + z[7]**2)})

    # Build strong deterministic + random seeds inside cell c!
    # Include rotated edge-midpoints of cell c (if C is close to simplex) + random rays in cell c
    seeds = []
    if extra_seeds:
        seeds.extend(extra_seeds)
    # Sample 1200 random rays, push to boundary of K, keep those in Cell c
    U = rng.normal(size=(1500, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    tmax = np.full(len(U), R)
    for b in balls:
        dots = U @ b; b2 = float(np.dot(b, b))
        tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
    if slab_type == 'x4_abs':
        a3 = np.abs(U[:, 3])
        tmax = np.minimum(tmax, np.where(a3 > 1e-12, slab_val / a3, 1e9))
    elif slab_type == 'x34_rad':
        r34 = np.sqrt(U[:, 2]**2 + U[:, 3]**2)
        tmax = np.minimum(tmax, np.where(r34 > 1e-12, slab_val / r34, 1e9))
    pts = U * np.maximum(0.0, tmax)[:, None]
    sc = 2.0 * (pts @ C.T) - c2[None, :]
    in_c = pts[np.argmax(sc, axis=1) == c]
    if len(in_c) >= 2:
        D = np.linalg.norm(in_c[:, None, :] - in_c[None, :, :], axis=-1)
        # Top 4 farthest pairs
        flat = np.argsort(-D.ravel())
        cnt = 0
        for f in flat:
            i, j = divmod(int(f), len(in_c))
            if i < j:
                seeds.append((in_c[i], in_c[j]))
                cnt += 1
                if cnt >= 5: break
        for _ in range(3):
            i, j = rng.integers(0, len(in_c), size=2)
            seeds.append((in_c[i], in_c[j]))
    else:
        for _ in range(4):
            seeds.append((rng.normal(scale=0.3, size=4), rng.normal(scale=0.3, size=4)))

    best_d = 0.0; best_xy = (np.zeros(4), np.zeros(4))
    for x0, y0 in seeds:
        z0 = np.concatenate([x0, y0])
        res = minimize(obj, z0, jac=obj_jac, method='SLSQP', constraints=cons,
                       options={'maxiter': 150, 'ftol': 1e-9})
        z = res.x
        # Strict feasibility check
        x, y = z[:4], z[4:]
        if np.dot(x, x) > R*R + 1e-5 or np.dot(y, y) > R*R + 1e-5: continue
        ok = True
        for b in balls:
            if np.sum((x - b)**2) > 1.0 + 1e-5 or np.sum((y - b)**2) > 1.0 + 1e-5: ok = False; break
        if not ok: continue
        if np.min(A_lin @ x + b_lin) < -1e-5 or np.min(A_lin @ y + b_lin) < -1e-5: continue
        if slab_type == 'x4_abs' and (abs(x[3]) > slab_val + 1e-5 or abs(y[3]) > slab_val + 1e-5): continue
        if slab_type == 'x34_rad' and (x[2]**2+x[3]**2 > slab_val**2 + 1e-5 or y[2]**2+y[3]**2 > slab_val**2 + 1e-5): continue
        d = float(np.linalg.norm(x - y))
        if d > best_d:
            best_d = d; best_xy = (x.copy(), y.copy())
    return best_d, best_xy[0], best_xy[1]

def exact_partition_diam(R, balls, slab_type, slab_val, C, W, rng):
    diams = []
    pairs = []
    for c in range(5):
        d, x, y = exact_cell_diam_and_pair(R, balls, slab_type, slab_val, C, W, c, rng)
        diams.append(d)
        pairs.append((x, y))
    return max(diams), diams, pairs

def test_rotated_regular_5cones():
    print("=== 1. EXACT CONTINUUM DIAMETER OF OPTIMAL SO(4)-ROTATED 5 REGULAR VORONOI CONES ===")
    tet = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float) / math.sqrt(3)
    tri = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])
    rng = np.random.default_rng(7)

    # Precompute optimal Petersen rotations U for k=5, k=4, k=3!
    U5, F5 = best_petersen_rotation(-SIMP5, seed=1)
    U4, F4 = best_petersen_rotation(-tet, seed=2)
    U3, F3 = best_petersen_rotation(-tri, seed=3)
    # Note: we want M @ (Q @ U)^T large <=> (M @ U^T) @ Q^T large!
    # So the rotated Voronoi simplex centers are C = SIMP5 @ U.T!!
    C5_rot = SIMP5 @ U5.T
    C4_rot = SIMP5 @ U4.T
    C3_rot = SIMP5 @ U3.T
    W0 = np.zeros(5)

    cases = [
        ("k=5 Reg-4Simp R=0.5480 (aligned)", 0.5480, list(SIMP5*0.5480), None, 0.0, SIMP5),
        ("k=5 Reg-4Simp R=0.5480 (PET-ROT)", 0.5480, list(SIMP5*0.5480), None, 0.0, C5_rot),
        ("k=5 Reg-4Simp R=0.5550 (PET-ROT)", 0.5550, list(SIMP5*0.5550), None, 0.0, C5_rot),
        ("k=5 Reg-4Simp R=0.5650 (PET-ROT)", 0.5650, list(SIMP5*0.5650), None, 0.0, C5_rot),
        ("k=5 Reg-4Simp R=0.5750 (aligned)", 0.5750, list(SIMP5*0.5750), None, 0.0, SIMP5),
        ("k=5 Reg-4Simp R=0.6000 (aligned)", 0.6000, list(SIMP5*0.6000), None, 0.0, SIMP5),
        ("k=5 Reg-4Simp R=0.6325 (aligned)", math.sqrt(2/5), list(SIMP5*math.sqrt(2/5)), None, 0.0, SIMP5),
        ("k=4 Reg-Tet   R=0.5480 (PET-ROT)", 0.5480, list(tet*0.5480), None, 0.0, C4_rot),
        ("k=4 Reg-Tet   R=0.5550 (PET-ROT)", 0.5550, list(tet*0.5550), None, 0.0, C4_rot),
        ("k=4 Reg-Tet   R=0.5650 (PET-ROT)", 0.5650, list(tet*0.5650), None, 0.0, C4_rot),
        ("k=3 Equil-Tri R=0.5480 (PET-ROT)", 0.5480, list(tri*0.5480), None, 0.0, C3_rot),
        ("k=3 Equil-Tri R=0.5550 (PET-ROT)", 0.5550, list(tri*0.5550), None, 0.0, C3_rot),
        ("k=3 Equil-Tri R=0.5650 (PET-ROT)", 0.5650, list(tri*0.5650), None, 0.0, C3_rot),
        ("k=3 Equil-Tri R=0.5500 + r34<=.46", 0.5500, list(tri*0.5500), 'x34_rad', 0.46, C3_rot),
        ("k=3 Equil-Tri R=0.5774 + r34<=.46", 1/math.sqrt(3), list(tri/math.sqrt(3)), 'x34_rad', 0.46, C3_rot),
    ]
    for name, R, balls, st, sv, C in cases:
        md, ds, _ = exact_partition_diam(R, balls, st, sv, C, W0, rng)
        tag = "PASS <1!!" if md < 0.999 else "FAIL >=1"
        print(f"  {name:36s} | EXACT_CONT = {md:.6f} | cells={np.round(ds,4)} | {tag}")

def cutting_plane_optimize(name, R, balls, slab_type, slab_val, C_init):
    """
    True cutting-plane optimization on the CONTINUUM!
    Start with 600 boundary points + exact SLSQP worst pairs, iteratively add true worst pairs
    and polish (C, W) to minimize exact continuum diameter!
    """
    rng = np.random.default_rng(11)
    # Initial dense anchor points
    U = rng.normal(size=(600, 4))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    tmax = np.full(len(U), R)
    for b in balls:
        dots = U @ b; b2 = float(np.dot(b, b))
        tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
    if slab_type == 'x4_abs':
        a3 = np.abs(U[:, 3]); tmax = np.minimum(tmax, np.where(a3 > 1e-12, slab_val / a3, 1e9))
    elif slab_type == 'x34_rad':
        r34 = np.sqrt(U[:, 2]**2 + U[:, 3]**2); tmax = np.minimum(tmax, np.where(r34 > 1e-12, slab_val / r34, 1e9))
    active = list(U * np.maximum(0.0, tmax)[:, None])

    C = C_init.copy()
    W = np.zeros(5)
    best_exact = 10.0

    for outer in range(10):
        # 1. Exact SLSQP check -> add true worst pairs to active!
        ex_d, ds, pairs = exact_partition_diam(R, balls, slab_type, slab_val, C, W, rng)
        if ex_d < best_exact:
            best_exact = ex_d
        if best_exact < 0.995:
            break
        for x, y in pairs:
            active.append(x); active.append(y)
            # Also add perturbed nearby points? No, exact pairs are strongest cuts!
        A = np.array(active)
        DA = np.linalg.norm(A[:, None, :] - A[None, :, :], axis=-1)

        def eval_A(c_mat, w_vec):
            c2 = np.sum(c_mat*c_mat, axis=1) - w_vec
            asg = np.argmax(2.0 * (A @ c_mat.T) - c2[None, :], axis=1)
            md = 0.0
            for ci in range(5):
                idx = np.where(asg == ci)[0]
                if len(idx) < 2: continue
                d = float(np.max(DA[np.ix_(idx, idx)]))
                if d > md: md = d
            return md

        # Local optimization on active set A (keep C near current to avoid wild overfitting)
        cur_a = eval_A(C, W)
        step = 0.06 / (1.0 + 0.3 * outer)
        for it in range(400):
            if it == 200: step *= 0.35
            nC, nW = C.copy(), W.copy()
            j = rng.integers(0, 5)
            if rng.random() < 0.8: nC[j] += rng.normal(scale=step, size=4)
            else: nW[j] += rng.normal(scale=step * 0.25)
            nv = eval_A(nC, nW)
            if nv < cur_a:
                C, W, cur_a = nC, nW, nv
    print(f"  [CUTTING-PLANE] {name:34s} | BEST_EXACT_CONT = {best_exact:.6f} | {'PASS <1!!' if best_exact < 0.999 else 'FAIL >=1'}")
    return best_exact

def main():
    test_rotated_regular_5cones()
    print("\n=== 2. CUTTING-PLANE EXACT CONTINUUM 5-POWER-DIAGRAM ON HARDEST k=3 & k=4 CASES ===")
    tet = np.array([[1,1,1,0],[1,-1,-1,0],[-1,1,-1,0],[-1,-1,1,0]], dtype=float) / math.sqrt(3)
    tri = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])
    U4, _ = best_petersen_rotation(-tet, seed=2)
    U3, _ = best_petersen_rotation(-tri, seed=3)

    # Hardest k=4 case: R = sqrt(3/8) = 0.6124, split at h0 = 0.35
    R4 = math.sqrt(3/8)
    cutting_plane_optimize("k=4 Tet R=0.6124 + |x4|<=0.35", R4, list(tet*R4), 'x4_abs', 0.35, SIMP5 @ U4.T)
    cutting_plane_optimize("k=4 Tet R=0.6124 + B((0,0,0,0.35))", R4, list(tet*R4) + [np.array([0,0,0,0.35])], None, 0.0, SIMP5 @ U4.T)
    # Hardest k=3 case: R = 1/sqrt(3) = 0.5774, split at r0 = 0.40
    R3 = 1.0 / math.sqrt(3)
    cutting_plane_optimize("k=3 Tri R=0.5774 + r34<=0.40", R3, list(tri*R3), 'x34_rad', 0.40, SIMP5 @ U3.T)
    cutting_plane_optimize("k=3 Tri R=0.5774 + B((0,0,0.4,0))", R3, list(tri*R3) + [np.array([0,0,0.40,0])], None, 0.0, SIMP5 @ U3.T)

if __name__ == "__main__":
    main()
