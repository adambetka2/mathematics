"""
4D Borsuk (#461) — Final Deep-Dive on the Critical Gap R in [0.552, 0.570]
1. Test cutting-plane EXACT CONTINUUM 5-power-diagram on k=5 Reg-4Simp at R = 0.555, 0.560, 0.565, 0.570
   (does non-regular 5-power-diagram close the [0.552, 0.568] gap for k=5, OR is K(Reg-4Simp, R=0.560)
   genuinely NOT 5-coverable by convex power-diagram cells?).
2. Test a 600-point diameter-1 body inside K(Reg-4Simp, R=0.560) and K(Equil-Tri, R=0.577)
   (constructed by maximizing pairs near distance 1!) to measure the true hardest 5-partition diameter
   of an ACTUAL diameter-1 set in the critical regime!
"""
import math
import numpy as np
from borsuk_4d_cutting_plane import (
    SIMP5, best_petersen_rotation, cutting_plane_optimize, exact_partition_diam
)

def test_k5_gap():
    print("=== 1. EXACT CONTINUUM CUTTING-PLANE ON k=5 Reg-4Simp IN GAP R in [0.552, 0.570] ===")
    U5, F5 = best_petersen_rotation(-SIMP5, seed=1)
    C_rot = SIMP5 @ U5.T
    for R in [0.552, 0.556, 0.560, 0.565, 0.570]:
        d_rot = cutting_plane_optimize(f"k=5 Reg-4Simp R={R:.3f} (from PET-ROT)", R, list(SIMP5*R), None, 0.0, C_rot)
        d_aln = cutting_plane_optimize(f"k=5 Reg-4Simp R={R:.3f} (from ALIGNED)", R, list(SIMP5*R), None, 0.0, SIMP5)
        print(f"  --> R={R:.3f}: best exact continuum = {min(d_rot, d_aln):.6f}")

def test_dense_diam1_body_at_critical_R():
    """
    Build a dense 500-point diameter-1 body W at R = 0.560 (containing Reg-4Simp at R=0.560)
    and at R = 0.57735 (containing Equil-Tri at R=0.57735), maximizing surface area near S^3(R),
    and compute its best 5-partition diameter via multi-start minimax!
    """
    print("\n=== 2. DENSE 500-POINT DIAMETER-1 BODIES IN CRITICAL REGIME R = 0.560 & 0.5774 ===")
    rng = np.random.default_rng(2026)
    tri = np.array([[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)])

    for name, R, seed_pts in [
        ("k=5 Reg-4Simp R=0.560", 0.560, SIMP5 * 0.560),
        ("k=3 Equil-Tri R=0.5774", 1.0/math.sqrt(3), tri / math.sqrt(3)),
        ("4D Ball R=0.500", 0.500, np.zeros((1, 4))),
    ]:
        # Generate 40,000 candidate points on boundary of K(seed_pts, R)
        U = rng.normal(size=(40000, 4))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        tmax = np.full(len(U), R)
        if name != "4D Ball R=0.500":
            for b in seed_pts:
                dots = U @ b; b2 = float(np.dot(b, b))
                tmax = np.minimum(tmax, dots + np.sqrt(np.maximum(0.0, dots**2 + 1.0 - b2)))
        cands = U * tmax[:, None]
        # Sort descending by radius so we pack as many farthest-from-origin points as possible!
        order = np.argsort(-tmax)
        pts = list(seed_pts) if name != "4D Ball R=0.500" else []
        for idx in order:
            p = cands[idx]
            if pts:
                arr = np.array(pts)
                if np.max(np.linalg.norm(arr - p, axis=1)) > 1.0 + 1e-12:
                    continue
                # Enforce slight separation (0.12) so points spread across ALL of S^3 rather than clumping!
                if np.min(np.linalg.norm(arr - p, axis=1)) < 0.14:
                    continue
            pts.append(p)
            if len(pts) >= 450:
                break
        pts = np.array(pts)
        D = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
        diam = float(np.max(D))
        # Find best 5-partition over 15 restarts (including Voronoi starts!)
        best_5 = 10.0
        for rs in range(15):
            if rs < 5:
                Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
                col = np.argmax(pts @ (SIMP5 @ Q).T, axis=1)
            else:
                col = rng.integers(0, 5, size=len(pts))
            for _ in range(4000):
                wd = -1.0; wp = None; wc = -1
                for c in range(5):
                    idx = np.where(col == c)[0]
                    if len(idx) < 2: continue
                    subD = D[np.ix_(idx, idx)]
                    pos = np.argmax(subD)
                    i, j = divmod(pos, len(idx))
                    if subD[i, j] > wd:
                        wd = subD[i, j]; wp = (idx[i], idx[j]); wc = c
                u, v = wp
                bm = None; bnd_v = 10.0
                for pt in (u, v):
                    for nc in range(5):
                        if nc == wc: continue
                        idx = np.where(col == nc)[0]
                        nd = float(np.max(D[pt, idx])) if len(idx) > 0 else 0.0
                        if nd < bnd_v:
                            bnd_v = nd; bm = (pt, nc)
                if bnd_v < wd - 1e-9:
                    col[bm[0]] = bm[1]
                else:
                    break
            if wd < best_5:
                best_5 = wd
        print(f"  [{name:24s}] n={len(pts):3d}, diam={diam:.6f}, min 5-part diam = {best_5:.6f} (ratio={best_5/diam:.6f})")

if __name__ == "__main__":
    test_k5_gap()
    test_dense_diam1_body_at_critical_R()
