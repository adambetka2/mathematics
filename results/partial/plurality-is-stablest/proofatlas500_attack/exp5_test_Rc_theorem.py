"""
CRITICAL TEST — Experiment 5:
Test our newly derived EXACT second-variation identity for q = 3 in R^2 for ALL rho in (0, 1):
  Q(T^{(v(c))} + C) = (1/rho - 1) sum_e int_{Sigma_e} kappa_e (<v(c), N_e> + c_e)^2 dgamma_2 + R(c),
where on {c_1 + c_2 + c_3 = 0}:
  R(c) = 2 sum_e c_e^2 (K_{ee} - M_{ee})
         - 2 (c_1 c_2 K_{12} + c_2 c_3 K_{23} + c_3 c_1 K_{31})
         + (c_1^2 + c_2^2) M_{12} + (c_2^2 + c_3^2) M_{23} + (c_3^2 + c_1^2) M_{31},
with
  K_{e,e'} = iint_{Sigma_e x Sigma_{e'}} U_rho(x, y) dgamma_2(x) dgamma_2(y),
  M_{e,e'} = iint_{Sigma_e x Sigma_{e'}} U_rho(x, y) <N_e(x), N_{e'}(y)> dgamma_2(x) dgamma_2(y),
and trace:
  E_c[R(c)] = (2/3) sum_e (K_{ee} - M_{ee}) + (1/3) sum_{e < e'} (K_{e,e'} + 2 M_{e,e'}).

TEST WHETHER:
  (1) E_c[R(c)] >= 0 ALWAYS?
  (2) max_{||c||=1, sum c=0} R(c) >= 0 ALWAYS?
  (3) max_{||c||=1, sum c=0} Q(T^{(v(c))} + C) > 0 for EVERY non-simplex partition?
"""
import math
import numpy as np

def mehler_2d(X, Y, rho):
    """
    Exact 2D Ornstein-Uhlenbeck kernel U_rho(x, y) with respect to gamma_2(x) gamma_2(y):
    U_rho(x, y) = (1 / (1 - rho^2)) * exp( - (rho^2 (|x|^2 + |y|^2) - 2 rho x.y) / (2 (1 - rho^2)) ).
    Check: int U_rho(x, y) dgamma_2(y) = 1.
    """
    s2 = 1.0 - rho * rho
    x2 = np.sum(X**2, axis=1)[:, None]
    y2 = np.sum(Y**2, axis=1)[None, :]
    xy = X @ Y.T
    return (1.0 / s2) * np.exp(-(rho * rho * (x2 + y2) - 2.0 * rho * xy) / (2.0 * s2))

def gaussian_density_2d(X):
    return np.exp(-0.5 * np.sum(X**2, axis=1)) / (2.0 * math.pi)

def make_ray(origin, angle, n_pts=80, L=6.0):
    """Ray starting at origin in direction (cos a, sin a); normal is (-sin a, cos a) (CCW 90 deg)."""
    t, w = np.polynomial.legendre.leggauss(n_pts)
    s = 0.5 * L * (t + 1.0)
    ds = 0.5 * L * w
    dvec = np.array([math.cos(angle), math.sin(angle)])
    nvec = np.array([-math.sin(angle), math.cos(angle)])  # CCW normal
    pts = origin[None, :] + s[:, None] * dvec[None, :]
    wts = ds * gaussian_density_2d(pts)
    normals = np.repeat(nvec[None, :], n_pts, axis=0)
    return pts, wts, normals

def make_circle(center, radius, n_pts=100, sign=1.0):
    """Circle of radius R; outward normal * sign."""
    th = np.linspace(0.0, 2.0 * math.pi, n_pts, endpoint=False)
    dth = 2.0 * math.pi / n_pts
    pts = center[None, :] + radius * np.column_stack([np.cos(th), np.sin(th)])
    wts = (radius * dth) * gaussian_density_2d(pts)
    normals = sign * np.column_stack([np.cos(th), np.sin(th)])
    return pts, wts, normals

def make_arc(center, radius, a0, a1, n_pts=60, sign=1.0):
    t, w = np.polynomial.legendre.leggauss(n_pts)
    th = 0.5 * (a1 - a0) * t + 0.5 * (a1 + a0)
    dth = 0.5 * (a1 - a0) * w
    pts = center[None, :] + radius * np.column_stack([np.cos(th), np.sin(th)])
    wts = (radius * dth) * gaussian_density_2d(pts)
    normals = sign * np.column_stack([np.cos(th), np.sin(th)])
    return pts, wts, normals

def make_segment(p0, p1, n_pts=60):
    t, w = np.polynomial.legendre.leggauss(n_pts)
    u = 0.5 * (t + 1.0)
    du = 0.5 * w
    dv = p1 - p0
    L = float(np.linalg.norm(dv))
    dvec = dv / L
    nvec = np.array([-dvec[1], dvec[0]])  # CCW normal
    pts = p0[None, :] + u[:, None] * dv[None, :]
    wts = (L * du) * gaussian_density_2d(pts)
    normals = np.repeat(nvec[None, :], n_pts, axis=0)
    return pts, wts, normals

def eval_R_matrix(edges, rho):
    """
    edges: list of 3 tuples (pts, wts, normals) for Sigma_{12}, Sigma_{23}, Sigma_{31}.
    Note: for a 3-partition around a vertex in CCW order A1, A2, A3:
      - ray1 separates A3 (below) and A1 (above)? Wait: let's be 100% consistent!
      Suppose A1 occupies [a_31, a_12], A2 occupies [a_12, a_23], A3 occupies [a_23, a_31 + 2pi].
      Then:
        - Sigma_{12} is ray at angle a_12; N_{12} points from A1 into A2 = CCW normal!
        - Sigma_{23} is ray at angle a_23; N_{23} points from A2 into A3 = CCW normal!
        - Sigma_{31} is ray at angle a_31; N_{31} points from A3 into A1 = CCW normal!
      Check 120 deg: a_12 = 0, a_23 = 2pi/3, a_31 = 4pi/3 -> N_1 = (0,1), N_2 = (-sqrt(3)/2, -1/2), N_3 = (sqrt(3)/2, -1/2).
      <N_1, N_2> = -1/2, <N_2, N_3> = -1/2, <N_3, N_1> = -1/2! PERFECT!
    """
    K = np.zeros((3, 3))
    M = np.zeros((3, 3))
    for i in range(3):
        pi, wi, ni = edges[i]
        if len(pi) == 0:
            continue
        for j in range(i, 3):
            pj, wj, nj = edges[j]
            if len(pj) == 0:
                continue
            U = mehler_2d(pi, pj, rho)
            ww = wi[:, None] * wj[None, :]
            kval = float(np.sum(ww * U))
            ndot = ni @ nj.T
            mval = float(np.sum(ww * U * ndot))
            K[i, j] = K[j, i] = kval
            M[i, j] = M[j, i] = mval

    # Build 3x3 symmetric matrix A_R such that c^T A_R c = R(c)
    # R(c) = 2 sum_e c_e^2 (K_{ee} - M_{ee}) - 2 sum_{e<f} c_e c_f K_{ef} + sum_{e<f} (c_e^2 + c_f^2) M_{ef}
    A_R = np.zeros((3, 3))
    for e in range(3):
        A_R[e, e] = 2.0 * (K[e, e] - M[e, e])
    for e, f in [(0, 1), (1, 2), (2, 0)]:
        A_R[e, f] -= K[e, f]
        A_R[f, e] -= K[e, f]
        A_R[e, e] += M[e, f]
        A_R[f, f] += M[e, f]

    # Restrict A_R to the 2D subspace {c1 + c2 + c3 = 0} via orthonormal basis B (3x2)
    B = np.array([
        [1.0 / math.sqrt(2.0),  1.0 / math.sqrt(6.0)],
        [-1.0 / math.sqrt(2.0), 1.0 / math.sqrt(6.0)],
        [0.0,                  -2.0 / math.sqrt(6.0)],
    ])
    R2 = B.T @ A_R @ B
    evals = np.linalg.eigvalsh(R2)  # [lam_min, lam_max]
    trace_avg = 0.5 * float(np.trace(R2))  # equals E_c[R(c)] for ||c||=1, sum c=0!
    # Double check our closed form for E_c[R(c)]
    cf = (2.0 / 3.0) * (K[0,0]-M[0,0] + K[1,1]-M[1,1] + K[2,2]-M[2,2]) + (1.0 / 3.0) * (
        (K[0,1]+2*M[0,1]) + (K[1,2]+2*M[1,2]) + (K[2,0]+2*M[2,0])
    )
    assert abs(trace_avg - cf) < 1e-12, f"{trace_avg} vs {cf}"
    return evals[0], evals[1], trace_avg, K, M

def run_tests():
    print("=== TEST 5: SIGN OF R(c) AND E_c[R(c)] ON ADVERSARIAL 3-PARTITIONS IN R^2 ===")
    empty = (np.zeros((0, 2)), np.zeros(0), np.zeros((0, 2)))

    configs = []
    # 1. Standard 3-simplex (sanity check: must be 0!)
    configs.append(("Standard S_3 (120,120,120)", [
        make_ray(np.zeros(2), 0.0),
        make_ray(np.zeros(2), 2*math.pi/3),
        make_ray(np.zeros(2), 4*math.pi/3),
    ]))
    # 2. Shifted 3-simplex (vertex at (0.8, 0.3))
    configs.append(("Shifted S_3 (0.8,0.3)", [
        make_ray(np.array([0.8, 0.3]), 0.0),
        make_ray(np.array([0.8, 0.3]), 2*math.pi/3),
        make_ray(np.array([0.8, 0.3]), 4*math.pi/3),
    ]))
    # 3. Angle-deformed cones (theta1, theta2, theta3) summing to 2pi!
    for degs in [(150, 105, 105), (180, 90, 90), (200, 80, 80), (240, 60, 60), (280, 40, 40), (320, 20, 20), (350, 5, 5), (170, 170, 20)]:
        a1 = 0.0
        a2 = math.radians(degs[0])
        a3 = math.radians(degs[0] + degs[1])
        configs.append((f"Cone {degs}", [
            make_ray(np.zeros(2), a1),
            make_ray(np.zeros(2), a2),
            make_ray(np.zeros(2), a3),
        ]))
    # 4. Shifted extreme obtuse cone (240, 60, 60) shifted so large cell is shrunk to 1/3!
    # Wait: if A2 has angle 240 deg (centered at angle 120 deg), shift vertex along angle 120 deg!
    for shift in [0.5, 1.0, 1.5, 2.0]:
        a1, a2, a3 = 0.0, math.radians(240), math.radians(300)
        # A2 is [0, 240], bisector is 120 deg; shift vertex toward +120 deg to shrink A2!
        v = shift * np.array([math.cos(math.radians(120)), math.sin(math.radians(120))])
        configs.append((f"Shifted (240,60,60) d={shift}", [
            make_ray(v, a1),
            make_ray(v, a2),
            make_ray(v, a3),
        ]))
    # 5. Shifted T-junction (180, 90, 90) shifted along bisector of 180 (90 deg)
    for shift in [0.3, 0.8, 1.5]:
        v = np.array([0.0, shift])
        configs.append((f"Shifted T-junc (180,90,90) y={shift}", [
            make_ray(v, 0.0),
            make_ray(v, math.pi),
            make_ray(v, 1.5 * math.pi),
        ]))
    # 6. Parallel 1D slabs: A1={x<-a}, A2={-a<x<a}, A3={x>a}
    a_slab = 0.430727  # Phi^{-1}(2/3)
    s1 = make_segment(np.array([-a_slab, -6.0]), np.array([-a_slab, 6.0]), n_pts=100)
    # Normal of segment going UP is (-1, 0), we want (+1, 0) from A1 to A2 -> negate!
    s1 = (s1[0], s1[1], -s1[2])
    s2 = make_segment(np.array([a_slab, -6.0]), np.array([a_slab, 6.0]), n_pts=100)
    s2 = (s2[0], s2[1], -s2[2])
    configs.append(("Balanced 1D slabs", [s1, s2, empty]))
    # 7. Disk + 2 half-annuli (A1 = disk r<r0, A2 = {r>r0, y>0}, A3 = {r>r0, y<0})
    r0 = math.sqrt(2.0 * math.log(1.5))  # gamma_2(disk) = 1/3!
    e12 = make_arc(np.zeros(2), r0, 0.0, math.pi, sign=1.0)      # A1->A2 outward
    e31 = make_arc(np.zeros(2), r0, math.pi, 2*math.pi, sign=-1.0)  # A3->A1 inward!
    # Sigma_23 = two rays along x-axis for r > r0:
    # right ray (x>r0, y=0): A2 above, A3 below -> N_23 = (0, -1)!
    rR = make_ray(np.array([r0, 0.0]), 0.0)
    rR = (rR[0], rR[1], -rR[2])
    # left ray (x<-r0, y=0): A2 above, A3 below -> N_23 = (0, -1)! (ray at pi has CCW normal (0,-1)!)
    rL = make_ray(np.array([-r0, 0.0]), math.pi)
    e23 = (np.vstack([rR[0], rL[0]]), np.concatenate([rR[1], rL[1]]), np.vstack([rR[2], rL[2]]))
    configs.append(("Disk + 2 half-annuli", [e12, e23, e31]))
    # 8. Concentric rings: A1={r<r0}, A2={r0<r<r1}, A3={r>r1}
    r1 = math.sqrt(2.0 * math.log(3.0))
    configs.append(("Concentric rings", [
        make_circle(np.zeros(2), r0, sign=1.0),
        make_circle(np.zeros(2), r1, sign=1.0),
        empty,
    ]))

    for rho in [0.2, 0.5, 0.8, 0.95]:
        print(f"\n--- rho = {rho} ---")
        for name, edges in configs:
            lmin, lmax, tr_avg, K, M = eval_R_matrix(edges, rho)
            tag_tr = "NEG TRACE!!!" if tr_avg < -1e-9 else "tr >= 0"
            tag_max = "ALL NEG!!!" if lmax < -1e-9 else "lmax >= 0"
            print(f"  {name:34s} | lmin={lmin:+.4e} | lmax={lmax:+.4e} | E[R]={tr_avg:+.4e}  [{tag_tr}, {tag_max}]")

if __name__ == "__main__":
    run_tests()
