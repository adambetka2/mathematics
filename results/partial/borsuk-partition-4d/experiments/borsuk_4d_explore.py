"""
4D Borsuk Partition Conjecture (#461) — Attack 1A & 1B Explorer
1. Validates positive controls:
   - Regular 4-simplex (5 vertices): diam = 1, chi(G_diam) = 5.
   - Lenz 2-arcs in R^4: Theta(n^2) diam edges, chi = 2.
2. Tests high-symmetry 4D polytopes, root systems, Hopf/quaternion codes,
   multi-shell unions, and Reuleaux/Meissner-like boundary subsets for chi(G_diam) >= 6.
3. Computes exact maximum diameter of 5 Voronoi cones of B^4(1) and tests
   whether ANY 5-part partition of S^3(1) / B^4(R) / K(p_1,...,p_k) beats sqrt(10/3)!
"""
import itertools
import math
import numpy as np
from z3 import Solver, Int, And, Or, sat, unsat

def diameter_graph_edges(pts, tol=1e-7):
    """Return (diam, edges) where edges are pairs with dist >= diam - tol."""
    pts = np.asarray(pts, dtype=np.float64)
    diff = pts[:, None, :] - pts[None, :, :]
    D = np.sqrt(np.sum(diff * diff, axis=-1))
    diam = float(np.max(D))
    n = len(pts)
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            if D[i, j] >= diam - tol:
                edges.append((i, j))
    return diam, edges, D

def is_k_colorable(n, edges, k):
    """Exact k-colorability via Z3."""
    if not edges:
        return True
    s = Solver()
    c = [Int(f"c_{i}") for i in range(n)]
    for i in range(n):
        s.add(c[i] >= 0, c[i] < k)
    # Break symmetry on first edge if exists
    s.add(c[edges[0][0]] == 0)
    s.add(c[edges[0][1]] == 1)
    for u, v in edges:
        s.add(c[u] != c[v])
    return s.check() == sat

def chromatic_number_capped(n, edges, max_k=7):
    for k in range(1, max_k + 1):
        if is_k_colorable(n, edges, k):
            return k
    return max_k + 1

def regular_4_simplex():
    """5 vertices of regular 4-simplex with edge length 1, centered at origin."""
    # Embed in R^5 as e_i - (1/5, ..., 1/5), project to R^4
    e = np.eye(5) - 0.2
    # Orthonormal basis for sum=0 hyperplane
    u, _, _ = np.linalg.svd(e)
    pts = e @ u[:, :4]
    # Scale so edge length is 1
    d01 = np.linalg.norm(pts[0] - pts[1])
    pts /= d01
    return pts

def gen_600_cell():
    """120 vertices of the 600-cell on S^3(1)."""
    phi = (1 + math.sqrt(5)) / 2
    pts = []
    # 8 vertices: permutations of (+-1, 0, 0, 0)
    for i in range(4):
        for s in (-1, 1):
            v = [0.0]*4
            v[i] = float(s)
            pts.append(v)
    # 16 vertices: (+-1/2, +-1/2, +-1/2, +-1/2)
    for signs in itertools.product((-0.5, 0.5), repeat=4):
        pts.append(list(signs))
    # 96 vertices: even permutations of (0, +-1/2, +-phi/2, +-1/(2*phi))
    base = [0.0, 0.5, phi/2, 1/(2*phi)]
    # Generate all 12 even permutations of (0,1,2,3)
    even_perms = []
    for p in itertools.permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j])
        if inv % 2 == 0:
            even_perms.append(p)
    for p in even_perms:
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    vals = [0.0, s1*0.5, s2*phi/2, s3/(2*phi)]
                    v = [vals[p[i]] for i in range(4)]
                    pts.append(v)
    pts = np.unique(np.round(pts, 12), axis=0)
    return pts

def gen_24_cell():
    """24 vertices of D4 root system (24-cell)."""
    pts = []
    for i in range(4):
        for j in range(i+1, 4):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [0.0]*4
                    v[i] = s1 / math.sqrt(2)
                    v[j] = s2 / math.sqrt(2)
                    pts.append(v)
    return np.array(pts)

def gen_F4_48():
    """48 roots of F4 (24-cell + dual 24-cell, rescaled to S^3)."""
    p1 = gen_24_cell()
    # Dual 24-cell: 8 permutations of (+-1,0,0,0) + 16 of (+-1/2)^4
    p2 = []
    for i in range(4):
        for s in (-1, 1):
            v = [0.0]*4; v[i] = float(s); p2.append(v)
    for signs in itertools.product((-0.5, 0.5), repeat=4):
        p2.append(list(signs))
    return np.vstack([p1, np.array(p2)])

def test_positive_controls():
    print("=== POSITIVE CONTROLS ===")
    s4 = regular_4_simplex()
    diam, edges, _ = diameter_graph_edges(s4)
    chi = chromatic_number_capped(len(s4), edges)
    R = np.max(np.linalg.norm(s4, axis=1))
    print(f"Regular 4-simplex: n={len(s4)}, R={R:.6f} (Jung={math.sqrt(2/5):.6f}), diam={diam:.6f}, |E|={len(edges)}, chi={chi}")
    assert abs(diam - 1.0) < 1e-9 and len(edges) == 10 and chi == 5

    # Lenz 2-arcs of angle 60 deg on orthogonal circles of radius 1/sqrt(2)
    m = 10
    r = 1.0 / math.sqrt(2)
    thetas = np.linspace(0, math.pi / 3, m)
    arc1 = np.column_stack([r*np.cos(thetas), r*np.sin(thetas), np.zeros(m), np.zeros(m)])
    arc2 = np.column_stack([np.zeros(m), np.zeros(m), r*np.cos(thetas), r*np.sin(thetas)])
    lenz = np.vstack([arc1, arc2])
    diam, edges, _ = diameter_graph_edges(lenz)
    chi = chromatic_number_capped(len(lenz), edges)
    print(f"Lenz 2-arcs (m={m}): n={len(lenz)}, diam={diam:.6f}, |E|={len(edges)}, chi={chi}")
    assert abs(diam - 1.0) < 1e-9 and len(edges) == m*m and chi == 2
    print("Positive controls PASSED!\n")

def test_hemisphere_and_cap_subsets():
    """
    Wait: any centrally symmetric set on S^3(1) has diameter 2 attained ONLY by antipodal pairs,
    so its diameter graph is a matching (chi = 2)!
    To get NON-ANTIPODAL diameter graphs (like Borsuk counterexamples in R^d!),
    we must take subsets of S^3(1) WITHOUT antipodal pairs, i.e., subsets where the
    maximum distance is strictly < 2 (like spherical caps, or two-distance sets,
    or subsets of the 600-cell / 24-cell / F4 with antipodes removed!).
    """
    print("=== TESTING POLYTOPE SUBSETS WITHOUT ANTIPODES ===")
    c600 = gen_600_cell()
    print(f"600-cell vertices: {len(c600)}")
    # Check distinct dot products in 600-cell
    G = c600 @ c600.T
    uniq = np.unique(np.round(G, 6))
    print(f"600-cell dot products: {uniq}")

    # Test spherical caps {x in 600-cell : x . u >= t} for various directions u and thresholds t!
    # Pick u = vertex, edge midpoint, face center, cell center, and random directions
    dirs = [c600[0]]
    # Find an edge midpoint (dot = phi/2 ~ 0.809)
    for j in range(1, len(c600)):
        if abs(np.dot(c600[0], c600[j]) - (1+math.sqrt(5))/4) < 1e-4:
            dirs.append((c600[0] + c600[j]) / np.linalg.norm(c600[0] + c600[j]))
            break
    # Cell center: regular tetrahedron in 600-cell
    rng = np.random.default_rng(42)
    for _ in range(20):
        v = rng.normal(size=4)
        dirs.append(v / np.linalg.norm(v))

    best_chi = 0
    for name, P in [("24-cell", gen_24_cell()), ("F4-48", gen_F4_48()), ("600-cell", c600)]:
        # For each cap threshold, check if antipodes are excluded (diam < 2)
        for di, u in enumerate(dirs[:12]):
            dots = P @ u
            for t in np.unique(np.round(dots, 5)):
                sub = P[dots >= t - 1e-6]
                if len(sub) < 6 or len(sub) > 80:
                    continue
                diam, edges, _ = diameter_graph_edges(sub, tol=1e-5)
                if diam > 1.999:
                    continue  # antipodal pairs dominate -> bipartite matching
                if len(edges) < 10:
                    continue
                chi = chromatic_number_capped(len(sub), edges, max_k=6)
                if chi >= 5:
                    print(f"  [{name}] dir={di}, t={t:.4f}, n={len(sub)}, diam={diam:.5f}, |E|={len(edges)}, chi={chi}")
                if chi > best_chi:
                    best_chi = chi
    print(f"Best chi found in caps of 24-cell / F4 / 600-cell: {best_chi}\n")

def test_voronoi_5_cone_exact_diam():
    """
    Check the EXACT maximum distance inside ONE Voronoi cone of a regular 4-simplex
    intersected with B^4(1) (and S^3(1)).
    Also optimize 5 arbitrary Voronoi centers on S^3(1) (and general 5-partitions of S^3(1))
    to find the exact minimum diameter of a 5-partition of S^3(1)!
    """
    print("=== VORONOI 5-CONE DIAMETER ANALYSIS ON S^3(1) & B^4(1) ===")
    s4 = regular_4_simplex()
    # Normalize simplex vertices to S^3(1)
    V = s4 / np.linalg.norm(s4, axis=1, keepdims=True)
    # Cone 0: {x in B^4(1) : x . V[0] >= x . V[j] for j=1..4}
    # Its extreme rays on S^3(1) are -V[1], -V[2], -V[3], -V[4]
    W = -V[1:]
    # Sample many points in Cone 0 on S^3(1): nonnegative combinations of W normalized
    rng = np.random.default_rng(0)
    # Include all face centers (subsets of 1,2,3,4 of W) + random Dirichlet samples
    pts = []
    for r in range(1, 5):
        for comb in itertools.combinations(range(4), r):
            x = np.sum(W[list(comb)], axis=0)
            pts.append(x / np.linalg.norm(x))
    # Random boundary points on 2-faces and 1-faces and interior
    for _ in range(5000):
        a = rng.exponential(size=4)
        # zero out random subset to sample boundary heavily
        if rng.random() < 0.7:
            k = rng.integers(1, 4)
            idx = rng.choice(4, size=k, replace=False)
            a[idx] = 0
        if np.sum(a) == 0: continue
        x = a @ W
        pts.append(x / np.linalg.norm(x))
    pts = np.array(pts)
    # Verify all in Cone 0
    dots = pts @ V.T
    assert np.all(dots[:, 0] >= np.max(dots[:, 1:], axis=1) - 1e-10)
    G = pts @ pts.T
    min_dot = float(np.min(G))
    max_dist = math.sqrt(max(0.0, 2.0 - 2.0 * min_dot))
    i, j = np.unravel_index(np.argmin(G), G.shape)
    print(f"5 regular-simplex Voronoi cones on B^4(1):")
    print(f"  min dot = {min_dot:.8f} (exact -2/3 = {-2/3:.8f})")
    print(f"  max dist = {max_dist:.8f} (exact sqrt(10/3) = {math.sqrt(10/3):.8f})")
    print(f"  max safe circumradius R = 1/max_dist = {1/max_dist:.8f} (exact sqrt(3/10) = {math.sqrt(3/10):.8f})")
    print(f"  Jung radius in R^4 = {math.sqrt(2/5):.8f}")
    print(f"  Achieved by points with barycentric coords:")
    # Express pts[i], pts[j] in basis W
    ci = np.linalg.solve(W.T, pts[i])
    cj = np.linalg.solve(W.T, pts[j])
    print(f"    x: {np.round(ci, 4)}, y: {np.round(cj, 4)}")

    # Compare with 6 Voronoi cones (e.g., 6-vertex polytope? No, 8-vertex cross-polytope = 8 cones,
    # what about 6 cones on S^3(1) = triangular bipyramid? Wait: S^3 = R^4!
    # 6 points in R^4: two orthogonal equilateral triangles in R^2 x R^2!
    # Let's check diameter of 6 Voronoi cones of (equilateral triangle in R^2 x {0}) U ({0} x equilateral triangle in R^2)!
    t1 = [[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)]
    t2 = [[0, 0, math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3)] for k in range(3)]
    U6 = np.array(t1 + t2)
    # Sample S^3 uniformly (100,000 pts) and compute diameter of each of the 6 Voronoi cells
    X = rng.normal(size=(100000, 4))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    assign = np.argmax(X @ U6.T, axis=1)
    c0 = X[assign == 0]
    # Exact max dist on sample (subsample 3000 extremal points)
    # Actually find boundary/random pairs
    sub = c0[:4000]
    d6 = math.sqrt(max(0.0, 2.0 - 2.0 * float(np.min(sub @ sub.T))))
    print(f"\n6 orthogonal-triangle Voronoi cones on B^4(1):")
    print(f"  sample max dist ~ {d6:.6f}, safe R ~ {1/d6:.6f} (vs Jung {math.sqrt(2/5):.6f})")

    # Wait: what is the MAXIMUM radius R for which 5 sets cover B^4(R) with diameter < 1?
    # Wait: what if we truncate the 5 Voronoi cones at the origin (e.g., 4 caps + 1 equator,
    # or 5 balls? No, 5 sets on S^3(1)!)
    # Let's check: for 5 balls of radius r covering S^3(1), by Borsuk-Ulam / Lusternik-Schnirelmann,
    # any covering of S^3(1) by 5 closed sets of diameter < 2 — what is the MINIMUM diameter
    # of a 5-covering of S^3(1)?!
    # Wait: if you use 5 SPHERICAL CAPS of equal angular radius theta on S^3(1) centered at
    # the 5 vertices of a regular 4-simplex:
    # A point x in S^3(1) is covered iff max_i (x . v_i) >= cos(theta).
    # What is min_{x in S^3} max_{i=1..5} (x . v_i)??
    # At x = -v_5, x . v_i = 1/4 for i=1..4, and -1 for i=5! So max_i (x . v_i) = 1/4!
    # Wait: is 1/4 the global minimum of max_i (x . v_i) on S^3?!
    # YES! Because sum_{i=1}^5 (x . v_i) = 0, if max_i = m, then 4m + (min_i) >= 0, and min_i >= -1,
    # so m >= 1/4, achieved uniquely at -v_1, ..., -v_5!
    # WAIT A SECOND!!
    # What is the DIAMETER of the spherical cap {x in S^3(1) : x . v_1 >= 1/4}?!
    # For x, y in the cap, x = (1/4) v_1 + sqrt(15/16) u, y = (1/4) v_1 - sqrt(15/16) u!
    # Distance = 2 * sqrt(15/16) = sqrt(15)/2 = 1.93649 > sqrt(10/3) = 1.82574!
    # So Voronoi cones (1.82574) are WAY BETTER than spherical caps (1.93649)!
    # WAIT: Can we IMPROVE the Voronoi 5-partition of S^3(1) below sqrt(10/3) = 1.82574?!
    # Let's check why the max pair in Cone 0 had x = (-v2-v3)/sqrt(3/2) and y = (-v4-v5)/sqrt(3/2):
    # Notice x is on the 2-face shared by Cones 0, 3, 4!
    # Wait: x . v_0 = x . v_3 = x . v_4 = +1/sqrt(6) > x . v_1 = x . v_2 = -sqrt(3/8)!
    # And y is on the 2-face shared by Cones 0, 1, 2!
    # WAIT A SECOND!!
    # Look at x and y:
    # x is shared by Cones {0, 3, 4}, and y is shared by Cones {0, 1, 2}!
    # If we break ties asymmetrically (or perturb the partition near the 1-skeleton/2-skeleton of
    # the Voronoi diagram of the 4-simplex!), say we assign the neighborhood of x to Cone 3 or 4,
    # and NOT to Cone 0?!
    # HOLD ON! Let's check if ANY 5-coloring of S^3(1) can avoid ALL distances >= sqrt(10/3) - eps!
    # Let's test on a fine spherical code / 600-cell / 120-cell / random S^3 graph!
    print("\n=== TESTING MIN DIAMETER OF 5-PARTITION OF S^3(1) ON 600-CELL (120 pts) ===")
    c600 = gen_600_cell()
    G600 = c600 @ c600.T
    # Binary search on threshold dot product tau: can we 5-color G_tau = {(i,j) : c_i . c_j <= tau}?
    # Notice dist(i,j) >= sqrt(2 - 2*tau).
    # For Voronoi 5-cones, min_dot = -2/3 = -0.6667 (dist = 1.8257).
    # Can 600-cell be 5-colored avoiding all pairs with dot <= tau for tau > -2/3?!
    for tau in [-0.667, -0.60, -0.55, -0.50, -0.45, -0.40, -0.35, -0.31]:
        edges = [(i, j) for i in range(len(c600)) for j in range(i+1, len(c600)) if G600[i, j] <= tau + 1e-6]
        ok = is_k_colorable(len(c600), edges, 5)
        d = math.sqrt(2 - 2*tau)
        print(f"  600-cell: avoid dot <= {tau:6.3f} (diam < {d:.5f}, |E|={len(edges):4d}) -> 5-colorable? {ok}")

if __name__ == "__main__":
    test_positive_controls()
    test_hemisphere_and_cap_subsets()
    test_voronoi_5_cone_exact_diam()
