import itertools
import math
import numpy as np
from z3 import Solver, Int, And, Or, sat, unsat

def diameter_graph_edges(pts, tol=1e-7):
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
    if not edges:
        return True
    s = Solver()
    c = [Int(f"c_{i}") for i in range(n)]
    for i in range(n):
        s.add(c[i] >= 0, c[i] < k)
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
    e = np.eye(5) - 0.2
    u, _, _ = np.linalg.svd(e)
    pts = e @ u[:, :4]
    d01 = np.linalg.norm(pts[0] - pts[1])
    pts /= d01
    return pts

def gen_600_cell():
    phi = (1 + math.sqrt(5)) / 2
    pts = []
    for i in range(4):
        for s in (-1, 1):
            v = [0.0]*4
            v[i] = float(s)
            pts.append(v)
    for signs in itertools.product((-0.5, 0.5), repeat=4):
        pts.append(list(signs))
    base = [0.0, 0.5, phi/2, 1/(2*phi)]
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
    p1 = gen_24_cell()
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
    print("=== TESTING POLYTOPE SUBSETS WITHOUT ANTIPODES ===")
    c600 = gen_600_cell()
    print(f"600-cell vertices: {len(c600)}")
    G = c600 @ c600.T
    uniq = np.unique(np.round(G, 6))
    print(f"600-cell dot products: {uniq}")

    dirs = [c600[0]]
    for j in range(1, len(c600)):
        if abs(np.dot(c600[0], c600[j]) - (1+math.sqrt(5))/4) < 1e-4:
            dirs.append((c600[0] + c600[j]) / np.linalg.norm(c600[0] + c600[j]))
            break
    rng = np.random.default_rng(42)
    for _ in range(20):
        v = rng.normal(size=4)
        dirs.append(v / np.linalg.norm(v))

    best_chi = 0
    for name, P in [("24-cell", gen_24_cell()), ("F4-48", gen_F4_48()), ("600-cell", c600)]:
        for di, u in enumerate(dirs[:12]):
            dots = P @ u
            for t in np.unique(np.round(dots, 5)):
                sub = P[dots >= t - 1e-6]
                if len(sub) < 6 or len(sub) > 80:
                    continue
                diam, edges, _ = diameter_graph_edges(sub, tol=1e-5)
                if diam > 1.999:
                    continue
                if len(edges) < 10:
                    continue
                chi = chromatic_number_capped(len(sub), edges, max_k=6)
                if chi >= 5:
                    print(f"  [{name}] dir={di}, t={t:.4f}, n={len(sub)}, diam={diam:.5f}, |E|={len(edges)}, chi={chi}")
                if chi > best_chi:
                    best_chi = chi
    print(f"Best chi found in caps of 24-cell / F4 / 600-cell: {best_chi}\n")

def test_voronoi_5_cone_exact_diam():
    print("=== VORONOI 5-CONE DIAMETER ANALYSIS ON S^3(1) & B^4(1) ===")
    s4 = regular_4_simplex()
    V = s4 / np.linalg.norm(s4, axis=1, keepdims=True)
    W = -V[1:]
    rng = np.random.default_rng(0)
    pts = []
    for r in range(1, 5):
        for comb in itertools.combinations(range(4), r):
            x = np.sum(W[list(comb)], axis=0)
            pts.append(x / np.linalg.norm(x))
    for _ in range(5000):
        a = rng.exponential(size=4)
        if rng.random() < 0.7:
            k = rng.integers(1, 4)
            idx = rng.choice(4, size=k, replace=False)
            a[idx] = 0
        if np.sum(a) == 0: continue
        x = a @ W
        pts.append(x / np.linalg.norm(x))
    pts = np.array(pts)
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
    ci = np.linalg.solve(W.T, pts[i])
    cj = np.linalg.solve(W.T, pts[j])
    print(f"    x: {np.round(ci, 4)}, y: {np.round(cj, 4)}")

    t1 = [[math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3), 0, 0] for k in range(3)]
    t2 = [[0, 0, math.cos(2*math.pi*k/3), math.sin(2*math.pi*k/3)] for k in range(3)]
    U6 = np.array(t1 + t2)
    X = rng.normal(size=(100000, 4))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    assign = np.argmax(X @ U6.T, axis=1)
    c0 = X[assign == 0]
    sub = c0[:4000]
    d6 = math.sqrt(max(0.0, 2.0 - 2.0 * float(np.min(sub @ sub.T))))
    print(f"\n6 orthogonal-triangle Voronoi cones on B^4(1):")
    print(f"  sample max dist ~ {d6:.6f}, safe R ~ {1/d6:.6f} (vs Jung {math.sqrt(2/5):.6f})")

    print("\n=== TESTING MIN DIAMETER OF 5-PARTITION OF S^3(1) ON 600-CELL (120 pts) ===")
    c600 = gen_600_cell()
    G600 = c600 @ c600.T
    for tau in [-0.667, -0.60, -0.55, -0.50, -0.45, -0.40, -0.35, -0.31]:
        edges = [(i, j) for i in range(len(c600)) for j in range(i+1, len(c600)) if G600[i, j] <= tau + 1e-6]
        ok = is_k_colorable(len(c600), edges, 5)
        d = math.sqrt(2 - 2*tau)
        print(f"  600-cell: avoid dot <= {tau:6.3f} (diam < {d:.5f}, |E|={len(edges):4d}) -> 5-colorable? {ok}")

if __name__ == "__main__":
    test_positive_controls()
    test_hemisphere_and_cap_subsets()
    test_voronoi_5_cone_exact_diam()
