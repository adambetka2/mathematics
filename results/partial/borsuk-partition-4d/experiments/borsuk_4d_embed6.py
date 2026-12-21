"""
4D Borsuk (#461) — Exact Diameter-1 Embedding of 6-Chromatic K_6-Free Graphs in R^4!
If ANY 6-chromatic graph G embeds in R^4 with:
    ||x_i - x_j|| = 1  for all (i, j) in E(G), AND
    ||x_i - x_j|| <= 1 for all (i, j) not in E(G),
then X is a finite diameter-1 set in R^4 with chi(G_diam(X)) >= 6 -> 100% DISPROOF of #461!

Positive Controls FIRST:
  - K_5 (chi=5): MUST achieve E = 0 (< 1e-16)!
  - K_6 (chi=6): MUST fail with E > 0!
  - C_5 (chi=3): MUST achieve E = 0!
  - Petersen graph KG(5,2) (10v, chi=3): MUST achieve E = 0! (rectified 4-simplex!)

Then test a wide battery of 6-chromatic K_6-free graphs:
  1. K_3 + C_5 (8v, chi=6, omega=5)
  2. K_2 + Moser spindle (9v, chi=6, omega=5)
  3. C_5 + C_5 (10v, chi=6, omega=4)
  4. K_2 + Grotzsch (13v, chi=6, omega=4)
  5. K_1 + Chvatal? (Chvatal is 4-chromatic -> K_2 + Chvatal = 14v, chi=6)
  6. K_2 + C_5-complement (7v -> K_5 in complement, wait C_5-bar = C_5)
  7. Schrijver graph SG(8, 2) (20v, chi=6, omega=4!)
  8. Kneser graph KG(8, 2) (28v, chi=6, omega=4!)
  9. Mycielski M_5 + K_1 (24v, chi=6, omega=3!)
 10. Mycielski M_6 (47v, chi=6, omega=2 -- TRIANGLE-FREE!!)
 11. Generalized Mycielskian M_3(C_5) + ... and Circulant 6-chromatic graphs!
 12. Paley / Cayley / Toft 6-critical graphs & K_5-free 6-chromatic graphs!
 13. Graph-level continuous search: Hajos / join of odd cycles C_5+C_7, C_7+C_7, etc.!
"""
import itertools
import math
import numpy as np
from scipy.optimize import minimize

def join_graphs(n1, E1, n2, E2):
    E = list(E1) + [(u + n1, v + n1) for u, v in E2]
    for u in range(n1):
        for v in range(n2):
            E.append((u, n1 + v))
    return n1 + n2, E

def complete_graph(n):
    return n, [(i, j) for i in range(n) for j in range(i+1, n)]

def cycle_graph(n):
    return n, [(i, (i+1)%n) for i in range(n)]

def moser_spindle():
    # 7 vertices, chi=4, unit-distance in R^2!
    E = [(0,1),(0,2),(1,2), (0,3),(0,4),(3,4), (1,5),(2,5), (3,6),(4,6), (5,6)]
    return 7, E

def mycielski(n, E):
    # Given G on 0..n-1, M(G) has 2n+1 vertices:
    # 0..n-1 = original, n..2n-1 = shadow copies, 2n = apex connected to all shadow copies
    newE = list(E)
    for u, v in E:
        newE.append((u, n + v))
        newE.append((v, n + u))
    for u in range(n):
        newE.append((n + u, 2*n))
    return 2*n + 1, newE

def kneser_graph(m, r):
    verts = list(itertools.combinations(range(m), r))
    E = []
    for i in range(len(verts)):
        si = set(verts[i])
        for j in range(i+1, len(verts)):
            if not (si & set(verts[j])):
                E.append((i, j))
    return len(verts), E

def schrijver_graph(m, r):
    # Induced subgraph of KG(m, r) on 2-stable subsets (no adjacent elements mod m)
    verts = []
    for s in itertools.combinations(range(m), r):
        ok = True
        for i in range(r):
            if (s[(i+1)%r] - s[i]) % m == 1:
                ok = False; break
        if ok:
            verts.append(s)
    E = []
    for i in range(len(verts)):
        si = set(verts[i])
        for j in range(i+1, len(verts)):
            if not (si & set(verts[j])):
                E.append((i, j))
    return len(verts), E

def circulant_graph(n, jumps):
    E = set()
    for i in range(n):
        for d in jumps:
            j = (i + d) % n
            if i != j:
                E.add((min(i, j), max(i, j)))
    return n, sorted(E)

def embed_diam1_r4(n, edges, restarts=12, seed=0, dim=4):
    """
    Minimize E(X) = sum_{(i,j) in E} (||x_i - x_j||^2 - 1)^2
                  + sum_{(i,j) not in E} max(0, ||x_i - x_j||^2 - 1)^2
    over X in R^{n x dim} with analytical gradient via L-BFGS-B!
    """
    edge_mat = np.zeros((n, n), dtype=bool)
    for u, v in edges:
        edge_mat[u, v] = edge_mat[v, u] = True
    # Upper triangle masks
    iu, ju = np.triu_indices(n, k=1)
    is_edge = edge_mat[iu, ju]
    e_i, e_j = iu[is_edge], ju[is_edge]
    ne_i, ne_j = iu[~is_edge], ju[~is_edge]

    def loss_and_grad(flat):
        X = flat.reshape(n, dim)
        grad = np.zeros_like(X)
        # Edges: (d2 - 1)^2
        diff_e = X[e_i] - X[e_j]
        d2_e = np.sum(diff_e * diff_e, axis=1)
        err_e = d2_e - 1.0
        loss = float(np.sum(err_e * err_e))
        # d/dX[e_i] = 4 * err_e * diff_e
        w_e = (4.0 * err_e)[:, None] * diff_e
        np.add.at(grad, e_i, w_e)
        np.add.at(grad, e_j, -w_e)

        # Non-edges: max(0, d2 - 1)^2
        if len(ne_i) > 0:
            diff_ne = X[ne_i] - X[ne_j]
            d2_ne = np.sum(diff_ne * diff_ne, axis=1)
            viol = np.maximum(0.0, d2_ne - 1.0)
            loss += float(np.sum(viol * viol))
            mask = viol > 0
            if np.any(mask):
                w_ne = (4.0 * viol[mask])[:, None] * diff_ne[mask]
                np.add.at(grad, ne_i[mask], w_ne)
                np.add.at(grad, ne_j[mask], -w_ne)
        return loss, grad.ravel()

    rng = np.random.default_rng(seed)
    best_loss = float('inf')
    best_X = None
    for r in range(restarts):
        X0 = rng.normal(scale=0.5, size=(n, dim))
        # Center
        X0 -= X0.mean(axis=0)
        res = minimize(loss_and_grad, X0.ravel(), method='L-BFGS-B', jac=True,
                       options={'maxiter': 1500, 'ftol': 1e-18, 'gtol': 1e-12})
        if res.fun < best_loss:
            best_loss = float(res.fun)
            best_X = res.x.reshape(n, dim)
            if best_loss < 1e-12:
                break
    # Compute exact max edge error and max non-edge overshoot
    diff = best_X[:, None, :] - best_X[None, :, :]
    D = np.sqrt(np.sum(diff * diff, axis=-1))
    max_edge_err = float(np.max(np.abs(D[e_i, e_j] - 1.0))) if len(e_i) else 0.0
    max_ne_over = float(np.max(np.maximum(0.0, D[ne_i, ne_j] - 1.0))) if len(ne_i) else 0.0
    return best_loss, max_edge_err, max_ne_over, best_X

def main():
    print("=== POSITIVE CONTROLS FOR R^4 DIAMETER-1 GRAPH EMBEDDER ===")
    for name, (n, E) in [
        ("K_5 (chi=5, SHOULD EMBED)", complete_graph(5)),
        ("K_6 (chi=6, MUST FAIL)", complete_graph(6)),
        ("C_5 (chi=3, SHOULD EMBED)", cycle_graph(5)),
        ("Petersen KG(5,2) (chi=3, SHOULD EMBED)", kneser_graph(5, 2)),
    ]:
        loss, ee, neo, _ = embed_diam1_r4(n, E, restarts=8, seed=1)
        print(f"  {name:40s}: n={n:2d}, |E|={len(E):3d}, loss={loss:.3e}, edge_err={ee:.2e}, ne_over={neo:.2e}")

    print("\n=== TESTING 6-CHROMATIC K_6-FREE GRAPHS FOR DIAMETER-1 EMBEDDING IN R^4 ===")
    # Build graph battery!
    n_c5, E_c5 = cycle_graph(5)
    n_c7, E_c7 = cycle_graph(7)
    n_k1, E_k1 = complete_graph(1)
    n_k2, E_k2 = complete_graph(2)
    n_k3, E_k3 = complete_graph(3)
    n_mos, E_mos = moser_spindle()
    n_m4, E_m4 = mycielski(n_c5, E_c5)     # Grotzsch (11v, chi=4, triangle-free!)
    n_m5, E_m5 = mycielski(n_m4, E_m4)     # Mycielski M5 (23v, chi=5, triangle-free!)
    n_m6, E_m6 = mycielski(n_m5, E_m5)     # Mycielski M6 (47v, chi=6, triangle-free!)

    # Also M(M(K_3))? Wait: M(K_3)=C_5? No, M(K_2)=C_5 (5v, chi=3), M(C_5)=Grotzsch (11v, chi=4), etc.
    # Also M(K_4) (9v, chi=5, omega=4) -> join K_1 gives 10v, chi=6, omega=5!
    n_mk4, E_mk4 = mycielski(*complete_graph(4))
    # M(M(K_4)) (19v, chi=6, omega=4!)
    n_mmk4, E_mmk4 = mycielski(n_mk4, E_mk4)
    # M(Moser) (15v, chi=5, omega=3) -> join K_1 (16v, chi=6, omega=4!)
    n_mmos, E_mmos = mycielski(n_mos, E_mos)
    # M(M(Moser)) (31v, chi=6, omega=3!)
    n_mmmos, E_mmmos = mycielski(n_mmos, E_mmos)

    # Circulant graphs with chi=6:
    # C_11(1,2,3): alpha(C_11(1,2,3)) = floor(11/4) = 2 -> chi >= ceil(11/2) = 6!! (11v, omega=4!!)
    n_circ11, E_circ11 = circulant_graph(11, [1, 2, 3])
    # C_13(1,2,3,4): alpha = floor(13/5) = 2? No, {0,5,10} has 10-0=3 mod 13 (adjacent!) -> alpha=2 -> chi>=7!
    # C_16(1,2,4,7)? Let's check C_11(1,2,3) and C_11(1,2,4)!
    # Complement of C_11(1,2,3) = C_11(4,5) = 4-regular, omega(C_11(1,2,3)) = 4 (e.g. 0,1,2,3), chi=6!
    # Also C_13(1,2,3): alpha=3 (0,4,8), chi=5. C_13(1,2,4): check?
    # C_17(1,2,3,4): alpha = 3 (0,5,10 -> 10-0=7, 17-10=7 ok; 0,5,10,15 -> 15-0=2 adj), so chi = ceil(17/3) = 6!! (17v, omega=5)
    n_circ17, E_circ17 = circulant_graph(17, [1, 2, 3, 4])
    # Complement of C_7 + ...: C_7-bar has 7v, alpha=2, chi=4, omega=3 -> join K_2 gives 9v, chi=6, omega=5!
    # Complement of C_9 (9v, alpha=2, chi=5, omega=4) -> join K_1 gives 10v, chi=6, omega=5!
    n_c9bar, E_c9bar = circulant_graph(9, [2, 3, 4])
    # Complement of C_11 (11v, alpha=2, chi=6, omega=5!)
    n_c11bar, E_c11bar = circulant_graph(11, [2, 3, 4, 5])

    tests = [
        ("K_3 + C_5 (8v, chi=6, w=5)", join_graphs(n_k3, E_k3, n_c5, E_c5)),
        ("K_2 + Moser (9v, chi=6, w=5)", join_graphs(n_k2, E_k2, n_mos, E_mos)),
        ("C_5 + C_5 (10v, chi=6, w=4)", join_graphs(n_c5, E_c5, n_c5, E_c5)),
        ("K_1 + M(K_4) (10v, chi=6, w=5)", join_graphs(n_k1, E_k1, n_mk4, E_mk4)),
        ("K_1 + C_9-bar (10v, chi=6, w=5)", join_graphs(n_k1, E_k1, n_c9bar, E_c9bar)),
        ("C_11(1,2,3) (11v, chi=6, w=4)", (n_circ11, E_circ11)),
        ("C_11-bar (11v, chi=6, w=5)", (n_c11bar, E_c11bar)),
        ("C_5 + C_7 (12v, chi=6, w=4)", join_graphs(n_c5, E_c5, n_c7, E_c7)),
        ("K_2 + Grotzsch (13v, chi=6, w=4)", join_graphs(n_k2, E_k2, n_m4, E_m4)),
        ("C_7 + C_7 (14v, chi=6, w=4)", join_graphs(n_c7, E_c7, n_c7, E_c7)),
        ("K_1 + M(Moser) (16v, chi=6, w=4)", join_graphs(n_k1, E_k1, n_mmos, E_mmos)),
        ("C_17(1,2,3,4) (17v, chi=6, w=5)", (n_circ17, E_circ17)),
        ("M(M(K_4)) (19v, chi=6, w=4)", (n_mmk4, E_mmk4)),
        ("Schrijver SG(8,2) (20v, chi=6, w=4)", schrijver_graph(8, 2)),
        ("K_1 + Mycielski M_5 (24v, chi=6, w=3)", join_graphs(n_k1, E_k1, n_m5, E_m5)),
        ("Kneser KG(8,2) (28v, chi=6, w=4)", kneser_graph(8, 2)),
        ("M(M(Moser)) (31v, chi=6, w=3)", (n_mmmos, E_mmmos)),
        ("Mycielski M_6 (47v, chi=6, w=2!!)", (n_m6, E_m6)),
    ]

    for name, (n, E) in tests:
        restarts = 16 if n <= 20 else 8
        loss, ee, neo, X = embed_diam1_r4(n, E, restarts=restarts, seed=42)
        flag = "  <--- !!! BREAKTHROUGH CANDIDATE !!!" if loss < 1e-4 else ""
        print(f"  {name:38s}: n={n:2d}, |E|={len(E):3d}, loss={loss:.5e}, edge_err={ee:.2e}, ne_over={neo:.2e}{flag}")

if __name__ == "__main__":
    main()
