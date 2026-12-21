"""
Conforti-Cornuejols Conjecture (#275) — Exact Verifier & Structured Hunter
Validates positive controls FIRST:
  - Q_6 (6 elements, 4 triples): ideal, non-MFMC, fails packing at w=(1,1,1,1,1,1).
  - C_5 (odd 5-cycle): non-ideal, fails packing.
  - K_4 edges (4 vertices, 6 edges): non-ideal? Wait: odd cycle -> non-ideal.
  - Bipartite graph K_{3,3} edges: MFMC (hence ideal + packing).

Then attacks:
  1. Rank-3 linear even-degree triple families (the 2026 itsdavis.com reduction!):
     Build linear 3-uniform hypergraphs on n = 11, 12, 13, 14, 15 vertices where every
     vertex has even degree >= 2 (with some >= 4), NO triangle, and check idealness,
     packing property, and MFMC at half-degrees w_v = deg(v)/2!
  2. Ideal minimally non-packing (MNP) clutters with tau >= 3 (or duplicates!) via
     extensions/substitutions of Q_6, Delta_3, b(Q_6), signed-graph odd circuits, etc.
"""
import itertools
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

def is_clutter(edges):
    """Verify no edge is a subset of another."""
    s = [frozenset(e) for e in edges]
    for i in range(len(s)):
        for j in range(len(s)):
            if i != j and s[i].issubset(s[j]):
                return False
    return True

def clutter_minimal(sets):
    """Return inclusion-minimal sets as sorted list of frozensets."""
    sets = sorted(set(frozenset(s) for s in sets), key=len)
    out = []
    for s in sets:
        if not any(t.issubset(s) for t in out):
            out.append(s)
    return out

def minor(edges, delete_set, contract_set):
    """
    Clutter minor C \ delete_set / contract_set:
    - delete_set: remove all edges intersecting delete_set.
    - contract_set: remove elements of contract_set from remaining edges, then take inclusion-minimal.
    """
    D = frozenset(delete_set)
    K = frozenset(contract_set)
    rem = [e - K for e in edges if not (e & D)]
    return clutter_minimal(rem)

def tau_star_and_tau(n, edges, w):
    """
    Compute fractional covering number tau*_w and integral covering number tau_w,
    plus fractional optimal x* and integral optimal packing nu_w.
    min w^T x s.t. A x >= 1, x >= 0 (and x binary for tau_w).
    max 1^T y s.t. A^T y <= w, y >= 0 integer (for nu_w).
    """
    if not edges:
        return 0.0, 0, 0, np.zeros(n)
    if any(len(e) == 0 for e in edges):
        return float('inf'), float('inf'), float('inf'), None
    m = len(edges)
    A = np.zeros((m, n), dtype=np.float64)
    for r, e in enumerate(edges):
        for v in e:
            A[r, v] = 1.0
    w = np.asarray(w, dtype=np.float64)
    # LP: min w^T x s.t. -A x <= -1, 0 <= x <= 1
    res_lp = linprog(w, A_ub=-A, b_ub=-np.ones(m), bounds=(0, 1), method='highs')
    assert res_lp.success, res_lp.message
    tau_star = float(res_lp.fun)

    # Integral tau_w: min w^T x s.t. A x >= 1, x in {0,1}
    res_tau = milp(
        c=w,
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, lb=np.ones(m), ub=np.full(m, np.inf)),
    )
    assert res_tau.success
    tau_int = int(round(res_tau.fun))

    # Integral nu_w: max 1^T y s.t. A^T y <= w, y >= 0 integer
    res_nu = milp(
        c=-np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(0, np.inf),
        constraints=LinearConstraint(A.T, lb=np.full(n, -np.inf), ub=w),
    )
    assert res_nu.success
    nu_int = int(round(-res_nu.fun))
    return tau_star, tau_int, nu_int, res_lp.x

def check_ideal_quick(n, edges, trials=40, seed=0):
    """
    Quick randomized idealness filter: test if min w^T x over {Ax >= 1, x >= 0}
    has an integral optimum for random positive cost vectors w (and all {0,1}-minor weights).
    Returns False if a fractional extreme point is immediately found.
    """
    m = len(edges)
    if m == 0:
        return True
    A = np.zeros((m, n), dtype=np.float64)
    for r, e in enumerate(edges):
        for v in e:
            A[r, v] = 1.0
    rng = np.random.default_rng(seed)
    # Test all-ones and random generic costs
    ws = [np.ones(n)] + [rng.uniform(0.5, 10.0, size=n) for _ in range(trials)]
    for w in ws:
        res = linprog(w, A_ub=-A, b_ub=-np.ones(m), bounds=(0, 1), method='highs')
        if not res.success:
            return False
        x = res.x
        # For generic w, unique optimal vertex; check integrality
        if np.max(np.abs(x - np.round(x))) > 1e-6:
            return False
    return True

def has_packing_property_exact(n, edges):
    """
    Exact check of packing property across ALL minors!
    Wait: a clutter has the packing property iff for all w in {0, 1, infty}^n, nu_w = tau_w!
    Equivalently, for every pair of disjoint subsets (D, K) of [n], minor(C, D, K) satisfies nu = tau.
    With pruning: if we test minors recursively (branching on delete/contract/keep),
    we can fail fast as soon as ANY minor has nu < tau (or tau* < tau)!
    Wait: for n <= 13, 3^n can be up to 1.6M, so we prune aggressively:
    - If an element v is not in any edge of current clutter, skip branching on v!
    - If current clutter is empty or has a size-1 edge (after contraction), simplify!
    - First check if current clutter has tau* < tau (fast LP) or nu < tau (MILP)!
    """
    edges = clutter_minimal(edges)
    cache = {}
    def rec(cur_edges):
        if not cur_edges:
            return True, None
        if any(len(e) == 0 for e in cur_edges):
            return True, None
        key = frozenset(cur_edges)
        if key in cache:
            return True, None
        # Active elements
        verts = sorted(set().union(*cur_edges))
        # Simplify size-1 edges: any {v} MUST be in every cover, and can be packed once
        # Wait: if {v} is an edge, deleting v gives a minor without {v}, contracting v gives empty edge!
        # Let's check nu == tau on cur_edges directly first:
        idx = {v: i for i, v in enumerate(verts)}
        remapped = [frozenset(idx[v] for v in e) for e in cur_edges]
        ts, ti, ni, _ = tau_star_and_tau(len(verts), remapped, np.ones(len(verts)))
        if ni < ti:
            return False, (cur_edges, ts, ti, ni)
        # Branch on one vertex v (e.g., highest degree)
        deg = {v: sum(1 for e in cur_edges if v in e) for v in verts}
        # Only need to check all minors; recurse on EVERY vertex?
        # Careful: we only need to ensure every minor is visited!
        # Standard recursion on ordered verts: for first vertex v, branches are:
        #   1) keep v (must still consider branching on remaining verts) -> handled by passing next_idx!
        # Better: loop over each v in verts to test cur \ v and cur / v, memoized by key!
        for v in verts:
            # Delete v
            ed_del = [e for e in cur_edges if v not in e]
            ok, wit = rec(ed_del)
            if not ok:
                return False, wit
            # Contract v
            ed_con = clutter_minimal([e - {v} for e in cur_edges])
            ok, wit = rec(ed_con)
            if not ok:
                return False, wit
        cache[key] = True
        return True, None

    return rec(edges)

def test_positive_controls():
    print("=== POSITIVE CONTROLS FOR CONFORTI-CORNUEJOLS (#275) ===")
    # 1. Q_6: 4 triangles of K_4 on 6 edges
    Q6 = [frozenset(e) for e in [(0,1,2), (0,3,4), (1,3,5), (2,4,5)]]
    ts, ti, ni, _ = tau_star_and_tau(6, Q6, [1]*6)
    ideal_q6 = check_ideal_quick(6, Q6)
    pack_q6, _ = has_packing_property_exact(6, Q6)
    print(f"Q_6: ideal={ideal_q6}, tau*={ts:.2f}, tau={ti}, nu={ni}, packing_prop={pack_q6}")
    assert ideal_q6 and ti == 2 and ni == 1 and not pack_q6

    # 2. C_5 (5-cycle): non-ideal, fails packing
    C5 = [frozenset((i, (i+1)%5)) for i in range(5)]
    ts, ti, ni, _ = tau_star_and_tau(5, C5, [1]*5)
    ideal_c5 = check_ideal_quick(5, C5)
    pack_c5, _ = has_packing_property_exact(5, C5)
    print(f"C_5: ideal={ideal_c5}, tau*={ts:.2f}, tau={ti}, nu={ni}, packing_prop={pack_c5}")
    assert (not ideal_c5) and abs(ts - 2.5) < 1e-6 and ti == 3 and ni == 2 and not pack_c5

    # 3. K_{3,3} edges (6 vertices): bipartite -> MFMC -> ideal + packing!
    K33 = [frozenset((i, 3+j)) for i in range(3) for j in range(3)]
    ideal_k33 = check_ideal_quick(6, K33)
    pack_k33, _ = has_packing_property_exact(6, K33)
    print(f"K_3,3: ideal={ideal_k33}, packing_prop={pack_k33}")
    assert ideal_k33 and pack_k33
    print("Positive controls PASSED!\n")

if __name__ == "__main__":
    test_positive_controls()
