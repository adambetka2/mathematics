import itertools
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

def is_clutter(edges):
    s = [frozenset(e) for e in edges]
    for i in range(len(s)):
        for j in range(len(s)):
            if i != j and s[i].issubset(s[j]):
                return False
    return True

def clutter_minimal(sets):
    sets = sorted(set(frozenset(s) for s in sets), key=len)
    out = []
    for s in sets:
        if not any(t.issubset(s) for t in out):
            out.append(s)
    return out

def minor(edges, delete_set, contract_set):
    D = frozenset(delete_set)
    K = frozenset(contract_set)
    rem = [e - K for e in edges if not (e & D)]
    return clutter_minimal(rem)

def tau_star_and_tau(n, edges, w):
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
    res_lp = linprog(w, A_ub=-A, b_ub=-np.ones(m), bounds=(0, 1), method='highs')
    assert res_lp.success, res_lp.message
    tau_star = float(res_lp.fun)

    res_tau = milp(
        c=w,
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, lb=np.ones(m), ub=np.full(m, np.inf)),
    )
    assert res_tau.success
    tau_int = int(round(res_tau.fun))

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
    m = len(edges)
    if m == 0:
        return True
    A = np.zeros((m, n), dtype=np.float64)
    for r, e in enumerate(edges):
        for v in e:
            A[r, v] = 1.0
    rng = np.random.default_rng(seed)
    ws = [np.ones(n)] + [rng.uniform(0.5, 10.0, size=n) for _ in range(trials)]
    for w in ws:
        res = linprog(w, A_ub=-A, b_ub=-np.ones(m), bounds=(0, 1), method='highs')
        if not res.success:
            return False
        x = res.x
        if np.max(np.abs(x - np.round(x))) > 1e-6:
            return False
    return True

def has_packing_property_exact(n, edges):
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
        verts = sorted(set().union(*cur_edges))
        idx = {v: i for i, v in enumerate(verts)}
        remapped = [frozenset(idx[v] for v in e) for e in cur_edges]
        ts, ti, ni, _ = tau_star_and_tau(len(verts), remapped, np.ones(len(verts)))
        if ni < ti:
            return False, (cur_edges, ts, ti, ni)
        deg = {v: sum(1 for e in cur_edges if v in e) for v in verts}
        for v in verts:
            ed_del = [e for e in cur_edges if v not in e]
            ok, wit = rec(ed_del)
            if not ok:
                return False, wit
            ed_con = clutter_minimal([e - {v} for e in cur_edges])
            ok, wit = rec(ed_con)
            if not ok:
                return False, wit
        cache[key] = True
        return True, None

    return rec(edges)

def test_positive_controls():
    print("=== POSITIVE CONTROLS FOR CONFORTI-CORNUEJOLS (#275) ===")
    Q6 = [frozenset(e) for e in [(0,1,2), (0,3,4), (1,3,5), (2,4,5)]]
    ts, ti, ni, _ = tau_star_and_tau(6, Q6, [1]*6)
    ideal_q6 = check_ideal_quick(6, Q6)
    pack_q6, _ = has_packing_property_exact(6, Q6)
    print(f"Q_6: ideal={ideal_q6}, tau*={ts:.2f}, tau={ti}, nu={ni}, packing_prop={pack_q6}")
    assert ideal_q6 and ti == 2 and ni == 1 and not pack_q6

    C5 = [frozenset((i, (i+1)%5)) for i in range(5)]
    ts, ti, ni, _ = tau_star_and_tau(5, C5, [1]*5)
    ideal_c5 = check_ideal_quick(5, C5)
    pack_c5, _ = has_packing_property_exact(5, C5)
    print(f"C_5: ideal={ideal_c5}, tau*={ts:.2f}, tau={ti}, nu={ni}, packing_prop={pack_c5}")
    assert (not ideal_c5) and abs(ts - 2.5) < 1e-6 and ti == 3 and ni == 2 and not pack_c5

    K33 = [frozenset((i, 3+j)) for i in range(3) for j in range(3)]
    ideal_k33 = check_ideal_quick(6, K33)
    pack_k33, _ = has_packing_property_exact(6, K33)
    print(f"K_3,3: ideal={ideal_k33}, packing_prop={pack_k33}")
    assert ideal_k33 and pack_k33
    print("Positive controls PASSED!\n")

if __name__ == "__main__":
    test_positive_controls()
