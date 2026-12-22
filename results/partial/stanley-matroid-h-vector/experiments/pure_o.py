#!/usr/bin/env python3
import itertools
import time
import z3


def gen_monomials_by_deg(n_vars, max_deg):
    by_deg = [[] for _ in range(max_deg + 1)]
    def rec(var, rem_deg, cur):
        if var == n_vars - 1:
            by_deg[sum(cur) + rem_deg].append(tuple(cur + [rem_deg]))
            return
        for e in range(rem_deg + 1):
            rec(var + 1, rem_deg - e, cur + [e])
    for d in range(max_deg + 1):
        rec(0, d, [])
    return by_deg


def is_pure_o_sequence_z3(h, timeout_ms=5000):
    r = len(h) - 1
    if h[0] != 1:
        return (False, None)
    v = h[1]
    if v == 0:
        return (all(x == 0 for x in h[1:]), [])
    if h[r] <= 0:
        return (False, None)
    if v > r * h[r]:
        return (False, None)
    for i in range(r // 2 + 1):
        if h[i] > h[r - i]:
            return (False, None)
        if i > 0 and h[i] < h[i - 1]:
            return (False, None)

    from math import comb
    total_mons = comb(v + r, r)
    if total_mons > 3500:
        return (None, f"too_large({total_mons})")

    by_deg = gen_monomials_by_deg(v, r)
    s = z3.Solver()
    s.set("timeout", timeout_ms)

    bvars = {}
    for d in range(1, r + 1):
        for m in by_deg[d]:
            bvars[m] = z3.Bool(f"m_{d}_{m}")

    for m in by_deg[1]:
        s.add(bvars[m])

    for d in range(1, r):
        for m in by_deg[d]:
            parents = []
            for i in range(v):
                pm = list(m)
                pm[i] += 1
                parents.append(bvars[tuple(pm)])
            s.add(bvars[m] == z3.Or(parents))

    for d in range(2, r + 1):
        lits = [bvars[m] for m in by_deg[d]]
        s.add(z3.PbEq([(lit, 1) for lit in lits], int(h[d])))

    deg_r_counts = []
    for i in range(v):
        cnt = z3.Sum([z3.If(bvars[m], 1, 0) for m in by_deg[r] if m[i] > 0])
        deg_r_counts.append(cnt)
    for i in range(v - 1):
        s.add(deg_r_counts[i] >= deg_r_counts[i + 1])

    res = s.check()
    if res == z3.sat:
        mod = s.model()
        witness = [m for m in by_deg[r] if z3.is_true(mod[bvars[m]])]
        cur = set(witness)
        for d in range(r, 0, -1):
            assert len(cur) == h[d], f"Witness mismatch at deg {d}: {len(cur)} != {h[d]}"
            nxt = set()
            for m in cur:
                for i in range(v):
                    if m[i] > 0:
                        mm = list(m)
                        mm[i] -= 1
                        nxt.add(tuple(mm))
            cur = nxt
        assert len(cur) == 1
        return (True, witness)
    elif res == z3.unsat:
        return (False, None)
    else:
        return (None, "timeout")


def macaulay_bound(h_d, d):
    if h_d == 0:
        return 0
    from math import comb
    rem = h_d
    res = 0
    for k in range(d, 0, -1):
        a = k
        while comb(a + 1, k) <= rem:
            a += 1
        if comb(a, k) <= rem:
            rem -= comb(a, k)
            res += comb(a + 1, k + 1)
        if rem == 0:
            break
    return res


def is_o_sequence(h):
    if h[0] != 1:
        return False
    for d in range(1, len(h) - 1):
        if h[d + 1] > macaulay_bound(h[d], d):
            return False
    return True


def is_log_concave(h):
    for i in range(1, len(h) - 1):
        if h[i] * h[i] < h[i - 1] * h[i + 1]:
            return False
    return True


def is_flawless(h):
    r = len(h) - 1
    for i in range(r // 2 + 1):
        if h[i] > h[r - i]:
            return False
        if i > 0 and h[i] < h[i - 1]:
            return False
    return True


def run_positive_controls():
    print("=== PURE O-SEQUENCE CHECKER POSITIVE CONTROLS ===")
    pure_cases = [
        (1, 3, 4, 2),
        (1, 3, 6, 4),
        (1, 4, 10, 13),
        (1, 3, 6, 10, 15, 21, 28),
    ]
    for h in pure_cases:
        ok, wit = is_pure_o_sequence_z3(h)
        print(f"  {h}: pure={ok} (witness len={len(wit) if wit is not None else None})")
        assert ok is True, f"Expected PURE for {h}"

    nonpure_cases = [
        (1, 3, 5, 2),
        (1, 4, 7, 3),
        (1, 3, 5, 6, 3),
    ]
    for h in nonpure_cases:
        ok, wit = is_pure_o_sequence_z3(h)
        print(f"  {h}: O-seq={is_o_sequence(h)}, log-conc={is_log_concave(h)}, flawless={is_flawless(h)}, pure={ok}")

    print("\nScanning for NON-pure log-concave flawless O-sequences of rank 6 (v=3, h_6 in 2..6):")
    found = []
    for h6 in range(2, 6):
        for h5 in range(3, min(3 * h6, 15) + 1):
            for h2 in range(3, 7):
                for h3 in range(h2, min(macaulay_bound(h2, 2), 10) + 1):
                    for h4 in range(h2, min(macaulay_bound(h3, 3), 12) + 1):
                        h = (1, 3, h2, h3, h4, h5, h6)
                        if not (is_flawless(h) and is_log_concave(h) and is_o_sequence(h)):
                            continue
                        if h5 > 2 * h6 or h4 > 3 * h6:
                            ok, _ = is_pure_o_sequence_z3(h, timeout_ms=1000)
                            if ok is False:
                                found.append(h)
                                if len(found) <= 15:
                                    print(f"  NON-PURE LC-flawless rank-6 O-seq: {h}")
    print(f"Total found in this slice: {len(found)}")
    print("POSITIVE CONTROLS PASSED!\n")


if __name__ == "__main__":
    run_positive_controls()
