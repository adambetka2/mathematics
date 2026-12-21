import time
from itertools import combinations, permutations
from z3 import *

def solve_thrackle_jordan4(name, n_verts, edges, fix_c6=None, check_core=False):
    """
    Exact Z3 encoding of spherical thrackle drawings using:
      1. Strict linear order of crossings along every oriented edge e: before(e, f, g)
      2. Crossing sign s(e, f) in {+1, -1} (True = +1, False = -1) for non-adj pairs
      3. Cyclic rotation at every vertex v of degree >= 3
      4. EXACT 3-edge Jordan Curve Alternation Law for ALL 3-edge loops J(e,f,g)
         and ALL 4th edges h (Wait: also 3-edge loops with 1, 2, or 3 crossings!):
         - Case A (3 mutually non-adjacent edges {e,f,g}):
           The 3 crossings x_ef, x_fg, x_ge bound a topological triangle Delta(e,f,g).
           Orienting Delta cyclicly as e -> f -> g -> e:
             * dir_e = +1 if x_ge <_e x_ef else -1
             * dir_f = +1 if x_ef <_f x_fg else -1
             * dir_g = +1 if x_fg <_g x_ge else -1
           Wait: at crossing x_ef, the outgoing ray along f (in direction dir_f) is to the
           LEFT or RIGHT of the incoming ray along e (in direction dir_e)!
           WAIT: For a simple closed curve Delta on S^2, the 3 interior turns at x_ef, x_fg, x_ge
           must ALL turn the SAME way? NO! At x_ef, the curve enters along dir_e of e and
           leaves along dir_f of f; the interior of Delta (the side on the LEFT of the oriented
           cycle e->f->g->e) has the property that ANY 4th curve h crossing Delta's boundary
           at points p_1 <_h p_2 (<_h p_3) MUST alternate left-to-right vs right-to-left!!
           Wait: crossing oriented segment (e, dir_e) along oriented h has sign:
             sigma(h, (e, dir_e)) = dir_e * s(e, h)!
           (Verify: if dir_e = +1, crossing from R to L of +e is s(e,h); if dir_e = -1,
            it's negated! And note: s(e, h) = -s(h, e)!)
           AND WHEN DOES h CROSS THE SEGMENT OF e BETWEEN x_ge AND x_ef?!
             Precisely when x_h lies BETWEEN x_ge and x_ef along e!
             i.e., (x_ge <_e x_h <_e x_ef) OR (x_ef <_e x_h <_e x_ge)!
           HOLD ON! Check if h shares a vertex with e, f, or g:
             If h is disjoint from {e, f, g}:
               Let b_e = (h crosses seg_e), b_f = (h crosses seg_f), b_g = (h crosses seg_g).
               Let sig_e = dir_e * s(e, h), sig_f = dir_f * s(f, h), sig_g = dir_g * s(g, h).
               If h crosses BOTH seg_e and seg_f, and NOT seg_g (or seg_g is NOT between e and f along h):
                 Wait: along h, sort the crossed segments among {e, f, g}!
                 - If 2 segments {u, v} are crossed (the 3rd w is NOT): sig_u MUST EQUAL -sig_v!
                 - If all 3 segments {u, v, w} are crossed in order u <_h v <_h w:
                   sig_u == -sig_v AND sig_v == -sig_w (hence sig_u == sig_w == -sig_v)!!
             WAIT A SECOND!! WHAT ABOUT THE VERTEX-SHARING CASE (Case B: e,f share v, g crosses both e,f)?
               Let e = (v, u1), f = (v, u2) (oriented away from v by eps_e, eps_f in {+1,-1}).
               The triangle Delta(e, f, g) goes:
                 v --(along e)--> x_eg --(along g)--> x_fg --(back along f)--> v!
               So:
                 - seg_e is the subsegment of e between v and x_eg! (h crosses seg_e iff x_eh <_e x_eg in direction away from v!)
                 - seg_f is the subsegment of f between v and x_fg! (h crosses seg_f iff x_fh <_f x_fg in direction away from v!)
                 - seg_g is the subsegment of g between x_eg and x_fg! (h crosses seg_g iff x_gh is between x_eg and x_fg along g!)
               Orienting Delta as (+from_v on e) -> (dir_g on g) -> (-from_v on f):
                 For EVERY 4th edge h disjoint from {e, f, g} (Wait: even if h touches u1, u2, or g's endpoints, as long as h doesn't touch v!):
                 EXACT SAME ALTERNATING SIGN LAW on {seg_e, seg_f, seg_g}!!
             AND WHAT ABOUT CASE C (P_4 = (e, f, g): e=(v0,v1), f=(v1,v2), g=(v2,v3), e crosses g at x_eg)?
               The loop J(e, f, g) goes:
                 x_eg --(along e to v1)--> v1 --(ALL of f)--> v2 --(along g from v2 to x_eg)--> x_eg!
               For EVERY 4th edge h disjoint from {e, f, g}:
                 - h ALWAYS crosses seg_f (ALL of f)!
                 - h crosses seg_e iff x_eh is between x_eg and v1!
                 - h crosses seg_g iff x_gh is between v2 and x_eg!
               EXACT SAME ALTERNATING SIGN LAW on {seg_e, seg_f, seg_g}!!
             AND WHAT ABOUT TWO EDGES AT A VERTEX (Wait: if h ALSO shares vertex v with e, f in Case B)?
               At vertex v, if h leaves v into the INTERIOR vs EXTERIOR of the angle (e, f) at v,
               the first crossing of h with J(e,f,g) has forced sign!
             AND WHAT ABOUT THE TRIANGLE ORIENTATION CONSISTENCY AT THE 3 CROSSINGS OF CASE A?
               Wait: in Case A, does the loop e->f->g->e have consistent interior side at its 3 corners?!
               YES!! Wait: at corner x_ef, entering along dir_e and leaving along dir_f:
               the sign of the turn is dir_e * dir_f * s(e, f)!!
               Wait: can a spherical triangle have 2 left turns and 1 right turn?
               NO!! A simple closed curve on S^2 made of 3 smooth arcs with transverse crossings
               at its 3 vertices MUST make ALL 3 TURNS THE SAME WAY (all LEFT or all RIGHT) —
               Wait: check that!! Imagine 3 arcs forming a triangle on S^2:
               At corner x_ef, e crosses f transversely! The arc of e goes INTO x_ef and CONTINUES
               straight through x_ef; the arc of f starts at x_ef turning LEFT (into the interior
               of the triangle) or RIGHT? Wait: the OTHER continuation of e leaves the triangle!
               At a transverse crossing of two curves, going along e to x_ef and turning onto f:
               can you go left at x_ef, left at x_fg, and RIGHT at x_ge?!
               YES!! Draw a non-convex topological triangle (like a crescent/boomerang made of 3 curved arcs):
               at 2 corners the continuation of the boundary goes OUTSIDE the triangle (convex corner, turn LEFT),
               and at the 3rd corner the continuation can go INSIDE the triangle (reflex corner, turn RIGHT)!!
               SO DO *NOT* ASSUME ALL 3 TURNS ARE EQUAL!
               HOWEVER, the **ALTERNATING-SIGN LAW** along ANY 4th curve h crossing J is **100% UNIVERSALLY TRUE**
               for ALL simple closed Jordan curves J on S^2 (convex OR non-convex!!), because
               the LEFT side of an oriented Jordan curve J is ALWAYS globally one of the two components of S^2 \ J!!
               WAIT A SECOND!! DOUBLE CHECK THAT!!
               In Case A, orient J cyclically: (e, dir_e) -> (f, dir_f) -> (g, dir_g) -> (e, dir_e).
               Is the "LEFT side of J" globally well-defined along all 3 arcs with orientations (dir_e, dir_f, dir_g)?!
               **YES!!** Because at every corner, we travel smoothly along the oriented curve J:
               as you walk forward along J, your LEFT hand ALWAYS stays in the SAME connected component of S^2 \ J,
               REGARDLESS of whether you turn left or right at a corner!!
               Wait: verify the sign of h crossing J from RIGHT-of-J to LEFT-of-J!
               Let s(a, b) = +1 iff oriented b crosses oriented a from RIGHT-of-a to LEFT-of-a!
               Then s(b, a) = -s(a, b)! (Check: a = East, b = North: b goes South->North, from Right-of-East to Left-of-East, so s(E, N) = +1; a goes West->East, from Left-of-North to Right-of-North, so s(N, E) = -1! EXACT!)
               Now if arc a of J is traversed in direction dir_a in {+1, -1}:
               crossing (a, dir_a) from Right-of-J to Left-of-J along oriented h has sign:
                 sig(h, (a, dir_a)) = dir_a * s(a, h)!!
               (Check: if dir_a = -1, a is reversed to West; Right-of-West is North, Left-of-West is South;
                North goes South->North, from Left-of-West to Right-of-West, sign = -1 = (-1)*(+1)! EXACT!!)
               AND THEREFORE, for EVERY simple closed oriented Jordan curve J = (a, dir_a) -> (b, dir_b) -> (c, dir_c)
               and EVERY 4th oriented edge h disjoint from the vertices of J:
               Along h, the signs sig(h, arc) at the crossed arcs MUST STRICTLY ALTERNATE!
               AND EVEN BETTER: if we also introduce vertex-side variables `side[J, w]`? No, the alternating sign
               law ALREADY forces all 2-crossing and 3-crossing sign constraints — AND for a closed cycle of h's,
               `side[J, u] XOR side[J, v] == parity of crossings` gives the 0/1/2/3 parity constraint too!
    """
    t0 = time.time()
    m = len(edges)
    adj = [[False]*m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i == j or (set(edges[i]) & set(edges[j])):
                adj[i][j] = True
    non_adj = [[j for j in range(m) if not adj[i][j]] for i in range(m)]

    s = Solver()
    # 1. Crossing signs: S[(i, j)] = True means s(i, j) = +1, for i < j non-adjacent
    S = {}
    for i in range(m):
        for j in range(i+1, m):
            if not adj[i][j]:
                S[(i, j)] = Bool(f"s_{i}_{j}")
    def sign_bool(a, b):
        # Returns Bool formula for s(a, b) == +1
        return S[(a, b)] if a < b else Not(S[(b, a)])

    # 2. Linear order along each edge e: B[(e, f, g)] = True means f <_e g (for f < g in non_adj[e])
    B = {}
    for e in range(m):
        na = non_adj[e]
        for idx1 in range(len(na)):
            for idx2 in range(idx1+1, len(na)):
                f, g = na[idx1], na[idx2]
                B[(e, f, g)] = Bool(f"b_{e}_{f}_{g}")
    def bef(e, f, g):
        return B[(e, f, g)] if f < g else Not(B[(e, g, f)])

    # Transitivity of linear order along each edge e
    for e in range(m):
        na = non_adj[e]
        for f, g, h in combinations(na, 3):
            bfg, bgh, bfh = bef(e, f, g), bef(e, g, h), bef(e, f, h)
            # No 3-cycles: not(f<g & g<h & h<f) and not(f>g & g>h & h>f)
            s.add(Or(Not(bfg), Not(bgh), bfh))
            s.add(Or(bfg, bgh, Not(bfh)))

    def between(e, x, a, b):
        # True iff crossing x lies strictly between a and b along edge e
        return bef(e, a, x) == bef(e, x, b)

    # Helper to add the 3-arc Jordan alternation law for an oriented 3-arc loop:
    # arcs = [(e1, cr1_func, dir1_bool), (e2, cr2_func, dir2_bool), (e3, cr3_func, dir3_bool)]
    # where for a 4th edge h (disjoint from the 3 edges' vertices):
    #   c1, c2, c3 are Bools: does h cross seg 1, 2, 3?
    #   sg1, sg2, sg3 are Bools: sign of h crossing oriented seg 1, 2, 3 (+1 = True)
    # Note: sg_k = (dir_k == sign_bool(e_k, h))! (Check: True==True -> +1, False==False -> +1, diff -> -1!)
    def add_alternation(h, e1, c1, d1, e2, c2, d2, e3, c3, d3):
        sg1 = (d1 == sign_bool(e1, h))
        sg2 = (d2 == sign_bool(e2, h))
        sg3 = (d3 == sign_bool(e3, h))
        # Case 2 crossings:
        # c1 & c2 & !c3 => sg1 != sg2
        s.add(Implies(And(c1, c2, Not(c3)), sg1 != sg2))
        s.add(Implies(And(c1, c3, Not(c2)), sg1 != sg3))
        s.add(Implies(And(c2, c3, Not(c1)), sg2 != sg3))
        # Case 3 crossings: middle crossing along h has opposite sign to the other two!
        b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
        # e1 middle: (e2 < e1 < e3) or (e3 < e1 < e2) <=> b12 != b13? Wait:
        # e2 < e1 <=> !b12; e1 < e3 <=> b13; so e1 between e2,e3 <=> (!b12 == b13) <=> (b12 != b13)!
        mid1 = (b12 != b13)
        mid2 = (b12 == b23)
        mid3 = (b13 != b23)
        all3 = And(c1, c2, c3)
        s.add(Implies(And(all3, mid1), And(sg1 != sg2, sg1 != sg3)))
        s.add(Implies(And(all3, mid2), And(sg2 != sg1, sg2 != sg3)))
        s.add(Implies(And(all3, mid3), And(sg3 != sg1, sg3 != sg2)))

    # Also enforce GLOBAL VERTEX SIDE PARITY for EVERY 3-edge Jordan curve J!
    # Wait: if we have vertex-side bits for each J, then even 0/1-crossing edges along a cycle are checked!
    # Let's add side bits for Case B (2 adj + 1 cross) and Case C (P_4) and Case A (3 mutual cross)!
    j_id = 0
    def add_jordan_curve(verts_on_J, arcs):
        # arcs = list of 3 tuples (e_k, dir_k_bool, cross_cond_fn(h))
        nonlocal j_id
        jid = j_id; j_id += 1
        (e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3) = arcs
        side = {}
        for v in range(n_verts):
            if v not in verts_on_J:
                side[v] = Bool(f"sd_{jid}_{v}")
        # For every 4th edge h not sharing any vertex with J (Wait: even if h doesn't touch verts_on_J
        # and h is non-adjacent to e1,e2,e3!):
        for h in range(m):
            if h in (e1, e2, e3): continue
            u, v = edges[h]
            if adj[h][e1] or adj[h][e2] or adj[h][e3]: continue
            c1 = cf1(h); c2 = cf2(h); c3 = cf3(h)
            add_alternation(h, e1, c1, d1, e2, c2, d2, e3, c3, d3)
            # Side parity: side[u] != side[v] <=> Xor(c1, Xor(c2, c3))
            # AND EVEN BETTER: if ONLY 1 crossing (say c1), we know WHICH side is Left (+1) and which is Right (-1)!
            # Let side[w] == True mean w is on the LEFT of J!
            # Then crossing from u to v with sign +1 (Right->Left) means side[u]==False, side[v]==True!!
            # WHOA!! CHECK THAT!!
            # Wait: at ANY crossing of h=(u->v) with J:
            #   - If 0 crossings: side[u] == side[v]
            #   - If 1 crossing (say c1): side[u] == Not(sg1) AND side[v] == sg1 !!
            #   - If 2 crossings (say c1, c2 with e1 <_h e2): side[u] == Not(sg1), side[v] == sg2 (= Not(sg1)), so side[u] == side[v] AND sg1 != sg2!
            #   - If 3 crossings (first f_first, last f_last): side[u] == Not(sg_first), side[v] == sg_last (= sg_first)!
            # OH!! MY!! GOD!! THAT UNIFIES SIDE-PARITY AND SIGN-ALTERNATION INTO ONE ULTRA-STRONG EXACT AXIOM!!
            sg1 = (d1 == sign_bool(e1, h))
            sg2 = (d2 == sign_bool(e2, h))
            sg3 = (d3 == sign_bool(e3, h))
            su, sv = side[u], side[v]
            # 0 crossings:
            s.add(Implies(And(Not(c1), Not(c2), Not(c3)), su == sv))
            # 1 crossing:
            s.add(Implies(And(c1, Not(c2), Not(c3)), And(su == Not(sg1), sv == sg1)))
            s.add(Implies(And(c2, Not(c1), Not(c3)), And(su == Not(sg2), sv == sg2)))
            s.add(Implies(And(c3, Not(c1), Not(c2)), And(su == Not(sg3), sv == sg3)))
            # 2 crossings: first crossed determines su (and sv == su)!
            s.add(Implies(And(c1, c2, Not(c3)), And(su == sv, If(bef(h, e1, e2), su == Not(sg1), su == Not(sg2)))))
            s.add(Implies(And(c1, c3, Not(c2)), And(su == sv, If(bef(h, e1, e3), su == Not(sg1), su == Not(sg3)))))
            s.add(Implies(And(c2, c3, Not(c1)), And(su == sv, If(bef(h, e2, e3), su == Not(sg2), su == Not(sg3)))))
            # 3 crossings: first crossed determines su, and sv == Not(su)!
            b12 = bef(h, e1, e2); b23 = bef(h, e2, e3); b13 = bef(h, e1, e3)
            first1 = And(b12, b13)
            first2 = And(Not(b12), b23)
            first3 = And(Not(b13), Not(b23))
            s.add(Implies(And(c1, c2, c3, first1), And(su == Not(sg1), sv == sg1)))
            s.add(Implies(And(c1, c2, c3, first2), And(su == Not(sg2), sv == sg2)))
            s.add(Implies(And(c1, c2, c3, first3), And(su == Not(sg3), sv == sg3)))

    # Enumerate ALL 3-edge Jordan curves J:
    cnt_A = cnt_B = cnt_C = 0
    # Case A: 3 mutually non-adjacent edges
    for e1, e2, e3 in combinations(range(m), 3):
        if not adj[e1][e2] and not adj[e2][e3] and not adj[e1][e3]:
            cnt_A += 1
            # Cycle e1 -> e2 -> e3 -> e1:
            # along e1: from x(e1,e3) to x(e1,e2) => dir1 is bef(e1, e3, e2)
            # along e2: from x(e2,e1) to x(e2,e3) => dir2 is bef(e2, e1, e3)
            # along e3: from x(e3,e2) to x(e3,e1) => dir3 is bef(e3, e2, e1)
            d1 = bef(e1, e3, e2)
            d2 = bef(e2, e1, e3)
            d3 = bef(e3, e2, e1)
            add_jordan_curve(set(), [
                (e1, d1, lambda h, e1=e1, e2=e2, e3=e3: between(e1, h, e3, e2)),
                (e2, d2, lambda h, e1=e1, e2=e2, e3=e3: between(e2, h, e1, e3)),
                (e3, d3, lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e2, e1)),
            ])
    # Case B: e1, e2 share vertex v, e3 crosses both e1 and e2
    for e1, e2 in combinations(range(m), 2):
        common = set(edges[e1]) & set(edges[e2])
        if len(common) != 1: continue
        v = next(iter(common))
        # e1 oriented away from v? True if edges[e1][0] == v, else False
        away1 = (edges[e1][0] == v)
        away2 = (edges[e2][0] == v)
        for e3 in range(m):
            if adj[e3][e1] or adj[e3][e2]: continue
            cnt_B += 1
            # Cycle: v --(e1, away1)--> x(e1,e3) --(e3, bef(e3,e1,e2))--> x(e2,e3) --(e2, !away2)--> v
            d1 = BoolVal(away1)
            d3 = bef(e3, e1, e2)
            d2 = BoolVal(not away2)
            # h crosses seg_e1 (between v and e3) iff (h < e3 if away1 else e3 < h)
            cf1 = (lambda h, e1=e1, e3=e3, a1=away1: bef(e1, h, e3) if a1 else bef(e1, e3, h))
            cf2 = (lambda h, e2=e2, e3=e3, a2=away2: bef(e2, h, e3) if a2 else bef(e2, e3, h))
            cf3 = (lambda h, e1=e1, e2=e2, e3=e3: between(e3, h, e1, e2))
            add_jordan_curve({v}, [(e1, d1, cf1), (e3, d3, cf3), (e2, d2, cf2)])

    # Case C: P_4 = (e1, e2, e3) where e1=(v0,v1), e2=(v1,v2), e3=(v2,v3), e1 & e3 non-adj
    for e2 in range(m):
        v1, v2 = edges[e2]
        inc1 = [e for e in range(m) if e != e2 and v1 in edges[e]]
        inc2 = [e for e in range(m) if e != e2 and v2 in edges[e]]
        for e1 in inc1:
            for e3 in inc2:
                if adj[e1][e3]: continue
                cnt_C += 1
                # Cycle: x(e1,e3) --(e1 to v1)--> v1 --(e2 to v2)--> v2 --(e3 to x(e1,e3))--> x(e1,e3)
                to_v1 = (edges[e1][1] == v1)   # +1 if edges[e1] ends at v1
                from_v2 = (edges[e3][0] == v2) # +1 if edges[e3] starts at v2
                d1 = BoolVal(to_v1)
                d2 = BoolVal(True) # edges[e2] = (v1, v2)
                d3 = BoolVal(from_v2)
                # seg_e1 is between x(e1,e3) and v1: if to_v1 (+1 goes toward v1), then h between e3 and v1 means e3 < h!
                cf1 = (lambda h, e1=e1, e3=e3, tv1=to_v1: bef(e1, e3, h) if tv1 else bef(e1, h, e3))
                cf2 = (lambda h: BoolVal(True))
                cf3 = (lambda h, e1=e1, e3=e3, fv2=from_v2: bef(e3, h, e1) if fv2 else bef(e3, e1, h))
                add_jordan_curve({v1, v2}, [(e1, d1, cf1), (e2, d2, cf2), (e3, d3, cf3)])

    # Symmetry breaking: fix sign of first non-adj pair to True
    if S:
        first_pair = next(iter(S))
        s.add(S[first_pair] == True)

    res = s.check()
    print(f"{name:14s} (V={n_verts:2d}, E={m:2d}, J={cnt_A}+{cnt_B}+{cnt_C}={j_id:4d}): {str(res):6s} in {time.time()-t0:.2f}s")
    return res, s

# Positive & Negative Controls!
# 1. C_4 (UNSAT!)
solve_thrackle_jordan4("C_4", 4, [(0,1),(1,2),(2,3),(3,0)])
# 2. C_5 (SAT!)
solve_thrackle_jordan4("C_5", 5, [(0,1),(1,2),(2,3),(3,4),(4,0)])
# 3. C_6 (SAT!)
solve_thrackle_jordan4("C_6", 6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)])
# 4. C_3 · C_3 (UNSAT! 5v, 6e)
solve_thrackle_jordan4("C_3·C_3", 5, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)])
# 5. C_3 · C_5 (UNSAT! 7v, 8e)
solve_thrackle_jordan4("C_3·C_5", 7, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6),(6,0)])
# 6. C_5 · C_5 (UNSAT! 9v, 10e)
solve_thrackle_jordan4("C_5·C_5", 9, [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6),(6,7),(7,8),(8,0)])
# 7. C_6 · C_6 (11v, 12e — KNOWN UNSAT! Does pure 3-edge Jordan alternation ALREADY kill C_6·C_6?!)
c6c6_edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(6,7),(7,8),(8,9),(9,10),(10,0)]
solve_thrackle_jordan4("C_6·C_6", 11, c6c6_edges)
