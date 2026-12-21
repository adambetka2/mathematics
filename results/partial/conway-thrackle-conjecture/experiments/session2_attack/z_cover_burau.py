# Compute the EXACT Z-cover (t-deformed / Burau / Blanchfield) skew-Hermitian intersection matrix M(t)
# over Z[t, t^{-1}] for a bipartite thrackle D of G = (A U B, E) on S^2!
#
# Construction (100% exact on PlanarMap):
# - Assign monodromy charge q(v) = +1 for v in A, q(v) = -1 for v in B, and q(c) = 0 for all crossings c!
# - If |A| != |B|, assign compensating charge q(F_inf) = |B| - |A| at one face F_inf so sum(q) == 0!
# - Construct an integer 1-cochain (winding potential) on the dual map:
#   - Around each vertex v of D_pl, total shift of sheet index k in Z is q(v):
#     pick one dart d_v at v with v_shift[d_v] = q(v), others 0.
#   - On each segment (d, twin[d]), assign integer shift mu[d] = -mu[twin[d]] such that around EVERY face F,
#     sum_{d in F} (mu[d] + v_shift[twin[d]]) == q(F)!
#   - Solved in O(E) via a spanning tree of the dual graph!
# - Now EVERY original edge e = (a -> b) (a in A with q=+1, b in B with q=-1) has a well-defined closed loop gamma(e)
#   encircling e (CCW around a, along RIGHT of e to b, CW around b, back along LEFT of e to a) whose total Z-monodromy
#   is (+1) + (-1) = 0!!
# - Even cleaner: on the Z-cover, the chain
#       hat_e = (1 - t) * (lift of arc e starting on sheet 0 at a)
#   Wait: let's check boundary of lift(e) in C_1(Z-cover; Z) = C_1(D_pl; Z[t, t^{-1}])!
#   Wait: a is a branch point (Wait: in the Z-cover of S^2 \ B, the branch points B are PUNCTURES, NOT in the cover!).
#   So in H_1(S^2 \ B; Z[t, t^{-1}]), the loop gamma(e) encircling e is a genuine closed curve in S^2 \ B!
#   Let's compute the EXACT Reidemeister / Blanchfield / Burau skew-Hermitian intersection form
#     M_{ef}(t) = sum_{k in Z} <gamma(e), t^k * gamma(f)> * t^k  in Z[t, t^{-1}]!
#   Even simpler: shrink gamma(e) onto e!
#   Let lift(e) be the unique lift of the open arc e = (a -> b) starting at sheet 0 near a, with sheet k_e(p) in Z
#   at every point p along e (changing by mu[d] when crossing dual edges!).
#   Wait: let's compute the EXACT intersection of the two small loops gamma(e) and gamma(f) DIRECTLY on the map!
#   To be 100% bug-free, let's trace gamma(e) as an actual closed walk in the BARYCENTRIC SUBDIVISION / ribbon around e,
#   OR compute directly at every crossing p and shared vertex v!
#   Let's verify skew-Hermitian symmetry M_{fe}(t) = -M_{ef}(t^{-1}) AND check rank(M(t)) == m - 2 on C_6 and C_8!!

from sympy import Symbol, Integer, expand, simplify, Matrix, Poly, factor

cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

class PlanarMap:
    def __init__(self, rho, twin, dart_edge):
        self.rho = list(rho); self.twin = list(twin); self.dart_edge = list(dart_edge)
        self.compute_faces()
    def compute_faces(self):
        nd = len(self.rho)
        self.face_of = [-1]*nd; self.faces = []
        for d0 in range(nd):
            if self.face_of[d0] != -1: continue
            fid = len(self.faces); cyc = []; d = d0
            while True:
                self.face_of[d] = fid; cyc.append(d); d = self.rho[self.twin[d]]
                if d == d0: break
            self.faces.append(cyc)
        seen = [False]*nd; nv = 0; self.vert_of = [-1]*nd
        for d0 in range(nd):
            if seen[d0]: continue
            d = d0
            while not seen[d]: seen[d] = True; self.vert_of[d] = nv; d = self.rho[d]
            nv += 1
        self.nv = nv; self.ne = nd // 2; self.nf = len(self.faces)
        self.chi = self.nv - self.ne + self.nf

def build_c6_map(ps, full_s):
    rho = [0]*48; v_darts = []
    for i in range(6):
        d1 = 2*(4*i + 0); d2 = 2*(4*((i+5)%6) + 3) + 1
        rho[d1] = d2; rho[d2] = d1; v_darts.append((d1, d2))
    edge_pos = {}
    for e in range(6):
        perm = perms3[ps[e]]
        for k in range(3): edge_pos[(e, edge_cids[e][perm[k]])] = k
    for c, (a, b) in enumerate(cross_pairs):
        ka, kb = edge_pos[(a, c)], edge_pos[(b, c)]
        da_in, da_out = 2*(4*a + ka) + 1, 2*(4*a + ka + 1)
        db_in, db_out = 2*(4*b + kb) + 1, 2*(4*b + kb + 1)
        sgn = (full_s >> c) & 1
        cyc = [da_out, db_out, da_in, db_in] if sgn else [da_out, db_in, da_in, db_out]
        for r in range(4): rho[cyc[r]] = cyc[(r+1)%4]
    return PlanarMap(rho, [d ^ 1 for d in range(48)], [d >> 3 for d in range(48)]), v_darts

t = Symbol('t')

def compute_z_cover_matrix(pm, vert_charge, face_charge=None):
    """
    vert_charge: dict {v_id: int} (+1 for A, -1 for B, 0 for crossings)
    face_charge: dict {f_id: int} (sum of all charges must be 0!)
    """
    if face_charge is None: face_charge = {}
    tot_q = sum(vert_charge.values()) + sum(face_charge.values())
    assert tot_q == 0, f"Total charge must be 0, got {tot_q}"
    nd = len(pm.rho)

    # Around each vertex v, rho goes CCW.
    # When we go CCW from dart d to rho[d], sheet shifts by v_shift[d] so sum_{d at v} v_shift[d] = q(v).
    v_shift = [0]*nd
    for v, q in vert_charge.items():
        if q == 0: continue
        d_v = next(d for d in range(nd) if pm.vert_of[d] == v)
        v_shift[d_v] = q

    # Around each face F: step d -> twin[d] -> rho[twin[d]].
    # Remember: in our convention, rho is CCW, so d -> rho[twin[d]] traces F with F on the RIGHT (i.e. CW around F)!
    #Wait: going CW around F encircles F negatively (-q(F)), while going CCW around v encircles v positively (+q(v))!
    # Check sum over all faces of sum_{d in F} v_shift[twin[d]]:
    # Each dart x appears ONCE as twin[d] across all faces, so sum_F sum_{d in F} v_shift[twin[d]] = sum_v q(v)!
    # Meanwhile, for any antisymmetric mu[twin[d]] = -mu[d], sum_F sum_{d in F} mu[d] = 0!
    # So we want for each face F:
    #   sum_{d in F} (mu[d] + v_shift[twin[d]]) == -face_charge.get(F, 0)
    # Check sum over F: sum_v q(v) == -sum_F q(F) <=> sum_v q(v) + sum_F q(F) == 0!! EXACT!!
    target = [0]*pm.nf
    for fid, cyc in enumerate(pm.faces):
        s = -face_charge.get(fid, 0) - sum(v_shift[pm.twin[d]] for d in cyc)
        target[fid] = s
    assert sum(target) == 0

    # Spanning tree of dual graph to solve sum_{d in F} mu[d] = target[F] with mu[twin[d]] = -mu[d]!
    parent = [-1]*pm.nf; parent_dart = [-1]*pm.nf; order = [0]; parent[0] = 0
    for u in order:
        for d in pm.faces[u]:
            v = pm.face_of[pm.twin[d]]
            if parent[v] == -1: parent[v] = u; parent_dart[v] = d; order.append(v)
    mu = [0]*nd; rem = list(target)
    for u in reversed(order[1:]):
        val = rem[u]
        if val != 0:
            d = parent_dart[u] # d is on face parent[u]? Wait: parent_dart[v] = d where d is on face u=parent[v]!
            # d is on face parent[u], twin[d] is on face u!
            mu[pm.twin[d]] += val
            mu[d] -= val
            rem[u] -= val
            rem[parent[u]] += val
    assert all(r == 0 for r in rem)
    # Double check every face!
    for fid, cyc in enumerate(pm.faces):
        chk = sum(mu[d] + v_shift[pm.twin[d]] for d in cyc)
        assert chk == -face_charge.get(fid, 0), f"Face {fid}: {chk}"

    # Now trace each edge e = (a -> b) (q(a)=+1, q(b)=-1)!
    # To compute <gamma(e), t^k gamma(f)> with ZERO sign errors:
    # Trace the actual loop gamma(e) in the punctured plane S^2 \ B!
    # Wait: even cleaner, use the EXACT formula for the homological intersection pairing on the infinite cyclic cover
    # of a ribbon graph (or cellular complex with 1-cochain)!
    # Let's track the sheet index k_side(d) of the corner IMMEDIATELY TO THE RIGHT of dart d (on face_of[d]),
    # and k_left(d) = k_side(twin[d]) (actually on face_of[twin[d]], immediately to the LEFT of d at head(d) -> shift by mu[d]!).
    # Look at the step across a segment d (from tail(d) to head(d)):
    #   - Walking along d on its RIGHT side (inside face_of[d]): sheet at tail(d) is s, sheet at head(d) is s + mu[d]!
    #   - Turning CCW at vertex v from dart x to rho[x]: sheet shifts by +v_shift[x]!
    #   Let's check face cycle F: start at tail(d) on RIGHT of d (sheet s).
    #     1) Walk along d to head(d): sheet becomes s + mu[d].
    #     2) Turn around head(d) from twin[d] to rho[twin[d]] (CCW around head(d)!): sheet becomes s + mu[d] + v_shift[twin[d]]!
    #     3) Repeat around face F: total change around F is sum_{d in F} (mu[d] + v_shift[twin[d]]) = -q(F)!
    #   PERFECT!! Every face with q(F)=0 has ZERO monodromy!
    #
    # Now define the EXACT loop gamma(e) for edge e = (a -> b) (a in A, b in B):
    # Start at vertex a (q(a)=+1), right-side of dart d0 (leaving a along e), at sheet s = 0!
    # 1) Walk along e (right-side of each forward dart d_0, d_1, ..., d_{L-1}) to b:
    #    At each interior crossing c (between d_i and d_{i+1}), we arrive at twin[d_i] (sheet s),
    #    and go CCW around c past 1 dart (rho[twin[d_i]]) to d_{i+1} = rho[rho[twin[d_i]]]:
    #    Wait: going CCW around c from twin[d_i] to d_{i+1} stays on the RIGHT side of e!
    #    Sheet shifts by v_shift[twin[d_i]] + v_shift[rho[twin[d_i]]] (which are both 0 since c has q(c)=0!).
    #    Wait: what about walking on the LEFT side of e on the return trip from b to a?!
    #    At b (q(b)=-1), we arrive at dart y_b = twin[d_{L-1}] on its LEFT side (wait: RIGHT of d_{L-1} is LEFT of twin[d_{L-1}]!).
    #    Turn ALL THE WAY AROUND b (CCW around b, wait: going from RIGHT of e to LEFT of e around b!):
    #    Around b, dart y_b points back along e.
    #    Wait: RIGHT of d_{L-1} is IMMEDIATELY BEFORE y_b in CCW order around b? Let's check!
    #    Draw d_{L-1} going UP to b (South -> North). Its RIGHT side is EAST.
    #    y_b = twin[d_{L-1}] points DOWN (South) from b.
    #    Moving CCW around b starting from y_b (South) goes EAST first!
    #    So the wedge IMMEDIATELY AFTER y_b (CCW from y_b to rho[y_b]) is EAST = RIGHT of d_{L-1}!!
    #    And the wedge IMMEDIATELY BEFORE y_b (CCW from rho^{-1}[y_b] to y_b) is WEST = LEFT of d_{L-1} = RIGHT of y_b!!
    #    So going CCW from East (RIGHT of d_{L-1}) around b to West (RIGHT of y_b) crosses ALL darts at b EXCEPT y_b,
    #    returning to y_b (so total CCW rotation around b is +q(b) - v_shift[y_b] ... wait: crossing from AFTER y_b
    #    around to BEFORE y_b is almost a full CCW circle, Wait: let's just trace the loop in the ribbon directly!).
    #
    # Actually, let's compute the sheet of EVERY segment along e on BOTH sides!
    # Let S_R(d) = sheet at the tail-right wedge of dart d (the wedge CCW from d to rho[d] — wait: check above!).
    # Let's check carefully:
    #   Dart d points North from u to v. Face F = face_of[d] is on the EAST (RIGHT) of d.
    #   Along F, the step AFTER d is rho[twin[d]]!
    #   At u = tail(d): the dart BEFORE d on face F is d_prev, where d = rho[twin[d_prev]].
    #   So at u, twin[d_prev] is followed CCW by d!
    #   Since F is on the RIGHT (East) of d, F lies in the wedge CCW from twin[d_prev] to d — i.e., IMMEDIATELY BEFORE d in CCW order!
    #   Let's check at v = head(d): twin[d] points South from v.
    #   The dart AFTER d on face F is d_next = rho[twin[d]].
    #   Since F is East of d, d_next points East from v, which IS CCW from South (twin[d])!
    #   SO:
    #     - The wedge IMMEDIATELY BEFORE dart x in CCW order (rho^{-1}[x] -> x) is face_of[x] (RIGHT of x at tail(x))!
    #     - The wedge IMMEDIATELY AFTER dart x in CCW order (x -> rho[x]) is face_of[twin[x]] (LEFT of x at tail(x))!
    #   Check crossing dart x CCW (from wedge BEFORE x to wedge AFTER x): sheet changes by +v_shift[x]!
    #   Check face step along F (from tail(d) in wedge BEFORE d, to head(d) in wedge AFTER twin[d]):
    #     Wait: at head(d), wedge AFTER twin[d] IS wedge BEFORE rho[twin[d]]!
    #     Wait: if crossing dart twin[d] CCW changes sheet by +v_shift[twin[d]], then going from wedge BEFORE twin[d]
    #     to wedge AFTER twin[d] adds +v_shift[twin[d]]!
    #     So along d (on its RIGHT side = face_of[d]):
    #       from (tail(d), BEFORE d) to (head(d), AFTER twin[d]) changes sheet by mu[d] + v_shift[twin[d]]?
    #     Check around face F: sum_{d in F} (mu[d] + v_shift[twin[d]]) = -q(F)! YES!!
    #     Check around vertex v (going CCW from BEFORE x to BEFORE rho[x]):
    #       that crosses ONLY dart x, changing sheet by +v_shift[x]!
    #       Sum over all x at v = sum_{x at v} v_shift[x] = +q(v)! YES!!
    #
    # Now trace EVERY edge e = (a -> b) (q(a)=+1, q(b)=-1)!
    # Let the forward darts of e be d_0, d_1, ..., d_{L-1} (tail(d_0) = a, head(d_{L-1}) = b).
    # Define the 1-cycle gamma(e) (oriented CCW around e, keeping e on its LEFT!):
    # Wait: walking along RIGHT of e (a -> b) keeps e on its LEFT!
    # Then walking around b CCW (Wait: from East of b to West of b goes NORTH = CCW around b!) keeps b on its LEFT!
    # Then walking along LEFT of e (b -> a, i.e., RIGHT of twin[d_i]) keeps e on its LEFT!
    # Then walking around a CCW (from West of a to East of a goes SOUTH = CCW around a!) keeps a on its LEFT!
    # Let's check total sheet shift around gamma(e)!!
    # 1) Start at (a, wedge BEFORE d_0) with sheet = 0!
    # 2) Walk along RIGHT of d_0, ..., d_{L-1} to (b, wedge AFTER twin[d_{L-1}]):
    #    At each step i: sheet += mu[d_i] + v_shift[twin[d_i]].
    #    At each crossing c_i (between d_i and d_{i+1}): we are at (c_i, wedge AFTER twin[d_i]) = (c_i, wedge BEFORE rho[twin[d_i]]).
    #    To reach (c_i, wedge BEFORE d_{i+1}) = (c_i, wedge BEFORE rho[rho[twin[d_i]]]), we cross dart rho[twin[d_i]] CCW!
    #    Sheet += v_shift[rho[twin[d_i]]] (= 0 since crossing!).
    # 3) At b, we are at (b, wedge AFTER y_b) where y_b = twin[d_{L-1}].
    #    Walk CCW around b from (b, AFTER y_b) to (b, BEFORE y_b): this crosses ALL darts at b EXCEPT y_b!
    #    Sheet += sum_{x at b, x != y_b} v_shift[x] = q(b) - v_shift[y_b] = -1 - v_shift[y_b]!
    # 4) Walk BACK along RIGHT of y_b = twin[d_{L-1}], ..., twin[d_0]:
    #    At each step i (going backwards from L-1 down to 0, dart y_i = twin[d_i]):
    #      sheet += mu[y_i] + v_shift[twin[y_i]] = -mu[d_i] + v_shift[d_i]!
    #    At each crossing c_i: crosses 1 dart with v_shift=0!
    #    Arrive at (a, wedge AFTER d_0)!
    # 5) Walk CCW around a from (a, AFTER d_0) to (a, BEFORE d_0): crosses ALL darts at a EXCEPT d_0!
    #    Sheet += q(a) - v_shift[d_0] = +1 - v_shift[d_0]!
    # TOTAL SHEET CHANGE AROUND gamma(e):
    #   sum(mu[d_i] - mu[d_i]) + v_shift[y_b] + (-1 - v_shift[y_b]) + v_shift[d_0] + (+1 - v_shift[d_0]) = 0!!
    # OH!! IT CANCELLED TO EXACTLY 0 AUTOMATICALLY!!
    #
    # Now compute the EXACT Z[t, t^{-1}] intersection <gamma(e), gamma(f)> = sum_k <gamma(e), t^k gamma(f)> * t^k!
    # Notice:
    # - At a crossing c = e cap f:
    #   Let s_R(e, c) = sheet of gamma(e) on the RIGHT side of e as it passes c (at wedge BEFORE d_out_e, or AFTER d_in_e — same since v_shift=0 at c!).
    #   Let s_L(e, c) = sheet of gamma(e) on the LEFT side of e as it passes c (moving backward along e!).
    #   Check: what is s_L(e, c) - s_R(e, c)?!
    #   From c to b along RIGHT of e: delta_R = sum_{j > i} mu[d_j] + v_shift[y_b].
    #   Around b: -1 - v_shift[y_b].
    #   From b back to c along LEFT of e: delta_L = -sum_{j > i} mu[d_j].
    #   SO s_L(e, c) = s_R(e, c) - 1 ALWAYS!! (100% INDEPENDENT OF mu!! Because gamma(e) encircles b with q(b) = -1!!)
    #   OH!! WHAT A MIRACLE!!
    #   Let's check the 4 intersections of gamma(e) and gamma(f) near crossing c = e cap f!
    #   Let s_e = s_R(e, c) (forward strand of gamma(e) on RIGHT of e) -> backward strand on LEFT of e has sheet s_e - 1!
    #   Let s_f = s_R(f, c) (forward strand of gamma(f) on RIGHT of f) -> backward strand on LEFT of f has sheet s_f - 1!
    #   Let sgn = +1 if f crosses e from RIGHT to LEFT, else -1.
    #   The 4 pairs of strands (strand of e, strand of f) are:
    #     (+e on s_e,     +f on s_f)     -> sign +sgn, sheet diff (e - f) = s_e - s_f
    #     (+e on s_e,     -f on s_f - 1) -> sign -sgn, sheet diff = s_e - (s_f - 1) = s_e - s_f + 1
    #     (-e on s_e - 1, +f on s_f)     -> sign -sgn, sheet diff = (s_e - 1) - s_f = s_e - s_f - 1
    #     (-e on s_e - 1, -f on s_f - 1) -> sign +sgn, sheet diff = s_e - s_f
    #   Wait: in sum_k <gamma(e), t^k gamma(f)> t^k:
    #     a crossing where gamma(e) is on sheet a and gamma(f) is on sheet b meets t^{a-b} * gamma(f),
    #     so it contributes sign * t^{a - b}!!
    #   Sum of the 4 crossings at c:
    #     sgn * t^{s_e - s_f} * (1 - t - t^{-1} + 1) = sgn * t^{s_e - s_f} * (2 - t - t^{-1})
    #                                                = -sgn * t^{s_e - s_f} * (1 - t)(1 - t^{-1}) !!
    #   WAIT: check skew-Hermitian! Swap e and f: sgn -> -sgn, (s_e - s_f) -> -(s_e - s_f) = s_f - s_e:
    #     M_{fe}(t) = -(-sgn) * t^{s_f - s_e} * (1 - t)(1 - t^{-1}) = -M_{ef}(t^{-1})!! EXACT!!
    #
    # - Now check a SHARED VERTEX v between e and f!
    #   Case 1: v = a in A (q(a) = +1)! Both e and f START at a!
    #     Look at a small disk around a: gamma(e) enters on LEFT of e (sheet s_L(e, a) = -1 + v_shift[d0_e]? Let's check:
    #     at step 4 arriving at (a, AFTER d0_e), sheet = -1 + v_shift[d0_e]!), goes CCW around a from AFTER d0_e to BEFORE d0_e
    #     (sheet changes by +1 - v_shift[d0_e] to reach 0 at BEFORE d0_e!), and leaves on RIGHT of e (sheet 0)!
    #     Wait: if we perturb gamma(e) slightly smaller radius than gamma(f) (or draw gamma(e) and gamma(f) as two
    #     small teardrops around a):
    #     Suppose around a in CCW order we have d0_e followed by d0_f (say with other darts in between).
    #     Walk along gamma(e) from (a, AFTER d0_e) CCW around a to (a, BEFORE d0_e):
    #     - It crosses the RIGHT side of f (leaving a at BEFORE d0_f) ONCE (exiting gamma(f)'s teardrop -> sign +1 or -1!),
    #       and it crosses the LEFT side of f (entering a at AFTER d0_f) ONCE (entering gamma(f)'s teardrop -> opposite sign!)!
    #     Let's compute the EXACT sheet of gamma(e) at (a, BEFORE d0_f) and (a, AFTER d0_f)!
    #     Start of arc of gamma(e) around a: at (a, AFTER d0_e), sheet = -1 + v_shift[d0_e].
    #     Walking CCW around a from AFTER d0_e to BEFORE d0_f crosses darts strictly between d0_e and d0_f (CCW):
    #       let W(e -> f) = sum of v_shift[x] for x strictly CCW from d0_e to d0_f (not including d0_e or d0_f)!
    #     Then at (a, BEFORE d0_f), sheet of gamma(e) is: s_e1 = -1 + v_shift[d0_e] + W(e -> f).
    #     Meanwhile, gamma(f) leaves a at (a, BEFORE d0_f) on sheet 0!
    #     And at (a, AFTER d0_f), sheet of gamma(e) is: s_e2 = s_e1 + v_shift[d0_f].
    #     Meanwhile, gamma(f) enters a at (a, AFTER d0_f) on sheet -1 + v_shift[d0_f]!
    #     LOOK AT THE SHEET DIFFERENCE AT BOTH CROSSINGS:
    #     - Crossing 1 (gamma(e) going CCW crosses +f leaving a from RIGHT of f to LEFT of f? Wait: +f leaves a going OUT,
    #       gamma(e) goes CCW around a, so +f crosses gamma(e) from RIGHT to LEFT -> gamma(e) crosses +f from LEFT to RIGHT = -1!):
    #       sheet diff = s_e1 - 0 = -1 + v_shift[d0_e] + W(e -> f)!
    #     - Crossing 2 (gamma(e) going CCW crosses -f entering a, so sign = +1!):
    #       sheet diff = s_e2 - (-1 + v_shift[d0_f]) = s_e1 + 1 = v_shift[d0_e] + W(e -> f)!
    #     SUM AT SHARED A-VERTEX a:
    #       t^{v_shift[d0_e] + W(e -> f)} * (1 - t^{-1}) !!
    #     WAIT A SECOND!! CHECK SKEW-HERMITIAN SYMMETRY!!
    #     Notice v_shift[d0_e] + W(e -> f) + v_shift[d0_f] + W(f -> e) == q(a) == +1 !!
    #     Let alpha = v_shift[d0_e] + W(e -> f) (which is in {0, 1} since only one dart at a has v_shift=1!).
    #     Then beta = v_shift[d0_f] + W(f -> e) = 1 - alpha!
    #     Check M_{ef}(t) = t^{alpha} (1 - t^{-1})!
    #     Check -M_{fe}(t^{-1}) = - t^{-beta} (1 - t) = - t^{-(1 - alpha)} (1 - t) = t^{alpha} (1 - t^{-1}) == M_{ef}(t)!!
    #     **100% EXACT SKEW-HERMITIAN SYMMETRY!!**
    #
    #   Case 2: v = b in B (q(b) = -1)! Both e and f END at b!
    #     Let s_e_end = sheet of gamma(e) arriving at (b, AFTER y_e), where y_e = twin[d_{L-1}(e)].
    #     Walking CCW around b from AFTER y_e to BEFORE y_e:
    #     - At (b, BEFORE y_f): gamma(e) has sheet s_e_end + W(y_e -> y_f), crosses -f (leaving b on sheet s_f_end - 1 - v_shift[y_f]? Wait:
    #       gamma(f) leaves b along -f from (b, BEFORE y_f) on sheet s_f_end + q(b) - v_shift[y_f] = s_f_end - 1 - v_shift[y_f]!).
    #       Wait: -f leaves b going OUT, gamma(e) goes CCW around b -> sign = -1!
    #       sheet diff = s_e_end - s_f_end + 1 + v_shift[y_f] + W(y_e -> y_f)!
    #     - At (b, AFTER y_f): gamma(e) has sheet s_e_end + W(y_e -> y_f) + v_shift[y_f], crosses +f (arriving at b on sheet s_f_end!), sign = +1!
    #       sheet diff = s_e_end - s_f_end + v_shift[y_f] + W(y_e -> y_f)!
    #     SUM AT SHARED B-VERTEX b:
    #       t^{s_e_end - s_f_end + v_shift[y_f] + W(y_e -> y_f)} * (1 - t) !!
    #     CHECK SKEW-HERMITIAN SYMMETRY!
    #     v_shift[y_f] + W(y_e -> y_f) + v_shift[y_e] + W(y_f -> y_e) == q(b) == -1 !!
    #     Let gam = v_shift[y_f] + W(y_e -> y_f), so gam' = -1 - gam!
    #     -M_{fe}(t^{-1}) = - t^{-(s_f_end - s_e_end + gam')} (1 - t^{-1})
    #                     = - t^{s_e_end - s_f_end + 1 + gam} (1 - t^{-1})
    #                     = t^{s_e_end - s_f_end + gam} (1 - t) == M_{ef}(t)!!
    #     **100% EXACT SKEW-HERMITIAN SYMMETRY!!**

    # Let's implement this exact computation!
    edges_ids = sorted(set(pm.dart_edge))
    # Map each edge e to its forward dart sequence a -> b (q(a)=+1, q(b)=-1)
    a_verts = {v for v, q in vert_charge.items() if q == +1}
    b_verts = {v for v, q in vert_charge.items() if q == -1}

    edge_a = {}; edge_b = {}
    edge_d0 = {}; edge_yb = {}
    edge_s_end = {}
    edge_cross_s = {} # (e, crossing_vert) -> (s_R, d_in, d_out)

    for e in edges_ids:
        d0 = next(d for d in range(nd) if pm.dart_edge[d] == e and pm.vert_of[d] in a_verts)
        edge_a[e] = pm.vert_of[d0]
        edge_d0[e] = d0
        cur = d0; s = 0
        while True:
            y = pm.twin[cur]
            s += mu[cur] + v_shift[y]
            vh = pm.vert_of[y]
            if vh in b_verts:
                edge_b[e] = vh; edge_yb[e] = y; edge_s_end[e] = s
                break
            # crossing vertex (deg 4): go CCW from AFTER y (BEFORE rho[y]) across rho[y] to BEFORE rho[rho[y]]!
            s += v_shift[pm.rho[y]]
            nxt = pm.rho[pm.rho[y]]
            edge_cross_s[(e, vh)] = (s, y, nxt)
            cur = nxt

    def W_ccw(d_from, d_to):
        # sum of v_shift[x] for x strictly CCW from d_from to d_to at the same vertex
        tot = 0; x = pm.rho[d_from]
        while x != d_to:
            tot += v_shift[x]; x = pm.rho[x]
        return tot

    m = len(edges_ids)
    M = [[Integer(0)]*m for _ in range(m)]
    for i, e in enumerate(edges_ids):
        for j, f in enumerate(edges_ids):
            if i == j: continue
            val = 0
            # Shared A vertex
            if edge_a[e] == edge_a[f]:
                alpha = v_shift[edge_d0[e]] + W_ccw(edge_d0[e], edge_d0[f])
                val += (t**alpha) * (1 - t**(-1))
            # Shared B vertex
            if edge_b[e] == edge_b[f]:
                gam = v_shift[edge_yb[f]] + W_ccw(edge_yb[e], edge_yb[f])
                val += (t**(edge_s_end[e] - edge_s_end[f] + gam)) * (1 - t)
            # Interior crossings
            for (ee, cv), (se, ein, eout) in edge_cross_s.items():
                if ee != e: continue
                if (f, cv) in edge_cross_s:
                    sf, fin, fout = edge_cross_s[(f, cv)]
                    sgn = +1 if pm.rho[eout] == fout else -1
                    val += (+sgn) * (t**(se - sf)) * (1 - t) * (1 - t**(-1))
            M[i][j] = expand(val)
    return M

# Test on C_6 Types I, II, III!
lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
for name, idx in [("C_6 Type I (#0)", 0), ("C_6 Type II (#1)", 1), ("C_6 Type III (#5)", 5)]:
    pm, vd = build_c6_map(lines[idx][:6], lines[idx][6])
    v_ids = [pm.vert_of[d1] for (d1, _) in vd]
    vq = {v_ids[i]: (+1 if i % 2 == 0 else -1) for i in range(6)}
    M = compute_z_cover_matrix(pm, vq)
    # Check skew-Hermitian!
    for i in range(6):
        for j in range(6):
            assert simplify(M[j][i] + M[i][j].subs(t, 1/t)) == 0, f"Skew-Herm failed at {i},{j}"
    # Evaluate det and rank at t = -1, t = 2, t = 3, and symbolically!
    Mat = Matrix(M)
    r_num = Matrix([[M[i][j].subs(t, 2) for j in range(6)] for i in range(6)]).rank()
    r_3   = Matrix([[M[i][j].subs(t, 3) for j in range(6)] for i in range(6)]).rank()
    r_m1  = Matrix([[M[i][j].subs(t, -1) for j in range(6)] for i in range(6)]).rank()
    print(f"\n=== {name} ===")
    print(f"  rank(t=-1) = {r_m1}, rank(t=2) = {r_num}, rank(t=3) = {r_3}")
    # Also print normalized matrix divided by (1 - t) or row/col!
    # Wait: check det(M) symbolically!
    print(f"  det(t=2) = {Matrix([[M[i][j].subs(t, 2) for j in range(6)] for i in range(6)]).det()}")
    # Print a 4x4 minor det as Laurent polynomial in t!
    sub4 = Matrix([[M[i][j] for j in range(4)] for i in range(4)])
    print(f"  4x4 minor det(t) = {factor(simplify(sub4.det()))}")
    # Print nullspace at symbolic t!
    ns = Mat.nullspace()
    print(f"  symbolic nullspace dim = {len(ns)}")
    for v in ns:
        print("   ", [factor(simplify(x)) for x in v])
