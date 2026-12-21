# Compute the EXACT double branched cover intersection matrix M(D) on H_1(Sigma_g; Z)
# for C_4, C_6 (Types I, II, III), C_8, and test whether C_6 . C_6 has ANY sign/cover matrix with rank <= m - 2!
#
# First, let's derive the EXACT construction of the double branched cover Sigma_g -> S^2
# branched over an even set B of points on S^2 (for C_{2a}: B = V; for C_{2a}.C_{2b}: B = V U {inf})!
#
# Choose a planar forest of branch cuts (a matching of B into |B|/2 disjoint arcs on S^2) — OR even simpler:
# In ANY thrackle D on S^2, the 2-sheeted cover branched over B is defined by a Z_2-cochain (a 1-chain of branch cuts
# with boundary B) or equivalently a Z_2 homology class on S^2 \ B where each loop around a single point of B has monodromy -1!
#
# HOW DOES AN EDGE e = (u, v) (u, v in B) LIFT TO A CLOSED CURVE tilde_e ON Sigma_g?
# Choose a consistent sheet-labeling (sheet + and sheet -) on S^2 \ (branch cuts).
# Walk along tilde_e: start at u, travel along e on sheet +, reach v, then return along e^{-1} on sheet - back to u!
# Wait: EVERY time e crosses a branch cut, the lift switches sheets!
# Because u and v are branch points, tilde_e is ALWAYS a single closed curve (periodic of period 2 over e)!
# Fix an orientation of tilde_e: say at the start of e (near u), tilde_e travels along +e on sheet +,
# Wait: that depends on a choice of orientation of tilde_e (flipping orientation of tilde_e multiplies row & col e of M by -1,
# which does NOT change rank(M) or |Pf(M)|!).
#
# Now compute the EXACT algebraic intersection <tilde_e, tilde_f> for two edges e, f:
# 1) Suppose e and f cross at an interior point p (NOT on branch cuts).
#    Let s(e, f) in {+1, -1} be the crossing sign of oriented e and f on S^2.
#    When tilde_e passes p along +e, it is on some sheet eps_e(p) in {+1, -1} (determined by parity of branch-cut crossings
#    along e from start(e) to p!).
#    When tilde_f passes p along +f, it is on some sheet eps_f(p) in {+1, -1}!
#    - Case 1: eps_e(p) == eps_f(p): the +e lift meets the +f lift on sheet eps_e(p), AND the -e lift meets the -f lift
#      on sheet -eps_e(p). Both crossings have sign +s(e, f)! Total contribution = +2 * s(e, f)!!
#    - Case 2: eps_e(p) != eps_f(p): the +e lift meets the -f lift on sheet eps_e(p), AND the -e lift meets the +f lift
#      on sheet -eps_e(p). Both crossings have sign -s(e, f)! Total contribution = -2 * s(e, f)!!
#    SO IN BOTH CASES:
#      <tilde_e, tilde_f> = 2 * s(e, f) * eps_e(p) * eps_f(p) !!
#
# 2) Suppose e and f share a vertex v in B (and have 0 interior crossings):
#    At v, we must be careful about the local sheet near v!
#    Wait: take a tiny circle around v! Because v is a branch point, going once around v switches sheets (+ <-> -)!
#    Actually, let's compute the EXACT intersection <tilde_e, tilde_f> on a combinatorial planar map directly by
#    building the 2-sheeted cover of the planarization of D (or using a spanning tree of branch cuts on the dual)!
#    YES!! On a planar map (with vertices V, crossings K, faces F), choose ANY set of segments (or dual paths) forming
#    branch cuts whose boundary is B (an even subset of vertices + possibly one face center inf).
#    Even cleaner: EVERY dart d has a Z_2 monodromy m(d) in {0, 1} such that:
#      - around every face f (not containing inf): sum of m(d) around f is 0 (mod 2)
#      - around face F_inf (if inf is a branch point): sum of m(d) around F_inf is 1 (mod 2)
#      - WAIT: the branch cuts live on the DUAL graph (connecting vertices in B? No! Branch points are VERTICES in V!).
#        Around a branch vertex v in V, monodromy is 1 (mod 2). So in the DUAL map, branch cuts are paths in the
#        PRIMAL graph connecting pairs of vertices in B (Wait: if we put branch cuts along PRIMAL edges, then edges of G
#        lie ON branch cuts — just perturb slightly to the LEFT of primal edges!).
#        EVEN CLEANER: In the planar map of D, just triangulate/subdivide or define the double cover DIRECTLY on the
#        planar map by splitting every face into 2 sheets, and glue across darts! Wait: the monodromy lives on
#        dual edges (i.e. darts of D_pl):
#          - For each vertex v of D_pl: sum_{d leaving v} mu(d) = 1 (mod 2) if v in B, else 0 (mod 2)!
#          -Wait: if v is a vertex of D_pl and mu(d) in {0, 1} is assigned to each UNDIRECTED segment s of D_pl:
#            when a loop goes around v, it crosses every segment incident to v once, so total monodromy around v is
#            sum_{s incident to v} mu(s) (mod 2)!
#            We want:
#              sum_{s inc v} mu(s) = 1 (mod 2) for v in V (and = 0 for every crossing vertex c!)
#            Wait: if we put mu on segments of D_pl, then an edge e is made of segments — does it cross a segment with mu=1?
#            NO, segments are parallel to e, EXCEPT at crossings where e crosses f!
#            When e crosses f at c: e crosses from one side of f to the other — wait: the two segments of f incident to c
#            have some mu(s1), mu(s2), and at c (not a branch point!) sum of all 4 incident mu's is 0!
#            Let's just use the EXACT topological double cover of the surface M = D_pl!
#            Every dart d has 2 lifts: (d, 0) and (d, 1) (sheets 0 and 1).
#            Around each vertex v of D_pl, if v is NOT a branch point, rho_cov((d, sh)) = (rho[d], sh).
#            If v IS a branch point, pick one arbitrary dart d_v at v where sheet flips:
#              rho_cov((d, sh)) = (rho[d], sh ^ (1 if d == d_v else 0))!
#            AND for twin: twin_cov((d, sh)) = (twin[d], sh ^ mu[seg(d)])!
#            Wait: check consistency around every FACE!
#            Around face F (not containing inf), the product of flips around F must be 0 (mod 2) so F lifts to TWO faces!
#            Around face F_inf (if inf is a branch point), the product of flips around F_inf must be 1 (mod 2) so F_inf lifts to ONE face!
#            Let's verify: by Euler's formula on the double cover:
#              V_cov = 2*V_nonbranch + V_branch = 2*(V_pl) - |B_v|
#              E_cov = 2*E_pl
#              F_cov = 2*F_pl - |B_f|
#              chi_cov = 2*(V_pl - E_pl + F_pl) - (|B_v| + |B_f|) = 4 - |B| = 2 - 2g => g = |B|/2 - 1 !!
#            OH!! THAT'S 100% EXACT AND COMPLETELY COMBINATORIAL!!

import numpy as np
from sympy import Matrix
from c6_cherry_automaton import build_c6_map, PlanarMap

def compute_double_cover_matrix(pm, branch_verts, branch_faces=()):
    """
    Build the EXACT double branched cover Sigma_g -> S^2 of PlanarMap `pm`,
    branched over vertices `branch_verts` and faces `branch_faces` (total must be EVEN!),
    lift every original graph edge e to its closed cycle tilde_e on Sigma_g,
    and compute the EXACT algebraic intersection matrix M[e, f] = <tilde_e, tilde_f>!
    """
    assert (len(branch_verts) + len(branch_faces)) % 2 == 0
    nd = len(pm.rho)
    # Build face-cut mu[seg] in {0, 1} on undirected segments (pairs {d, twin[d]})
    # Wait: let's fix the vertex sheet-flip at ONE chosen dart d_v for each branch vertex v!
    v_flip = [0]*nd
    for v in branch_verts:
        d_v = next(d for d in range(nd) if pm.vert_of[d] == v)
        v_flip[d_v] = 1
    # Now in the cover, tracing a face boundary F: d -> twin[d] -> rho[twin[d]]:
    # Step flips sheet by: mu[seg(d)] ^ v_flip[twin[d]]!
    # Wait: let's check! If twin_cov((d, s)) = (twin[d], s ^ mu[d]) (with mu[twin[d]] == mu[d]),
    # and rho_cov((d, s)) = (rho[d], s ^ v_flip[d]),
    # then face step (d, s) -> rho_cov(twin_cov((d, s))) = (rho[twin[d]], s ^ mu[d] ^ v_flip[twin[d]])!
    # So the total flip around face F is:
    #   sum_{d in F} (mu[d] ^ v_flip[twin[d]])  (mod 2)
    # We need this to equal (1 if F in branch_faces else 0) for EVERY face F!
    # That's just finding a 1-chain mu on the DUAL graph whose boundary equals:
    #   target[F] = (1 if F in branch_faces else 0) ^ (sum_{d in F} v_flip[twin[d]] mod 2)!
    # Check sum_F target[F] = |branch_faces| + |branch_verts| = 0 (mod 2)! So a spanning tree of the dual graph ALWAYS solves it!
    target = [0]*pm.nf
    for fid, cyc in enumerate(pm.faces):
        t = 1 if fid in branch_faces else 0
        for d in cyc:
            t ^= v_flip[pm.twin[d]]
        target[fid] = t
    assert sum(target) % 2 == 0

    # Spanning tree of dual graph (vertices = faces 0..nf-1, edges = segments)
    parent = [-1]*pm.nf
    parent_dart = [-1]*pm.nf
    order = [0]
    parent[0] = 0
    for u in order:
        for d in pm.faces[u]:
            v = pm.face_of[pm.twin[d]]
            if parent[v] == -1:
                parent[v] = u
                parent_dart[v] = d
                order.append(v)
    assert len(order) == pm.nf
    mu = [0]*nd
    rem = list(target)
    for u in reversed(order[1:]):
        if rem[u] == 1:
            d = parent_dart[u]
            mu[d] ^= 1
            mu[pm.twin[d]] ^= 1
            rem[u] ^= 1
            rem[parent[u]] ^= 1
    assert all(r == 0 for r in rem)

    # Verify Euler characteristic of cover!
    # Lift darts: (d, sh) -> id = 2*d + sh
    nc = 2 * nd
    rho_c = [0]*nc
    twin_c = [0]*nc
    for d in range(nd):
        for sh in (0, 1):
            rho_c[2*d + sh] = 2*pm.rho[d] + (sh ^ v_flip[d])
            twin_c[2*d + sh] = 2*pm.twin[d] + (sh ^ mu[d])
    # Count vertices and faces of cover
    seen = [False]*nc; nv_c = 0
    for x0 in range(nc):
        if seen[x0]: continue
        nv_c += 1; x = x0
        while not seen[x]: seen[x] = True; x = rho_c[x]
    seen = [False]*nc; nf_c = 0
    for x0 in range(nc):
        if seen[x0]: continue
        nf_c += 1; x = x0
        while not seen[x]: seen[x] = True; x = rho_c[twin_c[x]]
    chi_c = nv_c - (nc // 2) + nf_c
    g = (2 - chi_c) // 2
    assert chi_c == 4 - (len(branch_verts) + len(branch_faces)), f"chi_c={chi_c}"

    # Now trace each graph edge e as a closed cycle of lifted darts on Sigma_g!
    # An original graph edge e consists of segments whose endpoints are degree-4 crossings (straight through: rho^2)
    # and two graph vertices in branch_verts (degree 2 or 4).
    # Start at one dart d0 of edge e at a graph vertex (tail(d0) in branch_verts), sheet 0:
    # Follow straight through crossings: at a crossing vertex (deg 4), the opposite dart is rho_c[rho_c[twin_c[x]]].
    # At a branch vertex (an endpoint of e!), we arrive via twin_c[x], and we MUST turn around onto the OTHER sheet of the SAME dart!
    # Wait: at a branch vertex v of degree 2 (or 4), how does the lift of arc e continue past v?
    # On S^2, arc e hits branch point v and bounces back along e on the OTHER sheet!
    # That means arriving at v via dart y = twin_c[x] (whose tail is v, and which goes BACK along e on sheet s),
    # the continuation of tilde_e leaves v along (d_back, s ^ 1), which is literally (y ^ 1) (flipping sheet bit of y)!!
    # Let's check! If e starts at u on sheet 0 going along d0 -> ... -> reaches v via x -> twin_c[x] = (d_last_rev, s_v),
    # then leaving v on the OTHER sheet along d_last_rev is (d_last_rev, s_v ^ 1) = twin_c[x] ^ 1!!
    # Check it's a closed loop of length 2*(number of segments of e)!
    edges_ids = sorted(set(pm.dart_edge))
    bv_set = set(branch_verts)
    lifts = {}
    for e in edges_ids:
        # find a dart of edge e whose tail is in bv_set
        d0 = next(d for d in range(nd) if pm.dart_edge[d] == e and pm.vert_of[d] in bv_set)
        x = 2*d0 + 0
        cyc = []
        while True:
            cyc.append(x)
            y = twin_c[x] # arrives at head of x (so tail of y is head of x)
            v_head = pm.vert_of[y >> 1]
            if v_head in bv_set:
                # bounce back on OTHER sheet!
                x = y ^ 1
            else:
                # crossing vertex (degree 4): go straight through!
                x = rho_c[rho_c[y]]
            if x == 2*d0 + 0:
                break
        lifts[e] = cyc

    # Compute EXACT algebraic intersection number <tilde_e, tilde_f> on the oriented surface Sigma_g!
    # Using our combinatorial ribbon-graph formula (exact for ANY two closed walks on an oriented map!):
    # At every vertex w of Sigma_g (a cycle of rho_c in CCW order), if walk A arrives via dart a_in and leaves via a_out,
    # and walk B arrives via b_in and leaves via b_out (all 4 darts distinct, since e != f!):
    # Look at the CCW cyclic order of (a_in, a_out, b_in, b_out) around w!
    # Wait:
    #   - If (a_in, b_in, a_out, b_out) is in CCW order: B enters from the RIGHT of A and exits to the LEFT of A -> sign +1!
    #   - If (a_in, b_out, a_out, b_in) is in CCW order: B enters from the LEFT of A and exits to the RIGHT of A -> sign -1!
    #   - Otherwise (a_in, a_out not separated by b_in, b_out): sign 0!
    # Build cyclic position around each vertex of Sigma_g!
    vert_c = [-1]*nc
    pos_c = [0]*nc
    v_deg_c = []
    for x0 in range(nc):
        if vert_c[x0] != -1: continue
        vid = len(v_deg_c); x = x0; k = 0
        while vert_c[x] == -1:
            vert_c[x] = vid; pos_c[x] = k; k += 1; x = rho_c[x]
        v_deg_c.append(k)

    def cross_sign_at_vertex(a_in, a_out, b_in, b_out):
        # All 4 darts must have the same tail vertex and be distinct!
        assert vert_c[a_in] == vert_c[a_out] == vert_c[b_in] == vert_c[b_out]
        if len({a_in, a_out, b_in, b_out}) < 4:
            raise ValueError("Shared dart!")
        L = v_deg_c[vert_c[a_in]]
        pa1, pa2, pb1, pb2 = pos_c[a_in], pos_c[a_out], pos_c[b_in], pos_c[b_out]
        # Shift so pa1 == 0
        qa2 = (pa2 - pa1) % L
        qb1 = (pb1 - pa1) % L
        qb2 = (pb2 - pa1) % L
        # CCW from a_in (0) to a_out (qa2): darts with 0 < q < qa2 are on the RIGHT of A (wait: let's check sign!)
        # If a_in points South (0), a_out points North (qa2): CCW from South to North goes EAST (right of S->N)!
        # So if b_in is in (0, qa2) (East/Right) and b_out is in (qa2, L) (West/Left): B crosses A from Right to Left (+1)!
        in_right = (0 < qb1 < qa2)
        out_right = (0 < qb2 < qa2)
        if in_right and not out_right: return +1
        if not in_right and out_right: return -1
        return 0

    # Collect visits (v_c, d_in, d_out) for each lift!
    visits = {}
    for e, cyc in lifts.items():
        vs = {}
        L = len(cyc)
        for i in range(L):
            d_in = twin_c[cyc[i]]
            d_out = cyc[(i + 1) % L]
            w = vert_c[d_in]
            assert w == vert_c[d_out]
            vs.setdefault(w, []).append((d_in, d_out))
        visits[e] = vs

    m = len(edges_ids)
    M = [[0]*m for _ in range(m)]
    for i, e in enumerate(edges_ids):
        for j, f in enumerate(edges_ids):
            if i == j: continue
            tot = 0
            for w in set(visits[e].keys()) & set(visits[f].keys()):
                for (a_in, a_out) in visits[e][w]:
                    for (b_in, b_out) in visits[f][w]:
                        tot += cross_sign_at_vertex(a_in, a_out, b_in, b_out)
            M[i][j] = tot
    return M, g

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
for name, idx in [("C_6 Type I (#0)", 0), ("C_6 Type II (#1)", 1), ("C_6 Type III (#5)", 5)]:
    ps = lines[idx][:6]; full_s = lines[idx][6]
    rho0, v_darts = build_c6_map(ps, full_s)
    pm0 = PlanarMap(rho0, [d ^ 1 for d in range(48)], [d >> 3 for d in range(48)])
    bverts = [pm0.vert_of[d1] for (d1, _) in v_darts]
    M, g = compute_double_cover_matrix(pm0, bverts)
    Mat = Matrix(M)
    print(f"\n=== {name} (g={g}, 2g={2*g}) ===")
    for row in M:
        print(" ", " ".join(f"{x:+2d}" for x in row))
    print(f"  rank = {Mat.rank()}, det = {Mat.det()}, nullspace = {[list(v) for v in Mat.nullspace()]}")
    # Also test branching over 4 vertices (2g=2) or 6 verts + 2 faces (2g=6)!
    # Wait: test branching over ONLY {v0,v1,v2,v3,v4,v5} vs adding 2 faces?
    # Better: check Smith normal form of M!
    from sympy.matrices.normalforms import smith_normal_form
    snf = smith_normal_form(Mat)
    print(f"  SNF diag = {[snf[i,i] for i in range(6)]}")
