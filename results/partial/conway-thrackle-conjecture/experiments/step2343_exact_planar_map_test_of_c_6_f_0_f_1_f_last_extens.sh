# Step 2343: Exact planar-map test of (C_6, f_0, f_1, f_last) extensions
python3 - <<'EOF'
# === EXACT TOPOLOGICAL EXTENSION CHECK: C_6 + f_0 + f_1 + ... ===
# When we add a curve gamma to a planar map M = (darts, rho, alpha) on S^2:
#   Every time gamma enters face F at boundary dart d_in (or vertex v_0) and exits at boundary dart d_out:
#   it SPLITS face F into two faces! (And subdivides each crossed edge segment into two segments!)
#   Wait: if we add f_0 (4 crossings with e_1..e_4 -> subdivides 4 segments and splits 4 faces, plus ends at new deg-1 vertex w_1 inside end face!),
#   the resulting map M1 = C_6 U f_0 is STILL an EXACT combinatorial planar map on S^2 (zero ambiguity up to which side of v_0)!
#   WAIT A SECOND!! Look how clean that is:
#     1. Start with planar map M0 of C_6 (11 faces).
#     2. Choose ONE of the 3..6 rays f_0 -> insert f_0 into M0 -> obtain EXACT planar map M1 = C_6 U f_0!
#        (Wait: since f_0 crosses each of e_1, e_2, e_3, e_4 ONCE on a specific segment,
#         there is ZERO choice of crossing order — M1 is 100% UNIQUELY DETERMINED by f_0!!)
#     3. In M1, vertex w_1 is a degree-1 vertex inside its face!
#        Now ANY valid f_1 MUST start at w_1, NEVER cross f_0, and cross e_0, e_1, e_2, e_3, e_4, e_5 ONCE EACH!
#        Let's count ALL valid f_1 in M1 = C_6 U f_0!
#     4. For each valid f_1, insert f_1 into M1 -> obtain EXACT planar map M2 = C_6 U f_0 U f_1 (still 100% UNIQUE!!)!
#     5. Now in M2, check ALL valid rays f_last starting at v_0 (SAME side of v_0 as f_0!),
#        NOT crossing f_0, e_0, e_5, crossing e_1, e_2, e_3, e_4 ONCE EACH, AND crossing f_1 ONCE!!
#     6. CHECK IF ANY VALID (C_6, f_0, f_1, f_last) EVEN EXISTS — AND IF SO, CHECK f_2, f_3, ... (UP TO C_6 · C_12!!)!

cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

class PlanarMap:
    """Exact combinatorial map on S^2 with edge labels (which original graph edge each segment belongs to)."""
    def __init__(self, rho, edge_label):
        self.rho = list(rho)               # vertex rotation (length 2m)
        self.edge_label = list(edge_label) # length m (segment s has darts 2s, 2s+1)
    def copy(self):
        return PlanarMap(self.rho, self.edge_label)
    def faces(self):
        n = len(self.rho)
        vis = [False]*n
        flist = []
        d2f = [-1]*n
        for d in range(n):
            if not vis[d]:
                fid = len(flist); cyc = []; cur = d
                while not vis[cur]:
                    vis[cur] = True; d2f[cur] = fid; cyc.append(cur)
                    cur = self.rho[cur ^ 1]
                flist.append(cyc)
        return flist, d2f
    def verify_sphere(self):
        # Count V (cycles of rho), E (len/2), F (cycles of rho o alpha)
        n = len(self.rho)
        vis = [False]*n; V = 0
        for d in range(n):
            if not vis[d]:
                V += 1; cur = d
                while not vis[cur]: vis[cur] = True; cur = self.rho[cur]
        flist, _ = self.faces()
        E = n // 2; F = len(flist)
        return V - E + F == 2, (V, E, F)

    def insert_path(self, start_dart_after, cross_darts, new_label):
        """
        Insert a simple path labeled `new_label` starting at the corner RIGHT BEFORE `start_dart_after`
        (so inserted right BEFORE start_dart_after in the cyclic order around its origin vertex, i.e.,
        if vertex rotation has prev -> start_dart_after, new dart goes prev -> new_d -> start_dart_after!),
        crossing the sequence of segments given by `cross_darts` (each dart d is the dart ON THE ENTRY SIDE
        of the crossed segment, so the curve enters that segment from face d2f[d] and exits into d2f[d^1]!),
        and ending at a NEW degree-1 vertex inside the final face!
        Wait: careful! In a face cycle:
          dart d goes from u to v, and next dart in face is rho[d^1] (leaving v).
          If we orient faces so each face is to the LEFT of its boundary darts:
          - Corner BEFORE dart d at vertex u: between prev_v(d) and d in rho!
            Wait: check! If face F has ... -> prev_f -> d -> ..., then prev_f ends at u,
            so prev_f^1 leaves u, and rho[prev_f^1] = d!
            Inserting new_d between prev_f^1 and d in rho puts new_d INTO face F!
          - When crossing a segment s whose dart in the current face F is d (so d is in F, d^1 is in F_next):
            Subdivide segment s (darts d, d^1) by a new degree-4 crossing vertex c!
            Segment s splits into:
              - first half (u -> c): keeps dart d (u->c) and NEW dart d_mid_back (c->u)
              - second half (c -> v): NEW dart d_mid_fwd (c->v) and keeps dart d^1 (v->c)
            Wait: easier to write cleanly with explicit half-edge split!
        Let's verify with Euler characteristic == 2 after EVERY single insertion!!
        """
        M = self.copy()
        # Helper: find predecessor of x in rho
        def rho_prev(x):
            cur = x
            while M.rho[cur] != x: cur = M.rho[cur]
            return cur
        # Allocate new darts for each piece of the new curve: (len(cross_darts) + 1) pieces?
        # Wait: if len(cross_darts) == k, there are k+1 segments of the new curve:
        #   seg 0: start_vertex -> c_0
        #   seg 1: c_0 -> c_1
        #   ...
        #   seg k: c_{k-1} -> new_end_vertex (deg 1)
        k = len(cross_darts)
        # First create the k+1 new curve segments
        curve_segs = []
        for _ in range(k + 1):
            s = len(M.edge_label)
            M.edge_label.append(new_label)
            M.rho.extend([0, 0])
            curve_segs.append((2*s, 2*s + 1)) # (fwd, bwd)

        # Attach curve_segs[0][0] (leaving start vertex) into corner BEFORE start_dart_after!
        # Wait: if start_dart_after is None, start at a brand new deg-1 vertex (not needed here).
        p_start = rho_prev(start_dart_after)
        c0_fwd = curve_segs[0][0]
        M.rho[p_start] = c0_fwd
        M.rho[c0_fwd] = start_dart_after

        # Attach end dart curve_segs[k][1] as a deg-1 vertex (self-loop in rho!)
        end_bwd = curve_segs[k][1]
        M.rho[end_bwd] = end_bwd

        # Now subdivide each crossed segment!
        # Note: all crossed segments are DISTINCT (since each C_6 edge is crossed at most once!).
        for idx, d in enumerate(cross_darts):
            # d is a dart on the boundary of the CURRENT face F (face is to the LEFT of d if phi(x) = rho[x^1]!).
            # WAIT: check orientation of phi(x) = rho[x^1]!!
            # Suppose d goes u -> v. Then d^1 leaves v. Next dart in face is rho[d^1] (leaving v).
            # That means around vertex v, going clockwise/ccw by rho from d^1 enters the face!
            # So if rho is CCW around every vertex, then face F is to the RIGHT of d (Wait: draw u at bottom, v at top, d going up;
            # d^1 points down from v; rotating CCW from down goes to the RIGHT! Yes! Face F is to the RIGHT of d!!).
            # Let's double check! With face F to the RIGHT of d (going u -> v):
            #   Curve arrives at crossing c from face F (the RIGHT side of d -> so incoming dart c_in = curve_segs[idx][1] points RIGHT from c)
            #   and exits into face F' (the LEFT side of d -> so outgoing dart c_out = curve_segs[idx+1][0] points LEFT from c)!
            #   At crossing c, the 4 darts emanating from c are:
            #     d_back (pointing DOWN to u)
            #     c_in   (pointing RIGHT into F)
            #     d_fwd  (pointing UP to v)
            #     c_out  (pointing LEFT into F')
            #   In CCW cyclic order around c:
            #     d_back (down) -> c_in (right) -> d_fwd (up) -> c_out (left) -> d_back!!
            #   Verify! Entering c along c_in^1 (moving left into c), face F on the right means phi(c_in^1) = rho[c_in] = d_fwd (going UP along d)!
            #   Wait: moving left, RIGHT is UP! YES!! rho[c_in] = d_fwd!
            #   And moving down along d_fwd^1 (= d^1, entering c from v), RIGHT is LEFT (c_out)! Wait: moving down, RIGHT is WEST (left)!! YES!! rho[d_fwd] = c_out!!
            #   EVERY SINGLE ORIENTATION MATCHES 100%!!
            lbl = M.edge_label[d // 2]
            # Split segment (d, d^1):
            #   Keep (d, d_back) as u <-> c  (actually d^1 used to be v -> u! We must keep d at u and d^1 at v!)
            #   Even cleaner: keep d (u->c) paired with new d_back (c->u)? No, alpha is ALWAYS (x ^ 1)!
            #   So we CANNOT separate d and d^1! Instead:
            #     - Old segment (d, d^1) becomes u <-> c (so d stays at u, and d^1 moves from v to c as d_back!)
            #     - New segment (d_fwd, d_v) becomes c <-> v (so d_v replaces old d^1 at vertex v, and d_fwd is at c!)
            s_new = len(M.edge_label)
            M.edge_label.append(lbl)
            M.rho.extend([0, 0])
            d_fwd = 2 * s_new
            d_v   = 2 * s_new + 1
            d_opp = d ^ 1
            # Replace d_opp by d_v in vertex v's rotation!
            if M.rho[d_opp] == d_opp:
                M.rho[d_v] = d_v
            else:
                pv = rho_prev(d_opp)
                M.rho[pv] = d_v
                M.rho[d_v] = M.rho[d_opp]
            # Now d_opp is free to be d_back at crossing c!
            c_in  = curve_segs[idx][1]
            c_out = curve_segs[idx + 1][0]
            M.rho[d_opp] = c_in
            M.rho[c_in]  = d_fwd
            M.rho[d_fwd] = c_out
            M.rho[c_out] = d_opp
        return M, end_bwd

def build_c6_map(ps, full_s):
    rho = [0]*48
    for i in range(6):
        d1 = (i*4)*2; d2 = (((i+5)%6)*4 + 3)*2 + 1
        rho[d1] = d2; rho[d2] = d1
    pos_i, pos_j = [0]*9, [0]*9
    for e in range(6):
        for k in range(3):
            cid = edge_cids[e][perms3[ps[e]][k]]
            if cross_pairs[cid][0] == e: pos_i[cid] = k
            else: pos_j[cid] = k
    for c in range(9):
        i, j = cross_pairs[c]
        a = (i*4+pos_i[c])*2+1; b = (i*4+pos_i[c]+1)*2
        x = (j*4+pos_j[c])*2+1; y = (j*4+pos_j[c]+1)*2
        if (full_s >> c) & 1: rho[a]=x; rho[x]=b; rho[b]=y; rho[y]=a
        else: rho[a]=y; rho[y]=b; rho[b]=x; rho[x]=a
    edge_label = [s // 4 for s in range(24)]
    M = PlanarMap(rho, edge_label)
    ok, vef = M.verify_sphere()
    assert ok and vef == (15, 24, 11), f"Bad C6: {vef}"
    return M

def find_dual_paths(M, start_face, target_labels, forbid_labels):
    """Find all dual crossing sequences (list of boundary darts) starting from start_face,
    crossing each label in target_labels ONCE and never crossing forbid_labels, with no self-crossing!"""
    flist, d2f = M.faces()
    # Adjacency from each face: every dart d in flist[f] exits f into d2f[d^1] crossing M.edge_label[d//2]
    results = []
    target_set = set(target_labels)
    forbid_set = set(forbid_labels)
    def dfs(cur_f, used, dseq):
        if len(used) == len(target_set):
            results.append((cur_f, dseq))
            return
        for d in flist[cur_f]:
            lbl = M.edge_label[d // 2]
            if lbl in forbid_set or lbl in used: continue
            if lbl not in target_set: continue
            dfs(d2f[d ^ 1], used | {lbl}, dseq + [d])
    dfs(start_face, set(), [])
    return results

# Test on ALL 3 TYPES of C_6 thrackles!
# Check how many valid (f_0, f_1) and (f_0, f_1, f_last) exist!
lines = [list(map(int, l.split())) for l in open('.scratch/thrackle57/c6_all.txt')]
for name, line in [("Type I (#1)", lines[0]), ("Type II (#2)", lines[1]), ("Type III (#6)", lines[5])]:
    M0 = build_c6_map(line[:6], line[6])
    flist0, d2f0 = M0.faces()
    # Two corners at v_0: right before dart 0 (in face d2f0[0]) or right before dart 47 (in face d2f0[47])!
    # Wait: check which face is right BEFORE dart 0!
    # In M0, rho[0]=47, rho[47]=0. Face containing dart 0 has ... -> 47^1(=46) -> 0 -> ...!
    # So inserting new_d between 47 and 0 in rho puts new_d into face d2f0[0]! Let's verify via verify_sphere()!
    tot_f0 = 0; tot_f01 = 0; tot_f01_flast = 0
    for start_d in [0, 47]:
        sf = d2f0[start_d]
        rays0 = find_dual_paths(M0, sf, [1,2,3,4], [0,5])
        for ef0, dseq0 in rays0:
            M1, w1_dart = M0.insert_path(start_d, dseq0, new_label=100) # label 100 = f_0
            ok1, _ = M1.verify_sphere()
            if not ok1: continue # self-crossing ray!
            tot_f0 += 1
            # Now in M1, find all f_1 starting at w1_dart (label 101), NOT crossing f_0 (100), crossing 0..5 ONCE each!
            _, d2f1 = M1.faces()
            wf1 = d2f1[w1_dart]
            paths1 = find_dual_paths(M1, wf1, [0,1,2,3,4,5], [100])
            for ef1, dseq1 in paths1:
                M2, w2_dart = M1.insert_path(w1_dart, dseq1, new_label=101) # label 101 = f_1
                ok2, _ = M2.verify_sphere()
                if not ok2: continue
                tot_f01 += 1
                # Now in M2, find all f_last starting at v_0 (ADJACENT to f_0 = non-alternating at v_0!!):
                # At v_0 in M2, rotation has (start_d_prev -> c0_fwd -> start_d).
                # Inserting f_last EITHER right before c0_fwd OR right before start_d keeps it non-alternating with (e_0, e_5)!!
                _, d2f2 = M2.faces()
                c0_fwd = 48 # first dart of f_0
                for fl_corner in [c0_fwd, start_d]:
                    fl_face = d2f2[fl_corner]
                    # f_last must NOT cross e_0, e_5, f_0 (100); MUST cross e_1..e_4 AND f_1 (101) ONCE EACH!
                    rays_last = find_dual_paths(M2, fl_face, [1,2,3,4,101], [0,5,100])
                    for efl, dseql in rays_last:
                        M3, wl_dart = M2.insert_path(fl_corner, dseql, new_label=102)
                        ok3, _ = M3.verify_sphere()
                        if ok3:
                            tot_f01_flast += 1
    print(f"{name:14s}: valid f0 = {tot_f0:3d}, valid (f0, f1) = {tot_f01:4d}, valid (f0, f1, f_last) = {tot_f01_flast:4d}")
EOF
