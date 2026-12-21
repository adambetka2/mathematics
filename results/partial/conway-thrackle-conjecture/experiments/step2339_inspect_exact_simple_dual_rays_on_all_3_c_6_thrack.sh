# Step 2339: Inspect exact simple dual rays on all 3 C_6 thrackle types
python3 - <<'EOF'
# === ANALYZE NON-CROSSING RAY PAIRS (f_0, f_last) AND FIRST BOUNDED EDGE f_1 ON ALL 3 TYPES OF C_6 THRACKLES! ===
cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def get_rho(ps, full_s):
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
    return rho

def check_c6_extension(name, ps, full_s):
    rho = get_rho(ps, full_s)
    vis = [False]*48; faces = []; d2f = [-1]*48
    for d in range(48):
        if not vis[d]:
            fid = len(faces); cyc = []; cur = d
            while not vis[cur]:
                vis[cur] = True; d2f[cur] = fid; cyc.append(cur)
                cur = rho[cur ^ 1]
            faces.append(cyc)
    # Build face cyclic order of boundary segments!
    # In face fid, darts appear in exact cyclic order faces[fid]!
    # Segment id for dart d is d // 2 (in 0..23), belonging to edge (d // 2) // 4!
    # Wait: a dual curve passing through face F enters at boundary dart d_in (crossing seg d_in//2)
    # and exits at boundary dart d_out (crossing seg d_out//2) (or starts/ends at v_0 corner or an interior vertex w!).
    # Two dual curves inside the SAME face F (which is a topological disk!) cross ODD/EVEN times
    # purely determined by whether their boundary endpoints INTERLEAVE on the cyclic boundary of F!!
    # Specifically, two simple arcs in disk F with disjoint endpoints on ∂F can be drawn disjointly
    # IFF their endpoints do NOT alternate on ∂F! (And if they cross once, they MUST alternate or cross inside F!)
    # Even better: when two curves cross the SAME segment seg_id, we can choose their crossing order along seg_id,
    # UNLESS they share a face where their endpoints force a crossing!
    adj = {f: [] for f in range(11)}
    for e in range(6):
        for s in range(4):
            seg = e*4 + s
            d0 = seg*2; d1 = seg*2 + 1
            f0 = d2f[d0]; f1 = d2f[d1]
            # Leaving f0 via dart d0 crosses seg into f1 arriving at dart d1!
            adj[f0].append((f1, e, seg, d0, d1))
            adj[f1].append((f0, e, seg, d1, d0))

    # Faces at v_0: v_0 is the corner between dart 0 = (e0, s0, dir0) and dart 47 = (e5, s3, dir1).
    # In face d2f[0]: dart 0 leaves v_0, preceded by alpha(rho(0)) = 47^1 = 46! So corner v_0 is between dart 46 and dart 0 in face d2f[0]!
    # In face d2f[47]: dart 47 leaves v_0, preceded by 0^1 = 1! So corner v_0 is between dart 1 and dart 47 in face d2f[47]!
    v0_faces = sorted({d2f[0], d2f[47]})

    # Enumerate ALL simple dual ray paths from v0_faces crossing {e1,e2,e3,e4} once each, never e0, e5!
    # Wait: could a simple ray path revisit a face? NO — wait: YES!! A simple curve in S^2 CAN visit the same face F
    # TWICE if it enters/exits F through different boundary segments (since each C_6 edge is crossed only once,
    # it can only revisit a face that has >= 2 distinct C_6 edges on its boundary!!)!
    # GOOD CATCH!! DO NOT RESTRICT vis_f — ONLY RESTRICT `used_e` (each edge of C_6 crossed AT MOST ONCE)!
    #Wait: can a ray re-enter the same face without self-crossing? YES, if its chords in that face don't interleave!
    target_ray = (1<<1)|(1<<2)|(1<<3)|(1<<4)
    ray_paths = []
    def dfs_ray(cur_f, used_e, path):
        if used_e == target_ray:
            ray_paths.append(path)
            return
        for nf, e, seg, d_out, d_in in adj[cur_f]:
            if e in (0, 5): continue
            if (used_e >> e) & 1: continue
            dfs_ray(nf, used_e | (1<<e), path + [(cur_f, d_out, seg, e, d_in, nf)])
    for sf in v0_faces:
        dfs_ray(sf, 0, [])

    # Check self-non-crossing of each ray path in every face it visits!
    # Also compute ALL simple 6-edge-crossing dual paths (allowing face revisits, only checking no self-crossing)!
    def is_self_simple(path, start_at_v0=False):
        # Collect chords inside each face!
        # Wait: in a face F, boundary cyclic order is faces[F] (list of darts).
        # Corner v_0 in face d2f[0] sits right before dart 0 (between 46 and 0).
        # Corner v_0 in face d2f[47] sits right before dart 47 (between 1 and 47).
        # A path traverses: start -> d_out_0, then (d_in_0 -> d_out_1), ..., then d_in_{k-1} -> end!
        # Since every segment is crossed at most once (each edge e crossed at most once!), ALL d_in, d_out are DISTINCT darts!
        # Two chords (a, b) and (c, d) on a circle cross iff they strictly alternate!
        by_face = {}
        for idx_step in range(len(path) - 1):
            f = path[idx_step][5]
            d_in = path[idx_step][4]
            d_out = path[idx_step+1][1]
            by_face.setdefault(f, []).append((d_in, d_out))
        if start_at_v0 and len(path) > 0:
            sf = path[0][0]
            # Place v_0 at index -0.5 before dart 0 (if sf==d2f[0]) or dart 47 (if sf==d2f[47])
            v0_anchor = 0 if sf == d2f[0] else 47
            by_face.setdefault(sf, []).append((('v0', v0_anchor), path[0][1]))
        # Check no two chords in the same face strictly alternate!
        for f, chords in by_face.items():
            if len(chords) <= 1: continue
            cyc = faces[f]
            pos_map = {d: float(i) for i, d in enumerate(cyc)}
            def get_pos(x):
                if isinstance(x, tuple) and x[0] == 'v0':
                    return pos_map[x[1]] - 0.5
                return pos_map[x]
            pts = []
            for a, b in chords:
                pa, pb = get_pos(a), get_pos(b)
                if pa > pb: pa, pb = pb, pa
                pts.append((pa, pb))
            for i in range(len(pts)):
                for j in range(i+1, len(pts)):
                    a, b = pts[i]; c, d = pts[j]
                    if (a < c < b < d) or (c < a < d < b):
                        return False
        return True

    valid_rays = [p for p in ray_paths if is_self_simple(p, start_at_v0=True)]
    by_sf = {}
    for p in valid_rays:
        sf = p[0][0]; ef = p[-1][5]
        by_sf.setdefault(sf, []).append((ef, [step[3] for step in p], [step[2] for step in p]))
    print(f"\n=== {name}: face_sizes={sorted(len(f) for f in faces)}, v0_faces={v0_faces} ===")
    for sf in v0_faces:
        rs = by_sf.get(sf, [])
        ends = sorted(set(x[0] for x in rs))
        print(f"  Start face {sf} (size {len(faces[sf])}): {len(rs)} simple rays (even allowing face revisits!) -> end faces {ends}")
        for ef, eseq, sseq in rs[:6]:
            print(f"    -> end face {ef} (size {len(faces[ef])}): edge_order={eseq}, segs={sseq}")

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle57/c6_all.txt')]
check_c6_extension("Type I  (#1)", lines[0][:6], lines[0][6])
check_c6_extension("Type II (#2)", lines[1][:6], lines[1][6])
check_c6_extension("Type III(#6)", lines[5][:6], lines[5][6])
EOF
