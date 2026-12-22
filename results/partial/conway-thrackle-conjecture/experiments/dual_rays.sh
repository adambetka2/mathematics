python3 - <<'EOF'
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
    adj = {f: [] for f in range(11)}
    for e in range(6):
        for s in range(4):
            seg = e*4 + s
            d0 = seg*2; d1 = seg*2 + 1
            f0 = d2f[d0]; f1 = d2f[d1]
            adj[f0].append((f1, e, seg, d0, d1))
            adj[f1].append((f0, e, seg, d1, d0))

    v0_faces = sorted({d2f[0], d2f[47]})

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

    def is_self_simple(path, start_at_v0=False):
        by_face = {}
        for idx_step in range(len(path) - 1):
            f = path[idx_step][5]
            d_in = path[idx_step][4]
            d_out = path[idx_step+1][1]
            by_face.setdefault(f, []).append((d_in, d_out))
        if start_at_v0 and len(path) > 0:
            sf = path[0][0]
            v0_anchor = 0 if sf == d2f[0] else 47
            by_face.setdefault(sf, []).append((('v0', v0_anchor), path[0][1]))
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
