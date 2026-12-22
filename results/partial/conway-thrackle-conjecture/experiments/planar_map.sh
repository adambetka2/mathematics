python3 - <<'EOF'
cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

class PlanarMap:
    def __init__(self, rho, edge_label):
        self.rho = list(rho)
        self.edge_label = list(edge_label)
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
        M = self.copy()
        def rho_prev(x):
            cur = x
            while M.rho[cur] != x: cur = M.rho[cur]
            return cur
        k = len(cross_darts)
        curve_segs = []
        for _ in range(k + 1):
            s = len(M.edge_label)
            M.edge_label.append(new_label)
            M.rho.extend([0, 0])
            curve_segs.append((2*s, 2*s + 1))

        p_start = rho_prev(start_dart_after)
        c0_fwd = curve_segs[0][0]
        M.rho[p_start] = c0_fwd
        M.rho[c0_fwd] = start_dart_after

        end_bwd = curve_segs[k][1]
        M.rho[end_bwd] = end_bwd

        for idx, d in enumerate(cross_darts):
            lbl = M.edge_label[d // 2]
            s_new = len(M.edge_label)
            M.edge_label.append(lbl)
            M.rho.extend([0, 0])
            d_fwd = 2 * s_new
            d_v   = 2 * s_new + 1
            d_opp = d ^ 1
            if M.rho[d_opp] == d_opp:
                M.rho[d_v] = d_v
            else:
                pv = rho_prev(d_opp)
                M.rho[pv] = d_v
                M.rho[d_v] = M.rho[d_opp]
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
    flist, d2f = M.faces()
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

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle57/c6_all.txt')]
for name, line in [("Type I (#1)", lines[0]), ("Type II (#2)", lines[1]), ("Type III (#6)", lines[5])]:
    M0 = build_c6_map(line[:6], line[6])
    flist0, d2f0 = M0.faces()
    tot_f0 = 0; tot_f01 = 0; tot_f01_flast = 0
    for start_d in [0, 47]:
        sf = d2f0[start_d]
        rays0 = find_dual_paths(M0, sf, [1,2,3,4], [0,5])
        for ef0, dseq0 in rays0:
            M1, w1_dart = M0.insert_path(start_d, dseq0, new_label=100)
            ok1, _ = M1.verify_sphere()
            if not ok1: continue
            tot_f0 += 1
            _, d2f1 = M1.faces()
            wf1 = d2f1[w1_dart]
            paths1 = find_dual_paths(M1, wf1, [0,1,2,3,4,5], [100])
            for ef1, dseq1 in paths1:
                M2, w2_dart = M1.insert_path(w1_dart, dseq1, new_label=101)
                ok2, _ = M2.verify_sphere()
                if not ok2: continue
                tot_f01 += 1
                _, d2f2 = M2.faces()
                c0_fwd = 48
                for fl_corner in [c0_fwd, start_d]:
                    fl_face = d2f2[fl_corner]
                    rays_last = find_dual_paths(M2, fl_face, [1,2,3,4,101], [0,5,100])
                    for efl, dseql in rays_last:
                        M3, wl_dart = M2.insert_path(fl_corner, dseql, new_label=102)
                        ok3, _ = M3.verify_sphere()
                        if ok3:
                            tot_f01_flast += 1
    print(f"{name:14s}: valid f0 = {tot_f0:3d}, valid (f0, f1) = {tot_f01:4d}, valid (f0, f1, f_last) = {tot_f01_flast:4d}")
EOF
