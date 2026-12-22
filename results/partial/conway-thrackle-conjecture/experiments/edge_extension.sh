python3 - <<'EOF'
import time


cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

class PlanarMap:
    __slots__ = ('rho', 'edge_label')
    def __init__(self, rho, edge_label):
        self.rho = list(rho)
        self.edge_label = list(edge_label)
    def copy(self):
        return PlanarMap(self.rho, self.edge_label)
    def faces(self):
        rho = self.rho; n = len(rho)
        vis = [False]*n; flist = []; d2f = [-1]*n
        for d in range(n):
            if not vis[d]:
                fid = len(flist); cyc = []; cur = d
                while not vis[cur]:
                    vis[cur] = True; d2f[cur] = fid; cyc.append(cur)
                    cur = rho[cur ^ 1]
                flist.append(cyc)
        return flist, d2f
    def verify_sphere(self):
        rho = self.rho; n = len(rho)
        vis = [False]*n; V = 0
        for d in range(n):
            if not vis[d]:
                V += 1; cur = d
                while not vis[cur]: vis[cur] = True; cur = rho[cur]
        flist, _ = self.faces()
        return (V - (n // 2) + len(flist) == 2)

    def insert_path(self, start_dart_after, cross_darts, new_label):
        M = self.copy()
        rho = M.rho; el = M.edge_label
        def rho_prev(x):
            cur = x
            while rho[cur] != x: cur = rho[cur]
            return cur
        k = len(cross_darts)
        curve_segs = []
        for _ in range(k + 1):
            s = len(el); el.append(new_label); rho.extend([0, 0])
            curve_segs.append((2*s, 2*s + 1))
        p_start = rho_prev(start_dart_after)
        c0_fwd = curve_segs[0][0]
        rho[p_start] = c0_fwd; rho[c0_fwd] = start_dart_after
        end_bwd = curve_segs[k][1]; rho[end_bwd] = end_bwd
        for idx, d in enumerate(cross_darts):
            lbl = el[d // 2]
            s_new = len(el); el.append(lbl); rho.extend([0, 0])
            d_fwd = 2*s_new; d_v = 2*s_new + 1; d_opp = d ^ 1
            if rho[d_opp] == d_opp:
                rho[d_v] = d_v
            else:
                pv = rho_prev(d_opp); rho[pv] = d_v; rho[d_v] = rho[d_opp]
            c_in = curve_segs[idx][1]; c_out = curve_segs[idx + 1][0]
            rho[d_opp] = c_in; rho[c_in] = d_fwd; rho[d_fwd] = c_out; rho[c_out] = d_opp
        return M, end_bwd, c0_fwd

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
    return PlanarMap(rho, [s // 4 for s in range(24)])

def find_dual_paths(M, start_face, target_labels, forbid_labels, target_end_face=None):
    flist, d2f = M.faces()
    el = M.edge_label
    target_set = set(target_labels); forbid_set = set(forbid_labels)
    nt = len(target_set)
    results = []
    def dfs(cur_f, used, dseq):
        if len(used) == nt:
            if target_end_face is None or cur_f == target_end_face:
                results.append((cur_f, dseq))
            return
        for d in flist[cur_f]:
            lbl = el[d // 2]
            if lbl in forbid_set or lbl in used or lbl not in target_set: continue
            dfs(d2f[d ^ 1], used | {lbl}, dseq + [d])
    dfs(start_face, set(), [])
    return results

t0 = time.time()
lines = [list(map(int, l.split())) for l in open('.scratch/thrackle57/c6_all.txt')]
for name, line in [("Type I (#1)", lines[0]), ("Type II (#2)", lines[1]), ("Type III (#6)", lines[5])]:
    M0 = build_c6_map(line[:6], line[6])
    _, d2f0 = M0.faces()
    c_f0 = c_f0fl = c_f0fl1 = c_4edge = c_c6c6 = 0
    for start_d in [0, 47]:
        sf = d2f0[start_d]
        for _, dseq0 in find_dual_paths(M0, sf, [1,2,3,4], [0,5]):
            M1, w1_d, f0_start_d = M0.insert_path(start_d, dseq0, 10)
            if not M1.verify_sphere(): continue
            c_f0 += 1
            _, d2f1 = M1.faces()
            for fl_corner in [f0_start_d]:
                fl_f = d2f1[fl_corner]
                for _, dseql in find_dual_paths(M1, fl_f, [1,2,3,4], [0,5,10]):
                    M2, wlast_d, _ = M1.insert_path(fl_corner, dseql, 11)
                    if not M2.verify_sphere(): continue
                    c_f0fl += 1
                    _, d2f2 = M2.faces()
                    w1_f = d2f2[w1_d]
                    for _, dseq1 in find_dual_paths(M2, w1_f, [0,1,2,3,4,5,11], [10]):
                        M3, w2_d, _ = M2.insert_path(w1_d, dseq1, 12)
                        if not M3.verify_sphere(): continue
                        c_f0fl1 += 1
                        _, d2f3 = M3.faces()
                        wlast_f = d2f3[wlast_d]
                        for _, dseqp in find_dual_paths(M3, wlast_f, [0,1,2,3,4,5,10,12], [11]):
                            M4, wpen_d, _ = M3.insert_path(wlast_d, dseqp, 13)
                            if not M4.verify_sphere(): continue
                            c_4edge += 1
                            _, d2f4 = M4.faces()
                            w2_f = d2f4[w2_d]
                            for _, dseq2 in find_dual_paths(M4, w2_f, [0,1,2,3,4,5,10,11,13], [12]):
                                M5, w3_d, _ = M4.insert_path(w2_d, dseq2, 14)
                                if not M5.verify_sphere(): continue
                                _, d2f5 = M5.faces()
                                w3_f = d2f5[w3_d]; wpen_f = d2f5[wpen_d]
                                paths3 = find_dual_paths(M5, w3_f, [0,1,2,3,4,5,10,11,12], [13,14], target_end_face=wpen_f)
                                if paths3:
                                    c_c6c6 += len(paths3)
    print(f"{name:14s}: f0={c_f0:2d}, (f0,fl)={c_f0fl:3d}, (f0,fl,f1)={c_f0fl1:4d}, 4-edge(ALL 2b>=6!)={c_4edge:5d}, C6·C6={c_c6c6}")
print(f"Elapsed: {time.time()-t0:.2f}s")
EOF
