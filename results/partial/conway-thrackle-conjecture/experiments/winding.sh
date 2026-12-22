python3 - <<'EOF'
import shutil, importlib
for pkg in ['z3', 'pysat', 'scipy', 'numpy', 'sympy', 'networkx', 'ortools', 'pulp', 'cvxpy']:
    try:
        importlib.import_module(pkg)
        print("PY:", pkg, "AVAILABLE")
    except ImportError:
        pass
for bin_name in ['cadical', 'kissat', 'minisat', 'z3', 'clasp', 'glucose', 'lingeling', 'gurobi_cl', 'glpsol', 'cbc']:
    p = shutil.which(bin_name)
    if p: print("BIN:", bin_name, p)

cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def analyze_c6(name, ps, full_s):
    rho = [0]*48
    el = [s // 4 for s in range(24)]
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
    vis = [False]*48; faces = []; d2f = [-1]*48
    for d in range(48):
        if not vis[d]:
            fid = len(faces); cyc = []; cur = d
            while not vis[cur]:
                vis[cur] = True; d2f[cur] = fid; cyc.append(cur)
                cur = rho[cur ^ 1]
            faces.append(cyc)
    w = [None]*len(faces); w[0] = 0
    q = [0]
    while q:
        f = q.pop(0)
        for d in faces[f]:
            nf = d2f[d ^ 1]
            delta = 1 if (d % 2 == 0) else -1
            if w[nf] is None:
                w[nf] = w[f] + delta; q.append(nf)
            else:
                assert w[nf] == w[f] + delta, "Winding inconsistency!"
    print(f"\n=== {name} ===")
    print("Face sizes & winding numbers:")
    for fid, cyc in enumerate(faces):
        lbls = [el[d//2] for d in cyc]
        print(f"  F{fid:2d}: len={len(cyc)}, w={w[fid]:+d}, edges={lbls}")
    from collections import Counter
    pairs = Counter()
    for sf in range(len(faces)):
        def dfs(cf, used):
            if used == 63:
                pairs[(sf, cf)] += 1; return
            for d in faces[cf]:
                lbl = el[d//2]
                if not (used & (1<<lbl)):
                    dfs(d2f[d^1], used | (1<<lbl))
        dfs(sf, 0)
    print(f"Total 6-crossing dual paths (all start->end): {sum(pairs.values())}")
    by_w = Counter((w[a], w[b]) for (a,b), c in pairs.items() for _ in range(c))
    print("By (w_start, w_end):", dict(sorted(by_w.items())))
    print(f"v0 incident faces: F{d2f[0]} (w={w[d2f[0]]:+d}), F{d2f[47]} (w={w[d2f[47]]:+d})")

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle57/c6_all.txt')]
for name, idx in [("Type I (#1)", 0), ("Type II (#2)", 1), ("Type III (#6)", 5)]:
    analyze_c6(name, lines[idx][:6], lines[idx][6])
EOF
