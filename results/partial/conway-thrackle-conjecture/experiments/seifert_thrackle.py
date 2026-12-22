cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def analyze_seifert_bipartite(name, n_verts, edges, colors, orders, signs):
    m = len(edges)
    pos = {}
    for e in range(m):
        for k, f in enumerate(orders[e]):
            pos[(e, f)] = k

    def next_seg(e, k):
        if k == len(orders[e]):
            return None
        f = orders[e][k]
        return (f, pos[(f, e)] + 1)

    visited = set()
    paths = []
    for e in range(m):
        cur = (e, 0)
        seq = []
        while cur is not None:
            visited.add(cur)
            seq.append(cur)
            cur = next_seg(*cur)
        end_e = seq[-1][0]
        a_v = edges[e][0] if colors[edges[e][0]] == 0 else edges[e][1]
        b_v = edges[end_e][0] if colors[edges[end_e][0]] == 1 else edges[end_e][1]
        paths.append((a_v, b_v, e, end_e, len(seq)))

    circles = []
    for e in range(m):
        for k in range(len(orders[e]) + 1):
            if (e, k) not in visited:
                cur = (e, k)
                cyc = []
                while cur not in visited:
                    visited.add(cur)
                    cyc.append(cur)
                    cur = next_seg(*cur)
                circles.append(cyc)

    sign_sum = sum(signs.values())
    print(f"=== {name} ===")
    print(f"  Paths ({len(paths)}): {[(a,b,L) for (a,b,_,_,L) in paths]}")
    print(f"  Seifert circles: {len(circles)}, lengths: {[len(c) for c in circles]}")
    for ci, cyc in enumerate(circles):
        es = [e for (e, _) in cyc]
        print(f"    circle {ci} (len={len(cyc)}): edges={es}")
    print(f"  Sum of A->B crossing signs = {sign_sum:+d} (out of {len(signs)} crossings)")
    h_edges = [(a, b) for (a, b, _, _, _) in paths]
    print(f"  Planar smoothed graph H(D) edges: {h_edges}")

lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
c6_edges = [(i, (i+1)%6) for i in range(6)]
c6_colors = [i % 2 for i in range(6)]
for name, idx in [("C_6 Type I (#0)", 0), ("C_6 Type II (#1)", 1), ("C_6 Type III (#5)", 5)]:
    ps = lines[idx][:6]; full_s = lines[idx][6]
    orders = []
    for e in range(6):
        ord_raw = [cross_pairs[edge_cids[e][perms3[ps[e]][k]]][1] if cross_pairs[edge_cids[e][perms3[ps[e]][k]]][0] == e
                   else cross_pairs[edge_cids[e][perms3[ps[e]][k]]][0] for k in range(3)]
        if e % 2 == 1:
            ord_raw = list(reversed(ord_raw))
        orders.append(ord_raw)
    signs = {}
    for c, (i, j) in enumerate(cross_pairs):
        raw_s = 1 if ((full_s >> c) & 1) else -1
        signs[(i, j)] = ((-1)**(i+j)) * raw_s
    analyze_seifert_bipartite(name, 6, c6_edges, c6_colors, orders, signs)
