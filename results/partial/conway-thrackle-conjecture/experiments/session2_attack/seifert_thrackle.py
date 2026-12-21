# Compute the EXACT A->B Seifert smoothing of ALL 8 spherical C_6 thrackles (Types I, II, III)!
# Also compute the exact Seifert smoothing of C_8 thrackles (found via Z3) and C_6 + P_5!

cross_pairs = [(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
edge_cids = [[0,1,2],[3,4,5],[0,6,7],[1,3,8],[2,4,6],[5,7,8]]
perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def analyze_seifert_bipartite(name, n_verts, edges, colors, orders, signs):
    """
    edges: list of (u, v) where we reorient every edge to go A -> B (color[u]=0, color[v]=1)!
    orders[e]: list of edges crossed by e in order from A-endpoint to B-endpoint!
    signs[(a,b)] (a<b): +1 if b (oriented A->B) crosses a (oriented A->B) from right to left, else -1.
    """
    m = len(edges)
    # Build segments along each A->B oriented edge e:
    # seg (e, k) for k = 0 .. len(orders[e]):
    #   starts at A-end (if k=0) or crossing (e, orders[e][k-1])
    #   ends at B-end (if k=len(orders[e])) or crossing (e, orders[e][k])
    # At crossing c = (e, f) (e < f):
    #   incoming segments: (e, pos_e) and (f, pos_f)
    #   outgoing segments: (e, pos_e+1) and (f, pos_f+1)
    # In the UNIQUE A->B orientation-preserving Seifert smoothing:
    #   incoming (e, pos_e) ALWAYS turns into outgoing (f, pos_f+1),
    #   incoming (f, pos_f) ALWAYS turns into outgoing (e, pos_e+1)!
    # WAIT A SECOND!! Check that!!
    # Regardless of sign +1 or -1, the two incoming darts are adjacent in cyclic order,
    # and the two outgoing darts are adjacent! Turning without crossing ALWAYS sends:
    #   in_e -> out_f  AND  in_f -> out_e !!
    # (Whether it turns LEFT or RIGHT is recorded by the sign sigma(e, f)!)
    pos = {}
    for e in range(m):
        for k, f in enumerate(orders[e]):
            pos[(e, f)] = k

    # Follow every directed segment (e, k) -> next segment!
    def next_seg(e, k):
        if k == len(orders[e]):
            return None # arrives at B-vertex!
        f = orders[e][k]
        return (f, pos[(f, e)] + 1)

    visited = set()
    paths = []
    # Trace from every A-vertex outgoing edge (e, 0)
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

    # Remaining unvisited segments form CLOSED SEIFERT CIRCLES!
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

    # Compute the permutation of B-endpoints induced by paths, and H(D) cycle decomposition!
    # Also compute sum of bridge signs!
    sign_sum = sum(signs.values())
    print(f"=== {name} ===")
    print(f"  Paths ({len(paths)}): {[(a,b,L) for (a,b,_,_,L) in paths]}")
    print(f"  Seifert circles: {len(circles)}, lengths: {[len(c) for c in circles]}")
    for ci, cyc in enumerate(circles):
        # edges visited by this Seifert circle
        es = [e for (e, _) in cyc]
        print(f"    circle {ci} (len={len(cyc)}): edges={es}")
    print(f"  Sum of A->B crossing signs = {sign_sum:+d} (out of {len(signs)} crossings)")
    # Check H(D) graph edges:
    h_edges = [(a, b) for (a, b, _, _, _) in paths]
    print(f"  Planar smoothed graph H(D) edges: {h_edges}")

# Run on all 3 types of C_6!
lines = [list(map(int, l.split())) for l in open('.scratch/thrackle_attack/c6_all.txt')]
c6_edges = [(i, (i+1)%6) for i in range(6)]
c6_colors = [i % 2 for i in range(6)] # 0=A, 1=B
for name, idx in [("C_6 Type I (#0)", 0), ("C_6 Type II (#1)", 1), ("C_6 Type III (#5)", 5)]:
    ps = lines[idx][:6]; full_s = lines[idx][6]
    # Note: in c6_all.txt, edge e goes e -> (e+1)%6.
    # For even e, e is A -> B (keep order!). For odd e, e is B -> A (REVERSE order!).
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
