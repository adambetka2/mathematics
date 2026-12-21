#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Ultra-fast C DIMACS CNF generator for 3-edge Jordan (Case A + Case C within cycles)
// for figure-eight graphs C_a · C_b, solved directly by `z3 -dimacs`!
// Uses Tseitin encoding so every Jordan curve adds O(m) compact clauses!

#define MAXV 32
#define MAXE 32
#define MAXCL 4000000

typedef struct { int l[6]; int n; } Clause;

static int n_vars = 0;
static int *cl_buf = NULL;
static int cl_len = 0, cl_cap = 0, n_clauses = 0;

static void init_cnf() {
    n_vars = 0; cl_len = 0; n_clauses = 0;
    cl_cap = 1 << 22;
    cl_buf = (int*)malloc(cl_cap * sizeof(int));
}
static int new_var() { return ++n_vars; }
static void add_lit(int x) {
    if (cl_len + 16 >= cl_cap) { cl_cap *= 2; cl_buf = (int*)realloc(cl_buf, cl_cap * sizeof(int)); }
    cl_buf[cl_len++] = x;
}
static void add_cl2(int a, int b) { add_lit(a); add_lit(b); add_lit(0); n_clauses++; }
static void add_cl3(int a, int b, int c) { add_lit(a); add_lit(b); add_lit(c); add_lit(0); n_clauses++; }
static void add_cl4(int a, int b, int c, int d) { add_lit(a); add_lit(b); add_lit(c); add_lit(d); add_lit(0); n_clauses++; }
static void add_cl5(int a, int b, int c, int d, int e) { add_lit(a); add_lit(b); add_lit(c); add_lit(d); add_lit(e); add_lit(0); n_clauses++; }
static void add_cl6(int a, int b, int c, int d, int e, int f) { add_lit(a); add_lit(b); add_lit(c); add_lit(d); add_lit(e); add_lit(f); add_lit(0); n_clauses++; }
static void add_unit(int a) { add_lit(a); add_lit(0); n_clauses++; }

// Tseitin: z <=> (a == b)  (i.e. xnor)
static int mk_eq(int a, int b) {
    int z = new_var();
    add_cl3(-z, -a,  b);
    add_cl3(-z,  a, -b);
    add_cl3( z,  a,  b);
    add_cl3( z, -a, -b);
    return z;
}
// Implies(p, a == b): (!p | !a | b) & (!p | a | !b)
static void imp_eq(int p, int a, int b) {
    add_cl3(-p, -a,  b);
    add_cl3(-p,  a, -b);
}
// Implies(p1 & p2, a == b)
static void imp2_eq(int p1, int p2, int a, int b) {
    add_cl4(-p1, -p2, -a,  b);
    add_cl4(-p1, -p2,  a, -b);
}
// Implies(p1 & p2 & p3, a == b)
static void imp3_eq(int p1, int p2, int p3, int a, int b) {
    add_cl5(-p1, -p2, -p3, -a,  b);
    add_cl5(-p1, -p2, -p3,  a, -b);
}
// Implies(p1 & p2 & p3 & p4, a == b)
static void imp4_eq(int p1, int p2, int p3, int p4, int a, int b) {
    add_cl6(-p1, -p2, -p3, -p4, -a,  b);
    add_cl6(-p1, -p2, -p3, -p4,  a, -b);
}

static int nv, ne;
static int eu[MAXE], ev[MAXE];
static int adj[MAXE][MAXE];
static int Svar[MAXE][MAXE]; // for i < j non-adj
static int Bvar[MAXE][MAXE][MAXE]; // for f < g in non_adj[e]

static int s_lit(int a, int b) { return (a < b) ? Svar[a][b] : -Svar[b][a]; }
static int b_lit(int e, int f, int g) { return (f < g) ? Bvar[e][f][g] : -Bvar[e][g][f]; }

// Handle constant True/False literals cleanly via a dedicated TRUE_VAR!
static int TRUE_V;

static int mk_eq_c(int a, int b) {
    if (a == TRUE_V) return b;
    if (a == -TRUE_V) return -b;
    if (b == TRUE_V) return a;
    if (b == -TRUE_V) return -a;
    return mk_eq(a, b);
}

// Add one 3-arc Jordan curve:
//   arcs: e[0..2], d[0..2] (literals for dir_k), cf_mode/args
//   corners: (ca[r], cd_a[r], cb[r], cd_b[r]) for r=0..nc-1
//   verts_on_J bitmask: vj_mask
static void add_jordan(
    uint32_t vj_mask,
    int e[3], int d[3],
    int cf_type[3], int cf_p1[3], int cf_p2[3], // cf_type: 0=between(e,h,p1,p2), 1=bef(e,p1,h), 2=bef(e,h,p1), 3=TRUE
    int nc, int ca[3], int cda[3], int cb[3], int cdb[3]
) {
    int side[MAXV];
    for (int v = 0; v < nv; v++)
        side[v] = ((vj_mask >> v) & 1u) ? 0 : new_var();

    // 1. Continuation-ray endpoints at crossing corners:
    // cs = !(d_a == (d_b == s(a, b))) = -(d_a == (d_b == s(a, b)))
    for (int r = 0; r < nc; r++) {
        int t = mk_eq_c(cdb[r], s_lit(ca[r], cb[r]));
        int cs = -mk_eq_c(cda[r], t);
        int ua0 = eu[ca[r]], ua1 = ev[ca[r]];
        if (!((vj_mask >> ua1) & 1u)) imp_eq(cda[r], side[ua1], cs);
        if (!((vj_mask >> ua0) & 1u)) imp_eq(-cda[r], side[ua0], cs);
        int ub0 = eu[cb[r]], ub1 = ev[cb[r]];
        if (!((vj_mask >> ub0) & 1u)) imp_eq(cdb[r], side[ub0], cs);
        if (!((vj_mask >> ub1) & 1u)) imp_eq(-cdb[r], side[ub1], cs);
    }

    // 2. Every 4th edge h not touching verts_on_J
    for (int h = 0; h < ne; h++) {
        if (h == e[0] || h == e[1] || h == e[2]) continue;
        int u = eu[h], v = ev[h];
        if (((vj_mask >> u) & 1u) || ((vj_mask >> v) & 1u)) continue;
        int c[3], sg[3];
        for (int k = 0; k < 3; k++) {
            if (adj[h][e[k]]) { c[k] = -TRUE_V; sg[k] = -TRUE_V; }
            else {
                if (cf_type[k] == 0) c[k] = mk_eq_c(b_lit(e[k], cf_p1[k], h), b_lit(e[k], h, cf_p2[k]));
                else if (cf_type[k] == 1) c[k] = b_lit(e[k], cf_p1[k], h);
                else if (cf_type[k] == 2) c[k] = b_lit(e[k], h, cf_p1[k]);
                else c[k] = TRUE_V;
                sg[k] = mk_eq_c(d[k], s_lit(e[k], h));
            }
        }
        int su = side[u], sv = side[v];
        // 0 crossings: !c0 & !c1 & !c2 => su == sv
        imp3_eq(-c[0], -c[1], -c[2], su, sv);
        // 1 crossing:
        for (int k = 0; k < 3; k++) {
            if (adj[h][e[k]]) continue;
            int o1 = (k+1)%3, o2 = (k+2)%3;
            imp3_eq(c[k], -c[o1], -c[o2], su, -sg[k]);
            imp3_eq(c[k], -c[o1], -c[o2], sv,  sg[k]);
        }
        // 2 crossings:
        int pairs[3][3] = {{0,1,2},{0,2,1},{1,2,0}};
        for (int p = 0; p < 3; p++) {
            int i = pairs[p][0], j = pairs[p][1], k = pairs[p][2];
            if (adj[h][e[i]] || adj[h][e[j]]) continue;
            imp3_eq(c[i], c[j], -c[k], sg[i], -sg[j]);
            imp3_eq(c[i], c[j], -c[k], su, sv);
            int bij = b_lit(h, e[i], e[j]);
            imp4_eq(c[i], c[j], -c[k],  bij, su, -sg[i]);
            imp4_eq(c[i], c[j], -c[k], -bij, su, -sg[j]);
        }
        // 3 crossings:
        if (!adj[h][e[0]] && !adj[h][e[1]] && !adj[h][e[2]]) {
            int all3 = new_var(); // all3 <= c0 & c1 & c2 (actually we only need c0 & c1 & c2 => all3!)
            add_cl4(-c[0], -c[1], -c[2], all3);
            int b01 = b_lit(h, e[0], e[1]);
            int b12 = b_lit(h, e[1], e[2]);
            int b02 = b_lit(h, e[0], e[2]);
            // Order 0 < 1 < 2: b01 & b12 => sg0=-sg1, sg2=sg0, su=-sg0, sv=sg0
            // 6 permutations of (0,1,2): (first, mid, last)
            int perms6[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
            for (int r = 0; r < 6; r++) {
                int f0 = perms6[r][0], fm = perms6[r][1], fl = perms6[r][2];
                int p1 = b_lit(h, e[f0], e[fm]);
                int p2 = b_lit(h, e[fm], e[fl]);
                imp3_eq(all3, p1, p2, sg[f0], -sg[fm]);
                imp3_eq(all3, p1, p2, sg[fl],  sg[f0]);
                imp3_eq(all3, p1, p2, su, -sg[f0]);
                imp3_eq(all3, p1, p2, sv,  sg[f0]);
            }
        }
    }
}

int main(int argc, char **argv) {
    int a = atoi(argv[1]), b = atoi(argv[2]);
    int fix_c6 = (argc >= 4) ? atoi(argv[3]) : -1;
    const char *out_path = argv[argc-1];

    nv = a + b - 1; ne = a + b;
    for (int i = 0; i < a; i++) { eu[i] = i; ev[i] = (i+1)%a; }
    for (int i = 0; i < b; i++) {
        eu[a+i] = (i == 0) ? 0 : (a + i - 1);
        ev[a+i] = (i == b - 1) ? 0 : (a + i);
    }
    memset(adj, 0, sizeof(adj));
    for (int i = 0; i < ne; i++)
        for (int j = 0; j < ne; j++)
            if (i == j || eu[i]==eu[j] || eu[i]==ev[j] || ev[i]==eu[j] || ev[i]==ev[j]) adj[i][j] = 1;

    init_cnf();
    TRUE_V = new_var();
    add_unit(TRUE_V);

    for (int i = 0; i < ne; i++)
        for (int j = i+1; j < ne; j++)
            if (!adj[i][j]) Svar[i][j] = new_var();

    for (int e = 0; e < ne; e++)
        for (int f = 0; f < ne; f++) if (!adj[e][f])
            for (int g = f+1; g < ne; g++) if (!adj[e][g])
                Bvar[e][f][g] = new_var();

    // Transitivity
    for (int e = 0; e < ne; e++)
        for (int f = 0; f < ne; f++) if (!adj[e][f])
            for (int g = f+1; g < ne; g++) if (!adj[e][g])
                for (int h = g+1; h < ne; h++) if (!adj[e][h]) {
                    int bfg = b_lit(e,f,g), bgh = b_lit(e,g,h), bfh = b_lit(e,f,h);
                    add_cl3(-bfg, -bgh,  bfh);
                    add_cl3( bfg,  bgh, -bfh);
                }

    if (fix_c6 >= 0 && a == 6) {
        FILE *fp = fopen(".scratch/thrackle57/c6_all.txt", "r");
        int lines[8][7];
        for (int i = 0; i < 8; i++) for (int j = 0; j < 7; j++) fscanf(fp, "%d", &lines[i][j]);
        fclose(fp);
        static const int cp[9][2] = {{0,2},{0,3},{0,4},{1,3},{1,4},{1,5},{2,4},{2,5},{3,5}};
        static const int ec[6][3] = {{0,1,2},{3,4,5},{0,6,7},{1,3,8},{2,4,6},{5,7,8}};
        static const int p3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        int *ps = lines[fix_c6], full_s = lines[fix_c6][6];
        for (int c = 0; c < 9; c++) {
            int val = (full_s >> c) & 1;
            add_unit(val ? Svar[cp[c][0]][cp[c][1]] : -Svar[cp[c][0]][cp[c][1]]);
        }
        for (int e = 0; e < 6; e++) {
            int ord[3];
            for (int k = 0; k < 3; k++) {
                int cid = ec[e][p3[ps[e]][k]];
                ord[k] = (cp[cid][0] == e) ? cp[cid][1] : cp[cid][0];
            }
            add_unit(b_lit(e, ord[0], ord[1]));
            add_unit(b_lit(e, ord[1], ord[2]));
        }
    } else {
        add_unit(Svar[0][2]); // mirror symmetry break
    }

    // Case A: all 3 mutually crossing triples
    for (int e1 = 0; e1 < ne; e1++)
        for (int e2 = e1+1; e2 < ne; e2++) if (!adj[e1][e2])
            for (int e3 = e2+1; e3 < ne; e3++) if (!adj[e1][e3] && !adj[e2][e3]) {
                int es[3] = {e1, e2, e3};
                int ds[3] = {b_lit(e1,e3,e2), b_lit(e2,e1,e3), b_lit(e3,e2,e1)};
                int ct[3] = {0, 0, 0};
                int p1[3] = {e3, e1, e2}, p2[3] = {e2, e3, e1};
                int ca[3] = {e1, e2, e3}, cda[3] = {ds[0], ds[1], ds[2]};
                int cb[3] = {e2, e3, e1}, cdb[3] = {ds[1], ds[2], ds[0]};
                add_jordan(0, es, ds, ct, p1, p2, 3, ca, cda, cb, cdb);
            }

    // Case C: P_4 within each cycle!
    // Cycle 1: (i, (i+1)%a, (i+2)%a)
    for (int i = 0; i < a; i++) {
        int e1 = i, e2 = (i+1)%a, e3 = (i+2)%a;
        int es[3] = {e1, e2, e3};
        int ds[3] = {TRUE_V, TRUE_V, TRUE_V}; // all oriented forward along cycle!
        int ct[3] = {1, 3, 2}; // seg_e1: e3 < h; seg_e2: ALL; seg_e3: h < e1
        int p1[3] = {e3, 0, e1}, p2[3] = {0, 0, 0};
        int ca[3] = {e3}, cda[3] = {TRUE_V}, cb[3] = {e1}, cdb[3] = {TRUE_V};
        uint32_t vjm = (1u << eu[e2]) | (1u << ev[e2]);
        add_jordan(vjm, es, ds, ct, p1, p2, 1, ca, cda, cb, cdb);
    }
    // Cycle 2: (a+i, a+(i+1)%b, a+(i+2)%b)
    for (int i = 0; i < b; i++) {
        int e1 = a+i, e2 = a+(i+1)%b, e3 = a+(i+2)%b;
        int es[3] = {e1, e2, e3};
        int ds[3] = {TRUE_V, TRUE_V, TRUE_V};
        int ct[3] = {1, 3, 2};
        int p1[3] = {e3, 0, e1}, p2[3] = {0, 0, 0};
        int ca[3] = {e3}, cda[3] = {TRUE_V}, cb[3] = {e1}, cdb[3] = {TRUE_V};
        uint32_t vjm = (1u << eu[e2]) | (1u << ev[e2]);
        add_jordan(vjm, es, ds, ct, p1, p2, 1, ca, cda, cb, cdb);
    }

    FILE *out = fopen(out_path, "w");
    fprintf(out, "p cnf %d %d\n", n_vars, n_clauses);
    for (int i = 0; i < cl_len; i++) {
        if (cl_buf[i] == 0) fprintf(out, "0\n");
        else fprintf(out, "%d ", cl_buf[i]);
    }
    fclose(out);
    fprintf(stderr, "Generated C_%d·C_%d (fix_c6=%d): %d vars, %d clauses -> %s\n",
            a, b, fix_c6, n_vars, n_clauses, out_path);
    return 0;
}
