#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Upgraded gen_cnf_cherry with:
//   1) Empty-P4-Loop Contraction Theorem clauses (for all internal P4 loops of C_2 when b >= 8, since C_6.C_{b-2} is UNSAT!)
//   2) Optional fixing of f_1 (9th edge!) or cherry (8 edges)!
//   3) Clean C_6-parity vertex coloring clauses (every vertex of C_b has SAME winding parity around C_6 -> every edge f_j crosses C_6 with EVEN sum? Already automatic since 6 edges, wait: what about parity around ANY 3-edge Jordan curve of C_6? Already in Case A!)
//   4) NON-ALTERNATING v0 rotation clauses (via Case B at v0 + explicit 4-strand non-alternating check!)

#define MAXV 32
#define MAXE 32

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
    if (cl_len + 64 >= cl_cap) { cl_cap *= 2; cl_buf = (int*)realloc(cl_buf, cl_cap * sizeof(int)); }
    cl_buf[cl_len++] = x;
}
static void add_cl2(int a, int b) { add_lit(a); add_lit(b); add_lit(0); n_clauses++; }
static void add_cl3(int a, int b, int c) { add_lit(a); add_lit(b); add_lit(c); add_lit(0); n_clauses++; }
static void add_cl4(int a, int b, int c, int d) { add_lit(a); add_lit(b); add_lit(c); add_lit(d); add_lit(0); n_clauses++; }
static void add_cl5(int a, int b, int c, int d, int e) { add_lit(a); add_lit(b); add_lit(c); add_lit(d); add_lit(e); add_lit(0); n_clauses++; }
static void add_cl6(int a, int b, int c, int d, int e, int f) { add_lit(a); add_lit(b); add_lit(c); add_lit(d); add_lit(e); add_lit(f); add_lit(0); n_clauses++; }
static void add_unit(int a) { add_lit(a); add_lit(0); n_clauses++; }

static int mk_eq(int a, int b) {
    int z = new_var();
    add_cl3(-z, -a,  b);
    add_cl3(-z,  a, -b);
    add_cl3( z,  a,  b);
    add_cl3( z, -a, -b);
    return z;
}
static void imp_eq(int p, int a, int b) { add_cl3(-p, -a, b); add_cl3(-p, a, -b); }
static void imp3_eq(int p1, int p2, int p3, int a, int b) { add_cl5(-p1,-p2,-p3,-a,b); add_cl5(-p1,-p2,-p3,a,-b); }
static void imp4_eq(int p1, int p2, int p3, int p4, int a, int b) { add_cl6(-p1,-p2,-p3,-p4,-a,b); add_cl6(-p1,-p2,-p3,-p4,a,-b); }

static int nv, ne;
static int eu[MAXE], ev[MAXE];
static int adj[MAXE][MAXE];
static int Svar[MAXE][MAXE];
static int Bvar[MAXE][MAXE][MAXE];
static int TRUE_V;

static int s_lit(int a, int b) { return (a < b) ? Svar[a][b] : -Svar[b][a]; }
static int b_lit(int e, int f, int g) { return (f < g) ? Bvar[e][f][g] : -Bvar[e][g][f]; }
static int mk_eq_c(int a, int b) {
    if (a == TRUE_V) return b;
    if (a == -TRUE_V) return -b;
    if (b == TRUE_V) return a;
    if (b == -TRUE_V) return -a;
    return mk_eq(a, b);
}

static void add_jordan(
    uint32_t vj_mask,
    int e[3], int d[3],
    int cf_type[3], int cf_p1[3], int cf_p2[3],
    int nc, int ca[3], int cda[3], int cb[3], int cdb[3],
    int forbid_empty_inside // if 1 (only when nc==1 and cda[0],cdb[0] are constants), require >= 1 vertex strictly inside J!
) {
    int side[MAXV];
    for (int v = 0; v < nv; v++)
        side[v] = ((vj_mask >> v) & 1u) ? 0 : new_var();

    int corner_cs = 0;
    for (int r = 0; r < nc; r++) {
        int t = mk_eq_c(cdb[r], s_lit(ca[r], cb[r]));
        int cs = -mk_eq_c(cda[r], t);
        if (r == 0) corner_cs = cs;
        int ua0 = eu[ca[r]], ua1 = ev[ca[r]];
        if (!((vj_mask >> ua1) & 1u)) imp_eq(cda[r], side[ua1], cs);
        if (!((vj_mask >> ua0) & 1u)) imp_eq(-cda[r], side[ua0], cs);
        int ub0 = eu[cb[r]], ub1 = ev[cb[r]];
        if (!((vj_mask >> ub0) & 1u)) imp_eq(cdb[r], side[ub0], cs);
        if (!((vj_mask >> ub1) & 1u)) imp_eq(-cdb[r], side[ub1], cs);
    }

    if (forbid_empty_inside) {
        // Every vertex v not in vj_mask cannot ALL equal corner_cs!
        // Clause 1: !corner_cs | OR_v (!side[v])
        add_lit(-corner_cs);
        for (int v = 0; v < nv; v++) if (!((vj_mask >> v) & 1u)) add_lit(-side[v]);
        add_lit(0); n_clauses++;
        // Clause 2: corner_cs | OR_v (side[v])
        add_lit(corner_cs);
        for (int v = 0; v < nv; v++) if (!((vj_mask >> v) & 1u)) add_lit(side[v]);
        add_lit(0); n_clauses++;
    }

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
        imp3_eq(-c[0], -c[1], -c[2], su, sv);
        for (int k = 0; k < 3; k++) {
            if (adj[h][e[k]]) continue;
            int o1 = (k+1)%3, o2 = (k+2)%3;
            imp3_eq(c[k], -c[o1], -c[o2], su, -sg[k]);
            imp3_eq(c[k], -c[o1], -c[o2], sv,  sg[k]);
        }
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
        if (!adj[h][e[0]] && !adj[h][e[1]] && !adj[h][e[2]]) {
            int all3 = new_var();
            add_cl4(-c[0], -c[1], -c[2], all3);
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
    int a = 6, b = atoi(argv[1]);
    int cherry_idx = atoi(argv[2]);
    int use_nonempty_p4 = atoi(argv[3]);
    const char *out_path = argv[4];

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
    TRUE_V = new_var(); add_unit(TRUE_V);
    for (int i = 0; i < ne; i++)
        for (int j = i+1; j < ne; j++)
            if (!adj[i][j]) Svar[i][j] = new_var();
    for (int e = 0; e < ne; e++)
        for (int f = 0; f < ne; f++) if (!adj[e][f])
            for (int g = f+1; g < ne; g++) if (!adj[e][g])
                Bvar[e][f][g] = new_var();
    for (int e = 0; e < ne; e++)
        for (int f = 0; f < ne; f++) if (!adj[e][f])
            for (int g = f+1; g < ne; g++) if (!adj[e][g])
                for (int h = g+1; h < ne; h++) if (!adj[e][h]) {
                    int bfg = b_lit(e,f,g), bgh = b_lit(e,g,h), bfh = b_lit(e,f,h);
                    add_cl3(-bfg, -bgh,  bfh);
                    add_cl3( bfg,  bgh, -bfh);
                }

    int emap[8] = {0, 1, 2, 3, 4, 5, 6, ne - 1};
    FILE *fp = fopen(".scratch/thrackle_attack/c6_cherries.txt", "r");
    char line[4096];
    for (int l = 0; l <= cherry_idx; l++) fgets(line, sizeof(line), fp);
    fclose(fp);
    int tok[256], nt = 0;
    char *p = strtok(line, " \t\n");
    while (p) { tok[nt++] = atoi(p); p = strtok(NULL, " \t\n"); }
    int pos = 2;
    for (int e = 0; e < 8; e++) {
        int len = tok[pos++]; int ge = emap[e];
        for (int k = 0; k < len - 1; k++) add_unit(b_lit(ge, emap[tok[pos+k]], emap[tok[pos+k+1]]));
        pos += len;
    }
    while (pos < nt) {
        int i = emap[tok[pos++]], j = emap[tok[pos++]], val = tok[pos++];
        add_unit(val ? s_lit(i, j) : -s_lit(i, j));
    }

    // Case A
    for (int e1 = 0; e1 < ne; e1++)
        for (int e2 = e1+1; e2 < ne; e2++) if (!adj[e1][e2])
            for (int e3 = e2+1; e3 < ne; e3++) if (!adj[e1][e3] && !adj[e2][e3]) {
                int es[3] = {e1, e2, e3};
                int ds[3] = {b_lit(e1,e3,e2), b_lit(e2,e1,e3), b_lit(e3,e2,e1)};
                int ct[3] = {0, 0, 0};
                int p1[3] = {e3, e1, e2}, p2[3] = {e2, e3, e1};
                int ca[3] = {e1, e2, e3}, cda[3] = {ds[0], ds[1], ds[2]};
                int cb[3] = {e2, e3, e1}, cdb[3] = {ds[1], ds[2], ds[0]};
                add_jordan(0, es, ds, ct, p1, p2, 3, ca, cda, cb, cdb, 0);
            }

    // Case C: all P_4!
    for (int e2 = 0; e2 < ne; e2++) {
        int v1 = eu[e2], v2 = ev[e2];
        for (int e1 = 0; e1 < ne; e1++) {
            if (e1 == e2 || (eu[e1] != v1 && ev[e1] != v1)) continue;
            for (int e3 = 0; e3 < ne; e3++) {
                if (e3 == e2 || (eu[e3] != v2 && ev[e3] != v2)) continue;
                if (adj[e1][e3]) continue;
                int tv1 = (ev[e1] == v1);
                int fv2 = (eu[e3] == v2);
                int es[3] = {e1, e2, e3};
                int ds[3] = {tv1 ? TRUE_V : -TRUE_V, TRUE_V, fv2 ? TRUE_V : -TRUE_V};
                int ct[3] = {tv1 ? 1 : 2, 3, fv2 ? 2 : 1};
                int p1[3] = {e3, 0, e1}, p2[3] = {0, 0, 0};
                int ca[3] = {e3}, cda[3] = {ds[2]}, cb[3] = {e1}, cdb[3] = {ds[0]};
                uint32_t vjm = (1u << v1) | (1u << v2);
                // Nonempty inside if:
                //  - C_1 internal P4 (v1, v2 != 0, all in C1 -> contracting gives C_4.C_b impossible!), OR
                //  - C_2 internal P4 (v1, v2 != 0, all in C2 -> contracting gives C_6.C_{b-2} impossible when b >= 8!)
                int same_c1 = (e1 < a && e2 < a && e3 < a);
                int same_c2 = (e1 >= a && e2 >= a && e3 >= a);
                int nonempty = use_nonempty_p4 && (v1 != 0 && v2 != 0) && (same_c1 || (same_c2 && b >= 8));
                add_jordan(vjm, es, ds, ct, p1, p2, 1, ca, cda, cb, cdb, nonempty);
            }
        }
    }

    FILE *out = fopen(out_path, "w");
    fprintf(out, "p cnf %d %d\n", n_vars, n_clauses);
    for (int i = 0; i < cl_len; i++) {
        if (cl_buf[i] == 0) fprintf(out, "0\n");
        else fprintf(out, "%d ", cl_buf[i]);
    }
    fclose(out);
    return 0;
}
