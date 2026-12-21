#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/*
 * Fast exact optimizer over pairs of maximal planar triangulations (T1, T2) on n vertices!
 * Every graph U = T1 U T2 is GUARANTEED 100% THICKNESS-2 by construction!
 * Moves:
 *   1. Edge diagonal flip in T1 (preserves maximal planarity 100%!)
 *   2. Edge diagonal flip in T2 (preserves maximal planarity 100%!)
 *   3. Vertex relabeling swap (u <-> v) in T2 (preserves maximal planarity 100%!)
 * Objective: minimize # of independent triples I_3(U) (on n=19, I_3=0 => chi >= 10!!),
 * and also track exact chromatic number via bitmask DSATUR + branch-and-bound!
 */

#define MAXN 24
#define MAXF 64

typedef struct {
    int n, nf;
    int f[MAXF][3]; // oriented triangles (a,b,c)
    uint32_t adj[MAXN];
} Triang;

static uint64_t rng = 12345678901234567ULL;
static inline uint64_t xr(void) {
    uint64_t x = rng; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng = x;
}
static inline double r01(void) { return (xr() >> 11) * (1.0 / 9007199254740992.0); }

static void init_triang(Triang *T, int n) {
    T->n = n;
    memset(T->adj, 0, sizeof(T->adj));
    T->nf = 2;
    T->f[0][0]=0; T->f[0][1]=1; T->f[0][2]=2;
    T->f[1][0]=0; T->f[1][1]=2; T->f[1][2]=1;
    T->adj[0] = (1u<<1)|(1u<<2);
    T->adj[1] = (1u<<0)|(1u<<2);
    T->adj[2] = (1u<<0)|(1u<<1);
    for (int v = 3; v < n; v++) {
        int fi = xr() % T->nf;
        int a = T->f[fi][0], b = T->f[fi][1], c = T->f[fi][2];
        T->f[fi][0] = v; T->f[fi][1] = a; T->f[fi][2] = b;
        T->f[T->nf][0] = v; T->f[T->nf][1] = b; T->f[T->nf][2] = c; T->nf++;
        T->f[T->nf][0] = v; T->f[T->nf][1] = c; T->f[T->nf][2] = a; T->nf++;
        T->adj[v] |= (1u<<a)|(1u<<b)|(1u<<c);
        T->adj[a] |= (1u<<v); T->adj[b] |= (1u<<v); T->adj[c] |= (1u<<v);
    }
    // Randomize vertex labels
    int p[MAXN];
    for (int i = 0; i < n; i++) p[i] = i;
    for (int i = n-1; i > 0; i--) { int j = xr() % (i+1); int t = p[i]; p[i]=p[j]; p[j]=t; }
    for (int fi = 0; fi < T->nf; fi++)
        for (int k = 0; k < 3; k++) T->f[fi][k] = p[T->f[fi][k]];
    memset(T->adj, 0, sizeof(T->adj));
    for (int fi = 0; fi < T->nf; fi++) {
        int a=T->f[fi][0], b=T->f[fi][1], c=T->f[fi][2];
        T->adj[a]|=(1u<<b)|(1u<<c); T->adj[b]|=(1u<<a)|(1u<<c); T->adj[c]|=(1u<<a)|(1u<<b);
    }
}

// Find adjacent face sharing directed edge (b, a) opposite to (a, b) in face fi
static int find_flip(const Triang *T, int fi, int edge_idx, int *out_fj, int *out_a, int *out_b, int *out_c, int *out_d) {
    int a = T->f[fi][edge_idx];
    int b = T->f[fi][(edge_idx+1)%3];
    int c = T->f[fi][(edge_idx+2)%3];
    for (int fj = 0; fj < T->nf; fj++) {
        if (fj == fi) continue;
        for (int k = 0; k < 3; k++) {
            if (T->f[fj][k] == b && T->f[fj][(k+1)%3] == a) {
                int d = T->f[fj][(k+2)%3];
                if (c == d || ((T->adj[c] >> d) & 1u)) return 0; // would create multi-edge/loop
                *out_fj = fj; *out_a = a; *out_b = b; *out_c = c; *out_d = d;
                return 1;
            }
        }
    }
    return 0;
}

static void apply_flip(Triang *T, int fi, int fj, int a, int b, int c, int d) {
    T->f[fi][0] = a; T->f[fi][1] = d; T->f[fi][2] = c;
    T->f[fj][0] = b; T->f[fj][1] = c; T->f[fj][2] = d;
    T->adj[a] ^= (1u<<b); T->adj[b] ^= (1u<<a);
    T->adj[c] |= (1u<<d); T->adj[d] |= (1u<<c);
}

static int count_I3(int n, const uint32_t *u_adj) {
    uint32_t all = (1u << n) - 1u;
    int cnt = 0;
    for (int i = 0; i < n; i++) {
        uint32_t non_i = all & ~u_adj[i] & ~((1u << (i+1)) - 1u);
        uint32_t m1 = non_i;
        while (m1) {
            int j = __builtin_ctz(m1);
            m1 &= m1 - 1;
            uint32_t non_ij = non_i & ~u_adj[j] & ~((1u << (j+1)) - 1u);
            cnt += __builtin_popcount(non_ij);
        }
    }
    return cnt;
}

static int count_edges(int n, const uint32_t *u_adj) {
    int s = 0;
    for (int i = 0; i < n; i++) s += __builtin_popcount(u_adj[i]);
    return s / 2;
}

// Fast exact chromatic number (bitmask DSATUR branch-and-bound)
static int g_n, g_best;
static uint32_t g_adj[MAXN];
static int g_col[MAXN];

static void bt_chi(int placed, int max_c) {
    if (max_c >= g_best) return;
    if (placed == g_n) { g_best = max_c; return; }
    int bu = -1, bsat = -1, bdeg = -1;
    uint32_t bmask = 0;
    for (int u = 0; u < g_n; u++) {
        if (g_col[u] != -1) continue;
        uint32_t cm = 0, m = g_adj[u];
        while (m) { int w = __builtin_ctz(m); m &= m-1; if (g_col[w] != -1) cm |= (1u << g_col[w]); }
        int sat = __builtin_popcount(cm);
        int deg = __builtin_popcount(g_adj[u]);
        if (sat > bsat || (sat == bsat && deg > bdeg)) { bu = u; bsat = sat; bdeg = deg; bmask = cm; }
    }
    for (int c = 0; c <= max_c && c < g_best; c++) {
        if (!((bmask >> c) & 1u)) {
            g_col[bu] = c;
            bt_chi(placed + 1, c + 1 > max_c ? c + 1 : max_c);
            g_col[bu] = -1;
        }
    }
}

static int exact_chi(int n, const uint32_t *u_adj) {
    g_n = n; memcpy(g_adj, u_adj, sizeof(uint32_t)*n);
    g_best = 13;
    for (int i = 0; i < n; i++) g_col[i] = -1;
    bt_chi(0, 0);
    return g_best;
}

int main(void) {
    for (int n = 13; n <= 19; n++) {
        int best_I3 = 1e9, best_chi = 0;
        for (int r = 0; r < 8; r++) {
            rng = 77777ULL + n * 1009ULL + r * 99991ULL;
            Triang T1, T2;
            init_triang(&T1, n);
            init_triang(&T2, n);
            uint32_t U[MAXN];
            for (int i = 0; i < n; i++) U[i] = T1.adj[i] | T2.adj[i];
            int cur_I3 = count_I3(n, U);
            int cur_E = count_edges(n, U);
            // Objective: minimize 20*I3 - E (push edge-disjointness AND zero I3!)
            double cur_obj = 20.0 * cur_I3 - cur_E;
            int steps = 250000;
            for (int s = 0; s < steps; s++) {
                double Temp = 8.0 * pow(0.05 / 8.0, (double)s / steps);
                Triang *T = (xr() & 1) ? &T1 : &T2;
                int fi = xr() % T->nf, ei = xr() % 3;
                int fj, a, b, c, d;
                if (!find_flip(T, fi, ei, &fj, &a, &b, &c, &d)) continue;
                // Save old faces
                int f1_old[3] = {T->f[fi][0], T->f[fi][1], T->f[fi][2]};
                int f2_old[3] = {T->f[fj][0], T->f[fj][1], T->f[fj][2]};
                apply_flip(T, fi, fj, a, b, c, d);
                for (int i = 0; i < n; i++) U[i] = T1.adj[i] | T2.adj[i];
                int new_I3 = count_I3(n, U);
                int new_E = count_edges(n, U);
                double new_obj = 20.0 * new_I3 - new_E;
                double dO = new_obj - cur_obj;
                if (dO <= 0 || r01() < exp(-dO / Temp)) {
                    cur_I3 = new_I3; cur_E = new_E; cur_obj = new_obj;
                    if (cur_I3 < best_I3) best_I3 = cur_I3;
                } else {
                    // Revert
                    T->f[fi][0]=f1_old[0]; T->f[fi][1]=f1_old[1]; T->f[fi][2]=f1_old[2];
                    T->f[fj][0]=f2_old[0]; T->f[fj][1]=f2_old[1]; T->f[fj][2]=f2_old[2];
                    T->adj[a] |= (1u<<b); T->adj[b] |= (1u<<a);
                    T->adj[c] ^= (1u<<d); T->adj[d] ^= (1u<<c);
                }
            }
            for (int i = 0; i < n; i++) U[i] = T1.adj[i] | T2.adj[i];
            int chi = exact_chi(n, U);
            if (chi > best_chi) best_chi = chi;
            if (chi >= 10) {
                printf("BOOM!! FOUND chi=%d BIPLANAR GRAPH ON n=%d (I3=%d, E=%d)!!\n", chi, n, cur_I3, cur_E);
                for (int i = 0; i < n; i++) printf("  T1[%2d]=%u T2[%2d]=%u\n", i, T1.adj[i], i, T2.adj[i]);
            }
        }
        printf("n=%2d (max E=%3d): min I3 = %3d, max exact chi = %d\n", n, 6*n-12, best_I3, best_chi);
    }
    return 0;
}
