#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Fast search for a Delta<=4 graph G with strong chromatic index chi'_s(G) >= 21!
// (Conjecture #488: chi'_s(G) <= 20 for all Delta<=4.)
// First verify positive control: C_5 blown up by 2 (10 vertices, 20 edges, 4-regular) -> chi'_s = 20!

#define MAXN 40
#define MAXE 80

typedef struct {
    int n, m;
    int u[MAXE], v[MAXE];
    uint64_t adj[MAXN];
    uint64_t l2_adj[MAXE]; // adjacency bitmask in L(G)^2 (only for m <= 64)
    uint64_t l2_hi[MAXE];  // high 64 bits if m > 64
} Graph;

static void build_l2(Graph *G) {
    memset(G->adj, 0, sizeof(G->adj));
    for (int e = 0; e < G->m; e++) {
        G->adj[G->u[e]] |= 1ULL << G->v[e];
        G->adj[G->v[e]] |= 1ULL << G->u[e];
    }
    // Two distinct edges e=(a,b) and f=(c,d) are ADJACENT in L(G)^2 iff
    // they share a vertex OR some edge connects {a,b} to {c,d}!
    // Equivalently: e and f form an induced 2K2 iff they are NON-adjacent in L(G)^2!
    for (int e = 0; e < G->m; e++) {
        uint64_t mask_lo = 0, mask_hi = 0;
        int a = G->u[e], b = G->v[e];
        uint64_t reach = G->adj[a] | G->adj[b] | (1ULL << a) | (1ULL << b);
        for (int f = 0; f < G->m; f++) {
            if (e == f) continue;
            int c = G->u[f], d = G->v[f];
            if ((reach >> c) & 1ULL || (reach >> d) & 1ULL) {
                if (f < 64) mask_lo |= 1ULL << f;
                else mask_hi |= 1ULL << (f - 64);
            }
        }
        G->l2_adj[e] = mask_lo;
        G->l2_hi[e] = mask_hi;
    }
}

// Compute exact max induced matching size nu_s(G) = alpha(L(G)^2) for m <= 64
static int best_ind;
static uint64_t non_adj[64];
static void max_ind_dfs(uint64_t cand, int sz) {
    if (sz + __builtin_popcountll(cand) <= best_ind) return;
    if (!cand) { if (sz > best_ind) best_ind = sz; return; }
    int v = __builtin_ctzll(cand);
    cand &= cand - 1;
    max_ind_dfs(cand & non_adj[v], sz + 1);
    max_ind_dfs(cand, sz);
}
static int exact_nu_s(const Graph *G) {
    uint64_t all = (G->m == 64) ? ~0ULL : ((1ULL << G->m) - 1ULL);
    for (int i = 0; i < G->m; i++) non_adj[i] = all & ~G->l2_adj[i] & ~(1ULL << i);
    best_ind = 0;
    max_ind_dfs(all, 0);
    return best_ind;
}

// Exact k-colorability of L(G)^2 (checking if chi <= 20) via fast DSATUR backtracking!
static int col_arr[MAXE];
static int sat_cnt[MAXE];
static uint32_t used_mask[MAXE];
static int color_m, color_k;
static const Graph *CG;
static long long nodes;
static int color_dfs(int placed) {
    if (++nodes > 200000) return -1; // timeout
    if (placed == color_m) return 1;
    // Pick uncolored vertex with max saturation (tie-break max degree)
    int best = -1, best_sat = -1, best_deg = -1;
    for (int i = 0; i < color_m; i++) {
        if (col_arr[i] >= 0) continue;
        int sc = __builtin_popcount(used_mask[i]);
        if (sc > best_sat || (sc == best_sat && __builtin_popcountll(CG->l2_adj[i]) > best_deg)) {
            best_sat = sc; best_deg = __builtin_popcountll(CG->l2_adj[i]); best = i;
        }
    }
    if (best_sat >= color_k) return 0;
    uint32_t avail = ((1U << color_k) - 1U) & ~used_mask[best];
    // Limit new colors by symmetry breaking
    int max_used = -1;
    for (int i = 0; i < color_m; i++) if (col_arr[i] > max_used) max_used = col_arr[i];
    int limit = (max_used + 1 < color_k) ? (max_used + 1) : (color_k - 1);
    for (int c = 0; c <= limit; c++) {
        if (!((avail >> c) & 1U)) continue;
        col_arr[best] = c;
        uint64_t nb = CG->l2_adj[best];
        uint32_t saved[64]; int ns = 0, idxs[64];
        while (nb) {
            int j = __builtin_ctzll(nb); nb &= nb - 1;
            if (col_arr[j] < 0 && !((used_mask[j] >> c) & 1U)) {
                idxs[ns] = j; saved[ns++] = used_mask[j];
                used_mask[j] |= 1U << c;
            }
        }
        int r = color_dfs(placed + 1);
        if (r != 0) return r;
        for (int k = 0; k < ns; k++) used_mask[idxs[k]] = saved[k];
        col_arr[best] = -1;
    }
    return 0;
}

static int is_k_colorable(const Graph *G, int k) {
    CG = G; color_m = G->m; color_k = k; nodes = 0;
    for (int i = 0; i < G->m; i++) { col_arr[i] = -1; used_mask[i] = 0; }
    return color_dfs(0);
}

// Fast greedy DSATUR upper bound for chi'_s
static int dsatur_ub(const Graph *G) {
    int col[MAXE]; uint32_t um[MAXE];
    for (int i = 0; i < G->m; i++) { col[i] = -1; um[i] = 0; }
    int maxc = 0;
    for (int step = 0; step < G->m; step++) {
        int best = -1, bs = -1, bd = -1;
        for (int i = 0; i < G->m; i++) if (col[i] < 0) {
            int s = __builtin_popcount(um[i]);
            int d = __builtin_popcountll(G->l2_adj[i]);
            if (s > bs || (s == bs && d > bd)) { bs = s; bd = d; best = i; }
        }
        int c = 0; while ((um[best] >> c) & 1U) c++;
        col[best] = c; if (c + 1 > maxc) maxc = c + 1;
        uint64_t nb = G->l2_adj[best];
        while (nb) { int j = __builtin_ctzll(nb); nb &= nb - 1; um[j] |= 1U << c; }
    }
    return maxc;
}

static uint64_t rng_s = 0x123456789abcdef1ULL;
static uint64_t xorshift() { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

int main() {
    // 1. Positive control: blown-up C_5 (10v, 20e, 4-regular) -> chi'_s MUST BE 20!
    Graph C5b = {10, 0};
    for (int i = 0; i < 5; i++)
        for (int a = 0; a < 2; a++)
            for (int b = 0; b < 2; b++) {
                C5b.u[C5b.m] = 2*i + a; C5b.v[C5b.m] = 2*((i+1)%5) + b; C5b.m++;
            }
    build_l2(&C5b);
    printf("CTRL C5_blowup (n=10, m=20): nu_s=%d, 19-col=%d, 20-col=%d\n",
           exact_nu_s(&C5b), is_k_colorable(&C5b, 19), is_k_colorable(&C5b, 20));

    // 2. Test ALL 4-regular circulants on n = 10..31 (m = 20..62)!
    printf("\n=== 4-regular circulants n=10..31 ===\n");
    double best_ratio = 0;
    for (int n = 10; n <= 31; n++) {
        for (int s1 = 1; s1 <= n/2; s1++) {
            for (int s2 = s1 + 1; s2 <= n/2; s2++) {
                if (2*s2 == n) continue; // degree would be 3
                Graph G = {n, 0};
                for (int i = 0; i < n; i++) {
                    G.u[G.m] = i; G.v[G.m] = (i + s1) % n; G.m++;
                    G.u[G.m] = i; G.v[G.m] = (i + s2) % n; G.m++;
                }
                build_l2(&G);
                int nu = exact_nu_s(&G);
                double ratio = (double)G.m / nu;
                int ub = dsatur_ub(&G);
                if (ratio > best_ratio || ub >= 21) {
                    if (ratio > best_ratio) best_ratio = ratio;
                    int c20 = (ub >= 21) ? is_k_colorable(&G, 20) : 1;
                    if (ratio >= 16.0 || c20 <= 0)
                        printf("  Circ(%2d; %d,%d): m=%2d, nu_s=%d, m/nu=%.2f, ub=%d, 20-col=%d\n",
                               n, s1, s2, G.m, nu, ratio, ub, c20);
                }
            }
        }
    }

    // 3. Fast SA over 4-regular graphs (via 2-switch edge swaps) for n = 11..25 maximizing m/nu_s & dsatur_ub!
    printf("\n=== 4-regular SA (n=11..22) ===\n");
    for (int n = 11; n <= 22; n++) {
        int best_ub_n = 0, min_nu_n = 999, found_21 = 0;
        for (int trial = 0; trial < 200; trial++) {
            // Start from random circulant or 2-switch-shuffled circulant
            Graph G = {n, 0};
            int s1 = 1, s2 = 2 + (trial % ((n-1)/2 - 1));
            for (int i = 0; i < n; i++) {
                G.u[G.m] = i; G.v[G.m] = (i + s1) % n; G.m++;
                G.u[G.m] = i; G.v[G.m] = (i + s2) % n; G.m++;
            }
            build_l2(&G);
            int cur_nu = exact_nu_s(&G);
            int cur_ub = dsatur_ub(&G);
            // 1500 random 2-switches minimizing cur_nu (secondary: maximizing cur_ub, minimizing #2K2)
            for (int step = 0; step < 800; step++) {
                int e1 = xorshift() % G.m, e2 = xorshift() % G.m;
                if (e1 == e2) continue;
                int a = G.u[e1], b = G.v[e1], c = G.u[e2], d = G.v[e2];
                if (a==c || a==d || b==c || b==d) continue;
                int nc1, nc2, nd1, nd2;
                if (xorshift() & 1) { nc1=a; nc2=c; nd1=b; nd2=d; }
                else                { nc1=a; nc2=d; nd1=b; nd2=c; }
                if (((G.adj[nc1] >> nc2) & 1ULL) || ((G.adj[nd1] >> nd2) & 1ULL)) continue;
                Graph H = G;
                H.u[e1] = nc1; H.v[e1] = nc2; H.u[e2] = nd1; H.v[e2] = nd2;
                build_l2(&H);
                int h_nu = exact_nu_s(&H);
                int h_ub = dsatur_ub(&H);
                if (h_nu < cur_nu || (h_nu == cur_nu && h_ub >= cur_ub) || (xorshift() % 20 == 0 && h_nu <= cur_nu + 1)) {
                    G = H; cur_nu = h_nu; cur_ub = h_ub;
                    if (cur_nu < min_nu_n) min_nu_n = cur_nu;
                    if (cur_ub > best_ub_n) best_ub_n = cur_ub;
                    if (cur_ub >= 21) {
                        int c20 = is_k_colorable(&G, 20);
                        if (c20 <= 0) {
                            printf("!!! POTENTIAL COUNTEREXAMPLE n=%d m=%d nu_s=%d ub=%d 20-col=%d !!!\n",
                                   n, G.m, cur_nu, cur_ub, c20);
                            for (int i = 0; i < G.m; i++) printf("(%d,%d) ", G.u[i], G.v[i]);
                            printf("\n"); fflush(stdout);
                            found_21 = 1;
                        }
                    }
                }
            }
        }
        printf("  n=%2d (m=%2d): min_nu_s=%d (max m/nu=%.2f), max_dsatur_ub=%d, found_21=%d\n",
               n, 2*n, min_nu_n, (2.0*n)/min_nu_n, best_ub_n, found_21);
        fflush(stdout);
    }
    return 0;
}
