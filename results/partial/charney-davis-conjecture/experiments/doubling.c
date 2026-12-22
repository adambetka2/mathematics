#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>


#define MAX_V 64

typedef struct {
    int n;
    uint64_t adj[MAX_V];
} FlagGraph;

static uint64_t rng_st = 0xdeadbeefcafebabeULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static void count_cliques_mask(const FlagGraph *G, uint64_t sub, long long f[7]) {
    for (int i = 0; i < 7; i++) f[i] = 0;
    f[0] = 1;
    uint64_t m0 = sub;
    while (m0) {
        int v0 = __builtin_ctzll(m0); m0 &= m0 - 1;
        f[1]++;
        uint64_t m1 = m0 & G->adj[v0];
        while (m1) {
            int v1 = __builtin_ctzll(m1); m1 &= m1 - 1;
            f[2]++;
            uint64_t m2 = m1 & G->adj[v1];
            while (m2) {
                int v2 = __builtin_ctzll(m2); m2 &= m2 - 1;
                f[3]++;
                uint64_t m3 = m2 & G->adj[v2];
                while (m3) {
                    int v3 = __builtin_ctzll(m3); m3 &= m3 - 1;
                    f[4]++;
                    uint64_t m4 = m3 & G->adj[v3];
                    while (m4) {
                        int v4 = __builtin_ctzll(m4); m4 &= m4 - 1;
                        f[5]++;
                        uint64_t m5 = m4 & G->adj[v4];
                        f[6] += __builtin_popcountll(m5);
                    }
                }
            }
        }
    }
}

static long long gamma2_of_mask(const FlagGraph *G, uint64_t sub) {
    long long f0 = 1, f1 = 0, f2 = 0, f3 = 0, f4 = 0;
    uint64_t m0 = sub;
    while (m0) {
        int v0 = __builtin_ctzll(m0); m0 &= m0 - 1;
        f1++;
        uint64_t m1 = m0 & G->adj[v0];
        while (m1) {
            int v1 = __builtin_ctzll(m1); m1 &= m1 - 1;
            f2++;
            uint64_t m2 = m1 & G->adj[v1];
            while (m2) {
                int v2 = __builtin_ctzll(m2); m2 &= m2 - 1;
                f3++;
                uint64_t m3 = m2 & G->adj[v2];
                f4 += __builtin_popcountll(m3);
            }
        }
    }
    return 16*f0 - 8*f1 + 4*f2 - 2*f3 + f4;
}

static void compute_5sphere_invariants(const FlagGraph *G, long long f[7], long long h[7], long long gam[4]) {
    uint64_t all = (G->n == 64) ? ~0ULL : ((1ULL << G->n) - 1ULL);
    count_cliques_mask(G, all, f);
    static const long long C[7][7] = {
        {1,0,0,0,0,0,0},
        {1,1,0,0,0,0,0},
        {1,2,1,0,0,0,0},
        {1,3,3,1,0,0,0},
        {1,4,6,4,1,0,0},
        {1,5,10,10,5,1,0},
        {1,6,15,20,15,6,1}
    };
    for (int k = 0; k <= 6; k++) {
        long long s = 0;
        for (int j = 0; j <= k; j++) {
            long long term = C[6 - j][k - j] * f[j];
            if ((k - j) & 1) s -= term; else s += term;
        }
        h[k] = s;
    }
    gam[0] = h[0];
    gam[1] = h[1] - 6*gam[0];
    gam[2] = h[2] - 15*gam[0] - 4*gam[1];
    gam[3] = h[3] - 20*gam[0] - 6*gam[1] - 2*gam[2];
}

static int verify_5sphere_local(const FlagGraph *G) {
    long long f[7], h[7], gam[4];
    compute_5sphere_invariants(G, f, h, gam);
    if (h[0] != 1 || h[6] != 1 || h[1] != h[5] || h[2] != h[4]) return 0;
    uint64_t all = (G->n == 64) ? ~0ULL : ((1ULL << G->n) - 1ULL);
    uint64_t m0 = all;
    while (m0) {
        int v0 = __builtin_ctzll(m0); m0 &= m0 - 1;
        uint64_t m1 = m0 & G->adj[v0];
        while (m1) {
            int v1 = __builtin_ctzll(m1); m1 &= m1 - 1;
            uint64_t m2 = m1 & G->adj[v1];
            while (m2) {
                int v2 = __builtin_ctzll(m2); m2 &= m2 - 1;
                uint64_t m3 = m2 & G->adj[v2];
                while (m3) {
                    int v3 = __builtin_ctzll(m3); m3 &= m3 - 1;
                    uint64_t m4 = m3 & G->adj[v3];
                    while (m4) {
                        int v4 = __builtin_ctzll(m4); m4 &= m4 - 1;
                        uint64_t cn = G->adj[v0] & G->adj[v1] & G->adj[v2] & G->adj[v3] & G->adj[v4];
                        if (__builtin_popcountll(cn) != 2) return 0;
                        int a = __builtin_ctzll(cn);
                        int b = __builtin_ctzll(cn & (cn - 1));
                        if ((G->adj[a] >> b) & 1ULL) return 0;
                    }
                }
            }
        }
    }
    return 1;
}

static void make_beta6(FlagGraph *G) {
    G->n = 12;
    uint64_t all = (1ULL << 12) - 1ULL;
    for (int i = 0; i < 12; i++) {
        G->adj[i] = all ^ (1ULL << i) ^ (1ULL << (i ^ 1));
    }
}

static void make_join_3cycles(FlagGraph *G, int a, int b, int c) {
    G->n = a + b + c;
    memset(G->adj, 0, sizeof(G->adj));
    int off[3] = {0, a, a + b};
    int len[3] = {a, b, c};
    for (int k = 0; k < 3; k++) {
        for (int i = 0; i < len[k]; i++) {
            int u = off[k] + i;
            int v1 = off[k] + (i + 1) % len[k];
            int v2 = off[k] + (i + len[k] - 1) % len[k];
            G->adj[u] |= (1ULL << v1) | (1ULL << v2);
        }
        for (int k2 = 0; k2 < 3; k2++) {
            if (k2 == k) continue;
            for (int i = 0; i < len[k]; i++) {
                int u = off[k] + i;
                for (int j = 0; j < len[k2]; j++) {
                    G->adj[u] |= (1ULL << (off[k2] + j));
                }
            }
        }
    }
}

static int subdivide_edge(FlagGraph *G, int u, int v) {
    if (G->n >= MAX_V) return 0;
    if (!((G->adj[u] >> v) & 1ULL)) return 0;
    int w = G->n++;
    uint64_t lk = G->adj[u] & G->adj[v];
    G->adj[u] &= ~(1ULL << v);
    G->adj[v] &= ~(1ULL << u);
    uint64_t nw = lk | (1ULL << u) | (1ULL << v);
    G->adj[w] = nw;
    uint64_t m = nw;
    while (m) {
        int x = __builtin_ctzll(m); m &= m - 1;
        G->adj[x] |= (1ULL << w);
    }
    return 1;
}

static int is_flag_contractible(const FlagGraph *G, int u, int v) {
    if (!((G->adj[u] >> v) & 1ULL)) return 0;
    uint64_t nu = G->adj[u] & ~(G->adj[v] | (1ULL << v));
    uint64_t nv = G->adj[v] & ~(G->adj[u] | (1ULL << u));
    uint64_t m = nu;
    while (m) {
        int x = __builtin_ctzll(m); m &= m - 1;
        if (G->adj[x] & nv) return 0;
    }
    return 1;
}

static int contract_edge(FlagGraph *G, int u, int v) {
    if (!is_flag_contractible(G, u, v)) return 0;
    uint64_t merged = (G->adj[u] | G->adj[v]) & ~((1ULL << u) | (1ULL << v));
    G->adj[u] = merged;
    uint64_t nv_only = G->adj[v] & ~(G->adj[u] | (1ULL << u));
    for (int x = 0; x < G->n; x++) {
        if (x == u || x == v) continue;
        if ((G->adj[x] >> v) & 1ULL) {
            G->adj[x] = (G->adj[x] & ~(1ULL << v)) | (1ULL << u);
        }
    }
    G->adj[u] = merged;
    (void)nv_only;

    int last = G->n - 1;
    if (v != last) {
        G->adj[v] = G->adj[last];
        for (int x = 0; x < last; x++) {
            if (x == v) continue;
            uint64_t bit = (G->adj[x] >> last) & 1ULL;
            G->adj[x] &= ~((1ULL << last) | (1ULL << v));
            G->adj[x] |= (bit << v);
        }
        G->adj[v] &= ~(1ULL << last);
    }
    G->adj[last] = 0;
    G->n--;
    return 1;
}

static int test_doubling_balls(const FlagGraph *G, long long g3_L) {
    uint64_t all = (G->n == 64) ? ~0ULL : ((1ULL << G->n) - 1ULL);
    int found_valid = 0;

    for (int start = 0; start < G->n; start++) {
        uint64_t in_B = (1ULL << start);
        for (int step = 0; step < 5; step++) {
            uint64_t B_verts = in_B;
            uint64_t m = in_B;
            while (m) { int x = __builtin_ctzll(m); m &= m - 1; B_verts |= G->adj[x]; }
            uint64_t S = B_verts & ~in_B;
            uint64_t ext = all & ~B_verts;
            if (!ext || !S) break;

            if (step >= 1) {
                long long fB[7], fS[7];
                count_cliques_mask(G, B_verts, fB);
                count_cliques_mask(G, S, fS);
                if (fS[6] == 0) {
                    long long fD[7];
                    for (int j = 0; j < 7; j++) fD[j] = 2 * fB[j] - fS[j];
                    long long hD_m1 = 64*fD[0] - 32*fD[1] + 16*fD[2] - 8*fD[3] + 4*fD[4] - 2*fD[5] + fD[6];
                    long long g3_DB = -hD_m1;
                    long long chi_S = fS[1] - fS[2] + fS[3] - fS[4] + fS[5];
                    long long chi_D = fD[1] - fD[2] + fD[3] - fD[4] + fD[5] - fD[6];
                    if (chi_S == 2 && chi_D == 0) {
                        int ok = 1;
                        uint64_t m0 = S;
                        while (m0 && ok) {
                            int v0 = __builtin_ctzll(m0); m0 &= m0 - 1;
                            uint64_t m1 = m0 & G->adj[v0];
                            while (m1 && ok) {
                                int v1 = __builtin_ctzll(m1); m1 &= m1 - 1;
                                uint64_t m2 = m1 & G->adj[v1];
                                while (m2 && ok) {
                                    int v2 = __builtin_ctzll(m2); m2 &= m2 - 1;
                                    uint64_t m3 = m2 & G->adj[v2];
                                    while (m3 && ok) {
                                        int v3 = __builtin_ctzll(m3); m3 &= m3 - 1;
                                        uint64_t m4 = m3 & G->adj[v3];
                                        while (m4 && ok) {
                                            int v4 = __builtin_ctzll(m4); m4 &= m4 - 1;
                                            uint64_t cn = G->adj[v0] & G->adj[v1] & G->adj[v2] & G->adj[v3] & G->adj[v4];
                                            int in_cnt = __builtin_popcountll(cn & in_B);
                                            int ext_cnt = __builtin_popcountll(cn & ext);
                                            if (in_cnt != 1 || ext_cnt != 1) ok = 0;
                                        }
                                    }
                                }
                            }
                        }
                        if (ok) {
                            found_valid++;
                            long long g3_DB2 = 2 * g3_L - g3_DB;
                            if (g3_DB < 0 || g3_DB2 < 0) {
                                printf("\n!!! POTENTIAL CHARNEY-DAVIS COUNTEREXAMPLE VIA DOUBLING !!!\n");
                                printf("g3(L)=%lld, g3(D(B))=%lld, g3(D(B'))=%lld, |in_B|=%d, |S|=%d, |ext|=%d\n",
                                       g3_L, g3_DB, g3_DB2,
                                       __builtin_popcountll(in_B), __builtin_popcountll(S), __builtin_popcountll(ext));
                                printf("WARNING: Must verify B and B' are genuinely 5-balls (not homology balls/handles)!\n");
                                return 1;
                            }
                        }
                    }
                }
            }

            int cands[MAX_V], nc = 0;
            uint64_t ms = S;
            while (ms) { int x = __builtin_ctzll(ms); ms &= ms - 1; cands[nc++] = x; }
            if (nc == 0) break;
            int pick = cands[xrng() % nc];
            in_B |= (1ULL << pick);
        }
    }
    (void)found_valid;
    return 0;
}

static int try_general_vertex_split(FlagGraph *G) {
    if (G->n >= MAX_V) return 0;
    int w = (int)(xrng() % G->n);
    uint64_t lw = G->adj[w];
    int deg = __builtin_popcountll(lw);
    if (deg < 10) return 0;

    int verts[MAX_V], nv = 0;
    uint64_t m = lw;
    while (m) { int x = __builtin_ctzll(m); m &= m - 1; verts[nv++] = x; }

    int a = verts[xrng() % nv];
    uint64_t na = G->adj[a] & lw;
    if (!na) return 0;
    int nb_list[MAX_V], nnb = 0;
    uint64_t ma = na;
    while (ma) { int x = __builtin_ctzll(ma); ma &= ma - 1; nb_list[nnb++] = x; }
    int b = nb_list[xrng() % nnb];

    uint64_t A = (1ULL << a) | (1ULL << b);
    uint64_t K = ((G->adj[a] | G->adj[b]) & lw) & ~A;
    uint64_t B = lw & ~(A | K);
    if (!B || !K) return 0;

    FlagGraph G2 = *G;
    int u = w;
    int v = G2.n++;
    for (int x = 0; x < G->n; x++) G2.adj[x] &= ~(1ULL << u);
    G2.adj[u] = (1ULL << v) | K | A;
    G2.adj[v] = (1ULL << u) | K | B;
    uint64_t mu = G2.adj[u];
    while (mu) { int x = __builtin_ctzll(mu); mu &= mu - 1; G2.adj[x] |= (1ULL << u); }
    uint64_t mv = G2.adj[v];
    while (mv) { int x = __builtin_ctzll(mv); mv &= mv - 1; G2.adj[x] |= (1ULL << v); }

    long long fK[7];
    count_cliques_mask(G, K, fK);
    if (fK[5] != 0) return 0;
    long long h1K = fK[1] - 4, h3K = fK[3] - 2*fK[2] + 3*fK[1] - 4;
    if (fK[1] - fK[2] + fK[3] - fK[4] != 0 || h1K != h3K) return 0;
    if (!verify_5sphere_local(&G2)) return 0;

    *G = G2;
    return 1;
}

static void print_graph(const FlagGraph *G) {
    printf("Flag 5-sphere with n=%d vertices:\n", G->n);
    for (int i = 0; i < G->n; i++) {
        printf("  %2d:", i);
        for (int j = i + 1; j < G->n; j++) {
            if ((G->adj[i] >> j) & 1ULL) printf(" %d", j);
        }
        printf("\n");
    }
}

static void run_positive_controls(void) {
    printf("=== CHARNEY-DAVIS POSITIVE CONTROLS ===\n");
    FlagGraph G;
    long long f[7], h[7], gam[4];

    make_beta6(&G);
    compute_5sphere_invariants(&G, f, h, gam);
    printf("Control 1 (beta_6): f=(%lld,%lld,%lld,%lld,%lld,%lld), gamma=(%lld,%lld,%lld,%lld), valid=%d\n",
           f[1],f[2],f[3],f[4],f[5],f[6], gam[0],gam[1],gam[2],gam[3], verify_5sphere_local(&G));
    if (gam[3] != 0 || f[6] != 64 || !verify_5sphere_local(&G)) { fprintf(stderr, "FAIL C1\n"); exit(1); }

    make_join_3cycles(&G, 5, 5, 5);
    compute_5sphere_invariants(&G, f, h, gam);
    printf("Control 2 (C5*C5*C5): n=%d, gamma=(%lld,%lld,%lld,%lld), valid=%d\n",
           G.n, gam[0],gam[1],gam[2],gam[3], verify_5sphere_local(&G));
    if (gam[1] != 3 || gam[2] != 3 || gam[3] != 1 || !verify_5sphere_local(&G)) { fprintf(stderr, "FAIL C2\n"); exit(1); }

    long long g3_before = gam[3];
    long long g2_lk = gamma2_of_mask(&G, G.adj[0] & G.adj[5]);
    subdivide_edge(&G, 0, 5);
    compute_5sphere_invariants(&G, f, h, gam);
    printf("Control 3 (subdiv edge 0-5): g3 %lld -> %lld, expected delta=%lld (actual=%lld), valid=%d\n",
           g3_before, gam[3], g2_lk, gam[3] - g3_before, verify_5sphere_local(&G));
    if (gam[3] - g3_before != g2_lk || !verify_5sphere_local(&G)) { fprintf(stderr, "FAIL C3\n"); exit(1); }

    int w = G.n - 1;
    long long g3_mid = gam[3];
    long long g2_lk2 = gamma2_of_mask(&G, G.adj[0] & G.adj[w]);
    int can_c = is_flag_contractible(&G, 0, w);
    if (!can_c) { fprintf(stderr, "FAIL C3 expected contractible!\n"); exit(1); }
    contract_edge(&G, 0, w);
    compute_5sphere_invariants(&G, f, h, gam);
    printf("Control 3b (contract edge 0-%d): g3 %lld -> %lld, expected delta=%lld, valid=%d\n",
           w, g3_mid, gam[3], -g2_lk2, verify_5sphere_local(&G));
    if (gam[3] != g3_before || !verify_5sphere_local(&G)) { fprintf(stderr, "FAIL C3b\n"); exit(1); }
    printf("ALL CHARNEY-DAVIS POSITIVE CONTROLS PASSED!\n\n");
}

int main(void) {
    rng_st = (uint64_t)time(NULL) ^ 0x517cc1b727220a95ULL;
    run_positive_controls();

    long long global_min_g3 = 999999;
    long long total_states = 0;
    long long total_subdivs = 0, total_splits = 0, total_contracts = 0;
    long long zero_g3_nonsusp = 0;
    long long max_delta_contract = 0;

    for (int run = 0; run < 60; run++) {
        FlagGraph G;
        int seed = run % 6;
        if (seed == 0) make_beta6(&G);
        else if (seed == 1) make_join_3cycles(&G, 4, 5, 5);
        else if (seed == 2) make_join_3cycles(&G, 4, 6, 6);
        else if (seed == 3) make_join_3cycles(&G, 5, 5, 5);
        else if (seed == 4) make_join_3cycles(&G, 5, 5, 6);
        else make_join_3cycles(&G, 4, 5, 7);

        long long f[7], h[7], gam[4];
        compute_5sphere_invariants(&G, f, h, gam);
        long long cur_g3 = gam[3];

        for (int step = 0; step < 300; step++) {
            total_states++;
            if (cur_g3 < global_min_g3) global_min_g3 = cur_g3;

            int best_cu = -1, best_cv = -1;
            long long best_drop = -1;
            int c_u[512], c_v[512], nc = 0;
            for (int u = 0; u < G.n; u++) {
                uint64_t m = G.adj[u] >> (u + 1);
                while (m) {
                    int v = u + 1 + __builtin_ctzll(m); m &= m - 1;
                    if (is_flag_contractible(&G, u, v)) {
                        long long drop = gamma2_of_mask(&G, G.adj[u] & G.adj[v]);
                        if (drop > max_delta_contract) max_delta_contract = drop;
                        if (cur_g3 - drop < 0) {
                            printf("\n!!! CHARNEY-DAVIS COUNTEREXAMPLE FOUND BY CONTRACTION !!!\n");
                            printf("Before: n=%d, gamma_3=%lld; contracting (%d,%d) drops by %lld -> %lld!\n",
                                   G.n, cur_g3, u, v, drop, cur_g3 - drop);
                            contract_edge(&G, u, v);
                            compute_5sphere_invariants(&G, f, h, gam);
                            printf("After: n=%d, gamma=(%lld,%lld,%lld,%lld), valid=%d\n",
                                   G.n, gam[0], gam[1], gam[2], gam[3], verify_5sphere_local(&G));
                            print_graph(&G);
                            return 0;
                        }
                        if (drop > best_drop) { best_drop = drop; best_cu = u; best_cv = v; }
                        if (nc < 512) { c_u[nc] = u; c_v[nc] = v; nc++; }
                    }
                }
            }

            if (cur_g3 == 0) {
                int is_susp = 0;
                for (int i = 0; i < G.n; i++) {
                    if (__builtin_popcountll(G.adj[i]) == G.n - 2) { is_susp = 1; break; }
                }
                if (!is_susp) zero_g3_nonsusp++;
            }

            if (cur_g3 <= 4 && (step % 15 == 0) && G.n >= 15 && G.n <= 28) {
                if (test_doubling_balls(&G, cur_g3)) {
                    print_graph(&G);
                }
            }

            if (best_drop > 0 && best_cu >= 0 && (xrng() % 100 < 70)) {
                contract_edge(&G, best_cu, best_cv);
                cur_g3 -= best_drop;
                total_contracts++;
            } else if (G.n >= 28 && nc > 0) {
                int pick = (int)(xrng() % nc);
                long long drop = gamma2_of_mask(&G, G.adj[c_u[pick]] & G.adj[c_v[pick]]);
                contract_edge(&G, c_u[pick], c_v[pick]);
                cur_g3 -= drop;
                total_contracts++;
            } else if (G.n < 32 && (xrng() % 100 < 25)) {
                FlagGraph G_bak = G;
                if (try_general_vertex_split(&G)) {
                    compute_5sphere_invariants(&G, f, h, gam);
                    if (gam[3] < 0) {
                        printf("\n!!! COUNTEREXAMPLE AFTER SPLIT?! gamma_3=%lld !!!\n", gam[3]);
                        print_graph(&G);
                        return 0;
                    }
                    if (gam[3] <= cur_g3 + 6 || (xrng() % 5 == 0)) {
                        cur_g3 = gam[3];
                        total_splits++;
                    } else {
                        G = G_bak;
                    }
                }
            } else if (G.n < 32) {
                int best_u = -1, best_v = -1;
                long long best_add = 999999;
                for (int k = 0; k < 20; k++) {
                    int u = (int)(xrng() % G.n);
                    uint64_t adj_u = G.adj[u];
                    if (!adj_u) continue;
                    int deg = __builtin_popcountll(adj_u);
                    int idx = (int)(xrng() % deg);
                    int v = -1;
                    uint64_t m = adj_u;
                    while (m) {
                        v = __builtin_ctzll(m); m &= m - 1;
                        if (idx-- == 0) break;
                    }
                    long long add = gamma2_of_mask(&G, G.adj[u] & G.adj[v]);
                    if (add < best_add) { best_add = add; best_u = u; best_v = v; }
                }
                if (best_u >= 0) {
                    subdivide_edge(&G, best_u, best_v);
                    cur_g3 += best_add;
                    total_subdivs++;
                }
            } else if (nc > 0) {
                int pick = (int)(xrng() % nc);
                long long drop = gamma2_of_mask(&G, G.adj[c_u[pick]] & G.adj[c_v[pick]]);
                contract_edge(&G, c_u[pick], c_v[pick]);
                cur_g3 -= drop;
                total_contracts++;
            }
        }
    }

    printf("=== CHARNEY-DAVIS PHASE 1 SUMMARY ===\n");
    printf("Total states visited: %lld\n", total_states);
    printf("Subdivs=%lld, GeneralSplits=%lld, Contractions=%lld\n", total_subdivs, total_splits, total_contracts);
    printf("Global min gamma_3 = %lld\n", global_min_g3);
    printf("Non-suspension flag 5-spheres with gamma_3 == 0 visited: %lld\n", zero_g3_nonsusp);
    printf("Max gamma_2(lk(e)) observed on a flag-contractible edge: %lld\n", max_delta_contract);
    return 0;
}
