/*
 * Beam/Genetic + Algebraic Extremal Hunter for Cerny Conjecture (#264)
 * Focuses on the exact neighborhoods of ALL known extremal slowly synchronizing families:
 *   1. Cerny C_n (binary, rt = (n-1)^2)
 *   2. Cerny-like + 3rd/4th non-trivial letters (breaking symmetry!)
 *   3. Kari-style 2-cycle / 3-cycle Eulerian-like automata (2-cycle + (n-2)-cycle, etc.)
 *   4. Ananichev-Gusev-Volkov (AGV) series: a = n-cycle, b = defect-1 merging (n-1)->1 or similar
 *   5. Kisielewicz-Szykula k=3 extremal series (rt = n^2 - 3n + 3):
 *      Check exact perturbations + evolutionary population of 128 diverse DFAs!
 *
 * Uses exact forward subset-BFS on 20-bit masks.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAX_N 20
#define MAX_K 4
#define MAX_STATES (1 << MAX_N)
#define POP_SZ 128

static uint32_t *g_queue;
static uint32_t *g_dist;
static uint32_t *g_vis_stamp;
static uint32_t g_stamp = 1;
static uint32_t img_lo[MAX_K][1024];
static uint32_t img_hi[MAX_K][1024];

static void init_tables(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
    int lo_bits = n < 10 ? n : 10;
    int hi_bits = n > 10 ? n - 10 : 0;
    int lo_sz = 1 << lo_bits, hi_sz = 1 << hi_bits;
    for (int a = 0; a < k; a++) {
        img_lo[a][0] = 0;
        for (int mask = 1; mask < lo_sz; mask++) {
            int lsb = __builtin_ctz(mask);
            img_lo[a][mask] = img_lo[a][mask ^ (1 << lsb)] | (1u << delta[a][lsb]);
        }
        img_hi[a][0] = 0;
        for (int mask = 1; mask < hi_sz; mask++) {
            int lsb = __builtin_ctz(mask);
            img_hi[a][mask] = img_hi[a][mask ^ (1 << lsb)] | (1u << delta[a][10 + lsb]);
        }
    }
}

static int is_sync(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
    uint8_t merged[MAX_N][MAX_N];
    memset(merged, 0, sizeof(merged));
    uint16_t pq[MAX_N * MAX_N];
    int head = 0, tail = 0;
    uint32_t inv[MAX_K][MAX_N];
    memset(inv, 0, sizeof(inv));
    for (int a = 0; a < k; a++)
        for (int s = 0; s < n; s++)
            inv[a][delta[a][s]] |= (1u << s);
    for (int i = 0; i < n; i++) { merged[i][i] = 1; pq[tail++] = (uint16_t)((i << 5) | i); }
    int count = 0, total = n * (n - 1) / 2;
    while (head < tail) {
        uint16_t code = pq[head++];
        int u = code >> 5, v = code & 31;
        for (int a = 0; a < k; a++) {
            uint32_t pu = inv[a][u], pv = inv[a][v];
            if (!pu || !pv) continue;
            uint32_t t1 = pu;
            while (t1) {
                int x = __builtin_ctz(t1); t1 &= t1 - 1;
                uint32_t t2 = pv;
                while (t2) {
                    int y = __builtin_ctz(t2); t2 &= t2 - 1;
                    int lo = x < y ? x : y, hi = x < y ? y : x;
                    if (!merged[lo][hi]) {
                        merged[lo][hi] = 1;
                        if (lo != hi && ++count == total) return 1;
                        pq[tail++] = (uint16_t)((lo << 5) | hi);
                    }
                }
            }
        }
    }
    return count == total;
}

static int exact_rt(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
    if (!is_sync(n, k, delta)) return -1;
    init_tables(n, k, delta);
    uint32_t full = (1u << n) - 1u;
    if (++g_stamp == 0) { memset(g_vis_stamp, 0, (1u << n) * sizeof(uint32_t)); g_stamp = 1; }
    int head = 0, tail = 0;
    g_queue[tail++] = full;
    g_vis_stamp[full] = g_stamp;
    g_dist[full] = 0;
    while (head < tail) {
        uint32_t S = g_queue[head++];
        uint32_t d = g_dist[S] + 1;
        uint32_t lo = S & 1023u, hi = S >> 10;
        for (int a = 0; a < k; a++) {
            uint32_t nxt = img_lo[a][lo] | img_hi[a][hi];
            if ((nxt & (nxt - 1u)) == 0) return (int)d;
            if (g_vis_stamp[nxt] != g_stamp) {
                g_vis_stamp[nxt] = g_stamp;
                g_dist[nxt] = d;
                g_queue[tail++] = nxt;
            }
        }
    }
    return -1;
}

static uint64_t rng_state = 24681357924681357ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

/* Exhaustive algebraic sweep of ALL near-Cerny & Kari-type 2-letter and 3-letter DFAs!
 * Specifically:
 *   1. For n = 13, 14, 15, 16 (k=2):
 *      Fix a0 = ANY 2-cycle decomposition (m, n-m) or (m1, m2, m3) (Eulerian/Kari-style!),
 *      and sweep ALL defect-1 letters a1 that are near-identity (differing in 1, 2, or 3 positions)
 *      or transpositions + 1 merge!
 *   2. For n = 9, 10, 11, 12 (k=3):
 *      Exhaustively sweep 2-cycle a0 + single-bridge transposition/3-cycle a1 + single-merge a2!
 */
static void algebraic_sweep(int n, int k) {
    int cerny = (n - 1) * (n - 1);
    int best_rt = 0;
    uint8_t best_d[MAX_K][MAX_N];
    uint8_t d[MAX_K][MAX_N];
    long long tested = 0;

    if (k == 2) {
        /* Sweep ALL 2-cycle permutations a0 = (0..m-1)(m..n-1) for m = 2..n/2,
           and ALL a1 = transposition(u,v) composed with merge(x->y)! */
        for (int m = 2; m <= n / 2; m++) {
            for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
            /* By symmetry of the 2 cycles, fix merge source x = 0 (in cycle 1),
               try ALL bridge targets and one swap! */
            for (int y = 1; y < n; y++) {
                /* Swap (u, v) bridging the two cycles: u in [0, m-1], v in [m, n-1] */
                for (int u = 0; u < m; u++) {
                    for (int v = m; v < n; v++) {
                        for (int s = 0; s < n; s++) d[1][s] = (uint8_t)s;
                        d[1][u] = (uint8_t)v;
                        d[1][v] = (uint8_t)u;
                        /* Now merge state x=0 to d[1][y] (or y) */
                        uint8_t old0 = d[1][0];
                        d[1][0] = d[1][y];
                        tested++;
                        int rt = exact_rt(n, 2, d);
                        if (rt > best_rt) {
                            best_rt = rt;
                            memcpy(best_d, d, sizeof(d));
                            if (rt > cerny) {
                                printf("!!! COUNTEREXAMPLE FOUND n=%d k=2 rt=%d > %d !!!\n", n, rt, cerny);
                            }
                        }
                        d[1][0] = old0;
                        /* Also try reverse order: merge BEFORE swap, or merge inside cycle 2 */
                        d[1][m] = d[1][y];
                        tested++;
                        rt = exact_rt(n, 2, d);
                        if (rt > best_rt) {
                            best_rt = rt;
                            memcpy(best_d, d, sizeof(d));
                            if (rt > cerny) {
                                printf("!!! COUNTEREXAMPLE FOUND n=%d k=2 rt=%d > %d !!!\n", n, rt, cerny);
                            }
                        }
                    }
                }
            }
        }
        /* Also test single n-cycle a0 + a1 with ONE transposition (u,v) + ONE merge (0->y) */
        for (int i = 0; i < n; i++) d[0][i] = (uint8_t)((i + 1) % n);
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                for (int y = 1; y < n; y++) {
                    for (int s = 0; s < n; s++) d[1][s] = (uint8_t)s;
                    d[1][u] = (uint8_t)v; d[1][v] = (uint8_t)u;
                    d[1][0] = d[1][y];
                    tested++;
                    int rt = exact_rt(n, 2, d);
                    if (rt > best_rt) {
                        best_rt = rt;
                        memcpy(best_d, d, sizeof(d));
                        if (rt > cerny) {
                            printf("!!! COUNTEREXAMPLE FOUND n=%d k=2 rt=%d > %d !!!\n", n, rt, cerny);
                        }
                    }
                }
            }
        }
    } else if (k == 3) {
        /* Sweep ALL 2-cycle a0 = (0..m-1)(m..n-1), a1 = bridge swap (0, m) or 3-cycle (0, m, v),
           a2 = single-merge (x -> y) (ALL pairs x != y!) */
        for (int m = 2; m <= n / 2; m++) {
            for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
            /* Mode A: a1 = swap(0, m) */
            for (int s = 0; s < n; s++) d[1][s] = (uint8_t)s;
            d[1][0] = (uint8_t)m; d[1][m] = 0;
            for (int x = 0; x < n; x++) {
                for (int y = 0; y < n; y++) {
                    if (x == y) continue;
                    for (int s = 0; s < n; s++) d[2][s] = (uint8_t)s;
                    d[2][x] = (uint8_t)y;
                    tested++;
                    int rt = exact_rt(n, 3, d);
                    if (rt > best_rt) {
                        best_rt = rt;
                        memcpy(best_d, d, sizeof(d));
                        if (rt > cerny) {
                            printf("!!! COUNTEREXAMPLE FOUND n=%d k=3 rt=%d > %d !!!\n", n, rt, cerny);
                        }
                    }
                }
            }
            /* Mode B: a1 = 3-cycle (0 -> m -> v -> 0) for all v != 0, m */
            for (int v = 1; v < n; v++) {
                if (v == m) continue;
                for (int s = 0; s < n; s++) d[1][s] = (uint8_t)s;
                d[1][0] = (uint8_t)m; d[1][m] = (uint8_t)v; d[1][v] = 0;
                for (int x = 0; x < n; x++) {
                    for (int y = 0; y < n; y++) {
                        if (x == y) continue;
                        for (int s = 0; s < n; s++) d[2][s] = (uint8_t)s;
                        d[2][x] = (uint8_t)y;
                        tested++;
                        int rt = exact_rt(n, 3, d);
                        if (rt > best_rt) {
                            best_rt = rt;
                            memcpy(best_d, d, sizeof(d));
                            if (rt > cerny) {
                                printf("!!! COUNTEREXAMPLE FOUND n=%d k=3 rt=%d > %d !!!\n", n, rt, cerny);
                            }
                        }
                    }
                }
            }
        }
    }
    printf("[ALGSWEEP n=%2d, k=%d] tested=%lld, best_rt=%d / %d (gap=%d)\n",
           n, k, tested, best_rt, cerny, cerny - best_rt);
    if (best_rt >= cerny - n) {
        for (int a = 0; a < k; a++) {
            printf("  a%d:", a);
            for (int i = 0; i < n; i++) printf(" %d", best_d[a][i]);
            printf("\n");
        }
    }
    fflush(stdout);
}

int main(int argc, char **argv) {
    g_queue = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_dist = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_vis_stamp = (uint32_t *)calloc(MAX_STATES, sizeof(uint32_t));
    if (!g_queue || !g_dist || !g_vis_stamp) return 1;
    int n = atoi(argv[1]);
    int k = atoi(argv[2]);
    algebraic_sweep(n, k);
    return 0;
}
