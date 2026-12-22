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

static void algebraic_sweep(int n, int k) {
    int cerny = (n - 1) * (n - 1);
    int best_rt = 0;
    uint8_t best_d[MAX_K][MAX_N];
    uint8_t d[MAX_K][MAX_N];
    long long tested = 0;

    if (k == 2) {
        for (int m = 2; m <= n / 2; m++) {
            for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
            for (int y = 1; y < n; y++) {
                for (int u = 0; u < m; u++) {
                    for (int v = m; v < n; v++) {
                        for (int s = 0; s < n; s++) d[1][s] = (uint8_t)s;
                        d[1][u] = (uint8_t)v;
                        d[1][v] = (uint8_t)u;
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
        for (int m = 2; m <= n / 2; m++) {
            for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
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
