#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAX_N 20
#define MAX_K 4
#define MAX_STATES (1 << MAX_N)

static uint32_t *g_queue;
static uint32_t *g_dist;
static uint32_t *g_vis_stamp;
static uint32_t g_stamp = 1;

static uint32_t img_lo[MAX_K][1024];
static uint32_t img_hi[MAX_K][1024];

static void init_tables(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
    int lo_bits = n < 10 ? n : 10;
    int hi_bits = n > 10 ? n - 10 : 0;
    int lo_sz = 1 << lo_bits;
    int hi_sz = 1 << hi_bits;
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

static int is_synchronizing_fast(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
    uint8_t merged[MAX_N][MAX_N];
    memset(merged, 0, sizeof(merged));
    uint16_t pq[MAX_N * MAX_N];
    int head = 0, tail = 0;
    uint32_t inv[MAX_K][MAX_N];
    memset(inv, 0, sizeof(inv));
    for (int a = 0; a < k; a++)
        for (int s = 0; s < n; s++)
            inv[a][delta[a][s]] |= (1u << s);

    for (int i = 0; i < n; i++) {
        merged[i][i] = 1;
        pq[tail++] = (uint16_t)((i << 5) | i);
    }
    int count = 0;
    int total_pairs = n * (n - 1) / 2;
    while (head < tail) {
        uint16_t code = pq[head++];
        int u = code >> 5, v = code & 31;
        for (int a = 0; a < k; a++) {
            uint32_t pu = inv[a][u];
            uint32_t pv = inv[a][v];
            if (!pu || !pv) continue;
            uint32_t t1 = pu;
            while (t1) {
                int x = __builtin_ctz(t1); t1 &= t1 - 1;
                uint32_t t2 = pv;
                while (t2) {
                    int y = __builtin_ctz(t2); t2 &= t2 - 1;
                    int lo = x < y ? x : y;
                    int hi = x < y ? y : x;
                    if (!merged[lo][hi]) {
                        merged[lo][hi] = 1;
                        if (lo != hi) {
                            count++;
                            if (count == total_pairs) return 1;
                        }
                        pq[tail++] = (uint16_t)((lo << 5) | hi);
                    }
                }
            }
        }
    }
    return count == total_pairs;
}

static int exact_reset_threshold(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
    if (!is_synchronizing_fast(n, k, delta)) return -1;
    init_tables(n, k, delta);

    uint32_t full = (1u << n) - 1u;
    g_stamp++;
    if (g_stamp == 0) {
        memset(g_vis_stamp, 0, (1u << n) * sizeof(uint32_t));
        g_stamp = 1;
    }

    int head = 0, tail = 0;
    g_queue[tail++] = full;
    g_vis_stamp[full] = g_stamp;
    g_dist[full] = 0;

    while (head < tail) {
        uint32_t S = g_queue[head++];
        uint32_t d = g_dist[S] + 1;
        uint32_t lo = S & 1023u;
        uint32_t hi = S >> 10;
        for (int a = 0; a < k; a++) {
            uint32_t nxt = img_lo[a][lo] | img_hi[a][hi];
            if ((nxt & (nxt - 1u)) == 0) {
                return (int)d;
            }
            if (g_vis_stamp[nxt] != g_stamp) {
                g_vis_stamp[nxt] = g_stamp;
                g_dist[nxt] = d;
                g_queue[tail++] = nxt;
            }
        }
    }
    return -1;
}

static void test_controls(void) {
    printf("=== POSITIVE CONTROLS FOR CERNY (#264) ===\n");
    uint8_t d[MAX_K][MAX_N];
    for (int n = 4; n <= 14; n++) {
        for (int i = 0; i < n; i++) {
            d[0][i] = (uint8_t)((i + 1) % n);
            d[1][i] = (uint8_t)(i == n - 1 ? 0 : i);
        }
        int rt = exact_reset_threshold(n, 2, d);
        int expected = (n - 1) * (n - 1);
        printf("C_%2d: rt = %3d (expected %3d) %s\n", n, rt, expected, rt == expected ? "OK" : "FAIL");
        if (rt != expected) { exit(1); }
    }
    uint8_t kari[MAX_K][MAX_N] = {
        {1, 2, 0, 4, 5, 3},
        {0, 2, 3, 4, 1, 5}
    };
    printf("All Cerny C_4..C_14 controls PASSED!\n\n");
}

static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

static void print_dfa(int n, int k, const uint8_t d[MAX_K][MAX_N], int rt) {
    printf("DFA (n=%d, k=%d, rt=%d, cerny=%d):\n", n, k, rt, (n-1)*(n-1));
    for (int a = 0; a < k; a++) {
        printf("  a%d:", a);
        for (int i = 0; i < n; i++) printf(" %d", d[a][i]);
        printf("\n");
    }
    fflush(stdout);
}

static void rand_perm(int n, uint8_t *p) {
    for (int i = 0; i < n; i++) p[i] = (uint8_t)i;
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(xrand() % (uint64_t)(i + 1));
        uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

static void rand_defect1(int n, uint8_t *p) {
    rand_perm(n, p);
    int i = (int)(xrand() % (uint64_t)n);
    int j = (int)(xrand() % (uint64_t)(n - 1));
    if (j >= i) j++;
    p[i] = p[j];
}

static void init_candidate(int n, int k, uint8_t d[MAX_K][MAX_N], int mode) {
    if (mode == 0) {
        for (int a = 0; a < k - 1; a++) rand_perm(n, d[a]);
        rand_defect1(n, d[k - 1]);
    } else if (mode == 1) {
        for (int a = 0; a < k; a++) rand_defect1(n, d[a]);
    } else if (mode == 2) {
        for (int i = 0; i < n; i++) d[0][i] = (uint8_t)((i + 1) % n);
        for (int a = 1; a < k - 1; a++) rand_perm(n, d[a]);
        rand_defect1(n, d[k - 1]);
    } else {
        for (int a = 0; a < k; a++)
            for (int i = 0; i < n; i++)
                d[a][i] = (uint8_t)(xrand() % (uint64_t)n);
    }
}

static void mutate(int n, int k, uint8_t d[MAX_K][MAX_N]) {
    int r = (int)(xrand() % 10);
    int a = (int)(xrand() % (uint64_t)k);
    if (r < 5) {
        int i = (int)(xrand() % (uint64_t)n);
        d[a][i] = (uint8_t)(xrand() % (uint64_t)n);
    } else if (r < 8) {
        int i = (int)(xrand() % (uint64_t)n);
        int j = (int)(xrand() % (uint64_t)n);
        uint8_t t = d[a][i]; d[a][i] = d[a][j]; d[a][j] = t;
    } else {
        for (int m = 0; m < 2; m++) {
            int aa = (int)(xrand() % (uint64_t)k);
            int i = (int)(xrand() % (uint64_t)n);
            d[aa][i] = (uint8_t)(xrand() % (uint64_t)n);
        }
    }
}

static void search_nk(int n, int k, int restarts, int steps_per_restart, uint64_t seed) {
    rng_state = seed;
    int cerny = (n - 1) * (n - 1);
    int global_best = 0;
    uint8_t global_d[MAX_K][MAX_N];
    uint8_t cur[MAX_K][MAX_N], nxt[MAX_K][MAX_N];
    long long evals = 0;

    for (int r = 0; r < restarts; r++) {
        int rt = -1;
        for (int tries = 0; tries < 200 && rt < 0; tries++) {
            init_candidate(n, k, cur, (r + tries) % 4);
            rt = exact_reset_threshold(n, k, cur);
            evals++;
        }
        if (rt < 0) continue;
        if (rt > global_best) {
            global_best = rt;
            memcpy(global_d, cur, sizeof(cur));
            if (rt >= cerny) {
                printf("!!! HIT >= CERNY BOUND !!!\n");
                print_dfa(n, k, cur, rt);
            }
        }
        int cur_rt = rt;
        int no_imp = 0;
        for (int st = 0; st < steps_per_restart; st++) {
            memcpy(nxt, cur, sizeof(cur));
            mutate(n, k, nxt);
            int nrt = exact_reset_threshold(n, k, nxt);
            evals++;
            if (nrt < 0) continue;
            int accept = 0;
            if (nrt > cur_rt) {
                accept = 1;
                no_imp = 0;
            } else if (nrt == cur_rt && (xrand() % 10) < 4) {
                accept = 1;
                no_imp++;
            } else if (nrt >= cur_rt - 2 && (xrand() % 100) < 3) {
                accept = 1;
                no_imp++;
            } else {
                no_imp++;
            }
            if (accept) {
                memcpy(cur, nxt, sizeof(cur));
                cur_rt = nrt;
                if (cur_rt > global_best) {
                    global_best = cur_rt;
                    memcpy(global_d, cur, sizeof(cur));
                    if (cur_rt >= cerny) {
                        printf("!!! HIT >= CERNY BOUND !!!\n");
                        print_dfa(n, k, cur, cur_rt);
                    }
                }
            }
            if (no_imp > 300) break;
        }
    }
    printf("[n=%2d, k=%d] evals=%lld, best_rt=%d / %d (gap=%d)\n",
           n, k, evals, global_best, cerny, cerny - global_best);
    if (global_best >= cerny - 2) {
        print_dfa(n, k, global_d, global_best);
    }
}

int main(int argc, char **argv) {
    g_queue = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_dist = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_vis_stamp = (uint32_t *)calloc(MAX_STATES, sizeof(uint32_t));
    if (!g_queue || !g_dist || !g_vis_stamp) {
        fprintf(stderr, "OOM\n");
        return 1;
    }

    if (argc == 1) {
        test_controls();
        return 0;
    }
    int n = atoi(argv[1]);
    int k = atoi(argv[2]);
    int restarts = atoi(argv[3]);
    int steps = atoi(argv[4]);
    uint64_t seed = (uint64_t)strtoull(argv[5], NULL, 10);
    search_nk(n, k, restarts, steps, seed);
    return 0;
}
