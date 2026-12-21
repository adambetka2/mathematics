/*
 * Non-Eulerian Multi-Defect Evolutionary Beam Hunter for Cerny Conjecture (#264)
 * Explicitly explores NON-EULERIAN / NON-QUASI-EULERIAN regimes:
 *   - All letters defect-1 (or defect-1 + defect-2)
 *   - Asymmetric in-degrees (breaking Kari's Eulerian & Goel's 2026 degree-1 quasi-Eulerian bounds!)
 *   - Evolutionary beam of 64 diverse high-rt DFAs with crossover + local mutations!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAX_N 20
#define MAX_K 4
#define MAX_STATES (1 << MAX_N)
#define BEAM 64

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

static uint64_t rng_state = 314159265358979323ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

static void rand_perm(int n, uint8_t *p) {
    for (int i = 0; i < n; i++) p[i] = (uint8_t)i;
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(xrand() % (uint64_t)(i + 1));
        uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

static void rand_defect(int n, uint8_t *p, int def) {
    rand_perm(n, p);
    for (int d = 0; d < def; d++) {
        int i = (int)(xrand() % (uint64_t)n);
        int j = (int)(xrand() % (uint64_t)(n - 1));
        if (j >= i) j++;
        p[i] = p[j];
    }
}

typedef struct {
    uint8_t d[MAX_K][MAX_N];
    int rt;
    uint64_t hash;
} Cand;

static uint64_t hash_dfa(int n, int k, const uint8_t d[MAX_K][MAX_N]) {
    uint64_t h = 14695981039346656037ULL;
    for (int a = 0; a < k; a++)
        for (int i = 0; i < n; i++) {
            h ^= d[a][i];
            h *= 1099511628211ULL;
        }
    return h;
}

static int cmp_cand_desc(const void *a, const void *b) {
    return ((const Cand *)b)->rt - ((const Cand *)a)->rt;
}

/* Count defect of letter a: n - |Im(a)| */
static int letter_defect(int n, const uint8_t *p) {
    uint32_t m = 0;
    for (int i = 0; i < n; i++) m |= (1u << p[i]);
    return n - __builtin_popcount(m);
}

static void evo_multidefect(int n, int k, int gens, uint64_t seed) {
    rng_state = seed;
    int cerny = (n - 1) * (n - 1);
    Cand pop[BEAM * 5];
    int npop = 0;
    long long evals = 0;

    /* Initialize BEAM diverse multi-defect DFAs (all defect-1, or defect-1 + defect-2, or non-trivial perms+defect!) */
    while (npop < BEAM) {
        Cand c;
        int style = npop % 3;
        if (style == 0) {
            /* ALL letters defect-1 (strictly non-permutation, asymmetric!) */
            for (int a = 0; a < k; a++) rand_defect(n, c.d[a], 1);
        } else if (style == 1) {
            /* k-2 perms + 2 defect-1 (for k>=3) or 1 defect-1 + 1 defect-2 (for k==2) */
            if (k == 2) { rand_defect(n, c.d[0], 1); rand_defect(n, c.d[1], 2); }
            else {
                for (int a = 0; a < k - 2; a++) rand_perm(n, c.d[a]);
                rand_defect(n, c.d[k - 2], 1);
                rand_defect(n, c.d[k - 1], 1);
            }
        } else {
            /* 1 non-cyclic perm (or 2-cycle) + defect-1 letters */
            int m = 2 + (int)(xrand() % (uint64_t)(n - 3));
            for (int i = 0; i < m; i++) c.d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) c.d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
            for (int a = 1; a < k; a++) rand_defect(n, c.d[a], 1);
        }
        c.rt = exact_rt(n, k, c.d);
        evals++;
        if (c.rt > 0) {
            c.hash = hash_dfa(n, k, c.d);
            pop[npop++] = c;
        }
    }

    int best_ever = 0;
    uint8_t best_d[MAX_K][MAX_N];

    for (int g = 0; g < gens; g++) {
        int cur_sz = npop;
        for (int p = 0; p < cur_sz; p++) {
            /* Generate 4 offspring per parent */
            for (int ch = 0; ch < 4; ch++) {
                Cand child = pop[p];
                if (ch == 0 && cur_sz > 1) {
                    /* Letter-level crossover with another parent */
                    int o = (int)(xrand() % (uint64_t)cur_sz);
                    int a = (int)(xrand() % (uint64_t)k);
                    memcpy(child.d[a], pop[o].d[a], (size_t)n);
                }
                /* Mutate 1 or 2 entries/swaps while avoiding collapsing all defects to 0 */
                int nmut = 1 + (int)(xrand() % 2);
                for (int m = 0; m < nmut; m++) {
                    int a = (int)(xrand() % (uint64_t)k);
                    int r = (int)(xrand() % 3);
                    if (r == 0) {
                        int i = (int)(xrand() % (uint64_t)n);
                        int j = (int)(xrand() % (uint64_t)n);
                        uint8_t t = child.d[a][i]; child.d[a][i] = child.d[a][j]; child.d[a][j] = t;
                    } else if (r == 1) {
                        int i = (int)(xrand() % (uint64_t)n);
                        child.d[a][i] = (uint8_t)(xrand() % (uint64_t)n);
                    } else {
                        /* Restore missing image element and merge new pair (keeps defect-1) */
                        uint8_t cnt[MAX_N] = {0};
                        for (int i = 0; i < n; i++) cnt[child.d[a][i]]++;
                        int miss = -1, dup = -1;
                        for (int v = 0; v < n; v++) { if (cnt[v] == 0) miss = v; if (cnt[v] >= 2) dup = v; }
                        if (miss >= 0 && dup >= 0) {
                            for (int i = 0; i < n; i++) if (child.d[a][i] == dup) { child.d[a][i] = (uint8_t)miss; break; }
                            int i = (int)(xrand() % (uint64_t)n);
                            int j = (int)(xrand() % (uint64_t)(n - 1));
                            if (j >= i) j++;
                            child.d[a][i] = child.d[a][j];
                        }
                    }
                }
                /* Enforce total defect >= 2 (multi-defect regime!) */
                int tot_def = 0;
                for (int a = 0; a < k; a++) tot_def += letter_defect(n, child.d[a]);
                if (tot_def < 2) continue;
                /* Reject duplicate letters */
                int dup_let = 0;
                for (int a = 0; a < k; a++)
                    for (int b = a + 1; b < k; b++)
                        if (memcmp(child.d[a], child.d[b], (size_t)n) == 0) dup_let = 1;
                if (dup_let) continue;

                child.rt = exact_rt(n, k, child.d);
                evals++;
                if (child.rt > 0) {
                    child.hash = hash_dfa(n, k, child.d);
                    if (child.rt > best_ever) {
                        best_ever = child.rt;
                        memcpy(best_d, child.d, sizeof(best_d));
                        if (best_ever > cerny) {
                            printf("!!! COUNTEREXAMPLE TO CERNY CONJECTURE (n=%d, k=%d, rt=%d > %d) !!!\n",
                                   n, k, best_ever, cerny);
                            for (int a = 0; a < k; a++) {
                                printf("  a%d:", a);
                                for (int i = 0; i < n; i++) printf(" %d", best_d[a][i]);
                                printf("\n");
                            }
                            fflush(stdout);
                        }
                    }
                    pop[npop++] = child;
                }
            }
        }
        qsort(pop, (size_t)npop, sizeof(Cand), cmp_cand_desc);
        /* Deduplicate by hash and keep top BEAM */
        int keep = 0;
        for (int i = 0; i < npop && keep < BEAM; i++) {
            int seen = 0;
            for (int j = 0; j < keep; j++) if (pop[j].hash == pop[i].hash) { seen = 1; break; }
            if (!seen) pop[keep++] = pop[i];
        }
        npop = keep;
    }
    printf("[MULTIDEFECT n=%2d, k=%d] evals=%lld, best_rt=%d / %d (gap=%d)\n",
           n, k, evals, best_ever, cerny, cerny - best_ever);
    fflush(stdout);
}

int main(int argc, char **argv) {
    g_queue = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_dist = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_vis_stamp = (uint32_t *)calloc(MAX_STATES, sizeof(uint32_t));
    if (!g_queue || !g_dist || !g_vis_stamp) return 1;
    int n = atoi(argv[1]);
    int k = atoi(argv[2]);
    int gens = atoi(argv[3]);
    uint64_t seed = (uint64_t)strtoull(argv[4], NULL, 10);
    evo_multidefect(n, k, gens, seed);
    return 0;
}
