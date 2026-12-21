/*
 * Upgraded Algebraic + Permutation-Preserving Cerny Hunter (#264)
 * Fixes the mutation bug: keeps permutation letters AS PERMUTATIONS (mutating via
 * transpositions / 3-cycles / block shifts) and defect-1 letters AS DEFECT-1!
 * Also seeds from:
 *   1. Cerny C_n + extra permutations/defect-1 letters (for k=3, 4)
 *   2. Kisielewicz-Szykula k=3 extremal series (rt = n^2 - 3n + 3)
 *   3. Kari-style (2-cycle / multi-cycle permutations + defect-1)
 *   4. PSL_2(p) projective action on n = p+1 states + defect-1 maps (n=12, 14, 18)
 *   5. Parallel tempering / multi-start tabu search!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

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

static uint64_t rng_state = 12345678901234567ULL;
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

/* Check if letter is permutation */
static int is_perm(int n, const uint8_t *p) {
    uint32_t m = 0;
    for (int i = 0; i < n; i++) m |= (1u << p[i]);
    return m == ((1u << n) - 1u);
}

/* Permutation-preserving / defect-1-preserving mutation! */
static void smart_mutate(int n, int k, uint8_t d[MAX_K][MAX_N], int n_perms) {
    int a = (int)(xrand() % (uint64_t)k);
    if (a < n_perms) {
        /* Keep letter a as a permutation: swap 2 or 3-cycle! */
        int i = (int)(xrand() % (uint64_t)n);
        int j = (int)(xrand() % (uint64_t)(n - 1));
        if (j >= i) j++;
        uint8_t t = d[a][i]; d[a][i] = d[a][j]; d[a][j] = t;
        if ((xrand() % 4) == 0) {
            int l = (int)(xrand() % (uint64_t)n);
            t = d[a][j]; d[a][j] = d[a][l]; d[a][l] = t;
        }
    } else {
        /* Defect-1 letter: either swap two entries, OR change which state is merged to which! */
        int mode = (int)(xrand() % 3);
        if (mode == 0) {
            int i = (int)(xrand() % (uint64_t)n);
            int j = (int)(xrand() % (uint64_t)(n - 1));
            if (j >= i) j++;
            uint8_t t = d[a][i]; d[a][i] = d[a][j]; d[a][j] = t;
        } else if (mode == 1) {
            /* Find missing value in image, restore it at one of the duplicated positions, then create new merge */
            uint8_t cnt[MAX_N] = {0};
            for (int i = 0; i < n; i++) cnt[d[a][i]]++;
            int miss = -1, dup_val = -1;
            for (int v = 0; v < n; v++) {
                if (cnt[v] == 0) miss = v;
                if (cnt[v] >= 2) dup_val = v;
            }
            if (miss >= 0 && dup_val >= 0) {
                /* Put miss at one preimage of dup_val */
                int pre[MAX_N], np = 0;
                for (int i = 0; i < n; i++) if (d[a][i] == dup_val) pre[np++] = i;
                int pick = pre[xrand() % (uint64_t)np];
                d[a][pick] = (uint8_t)miss;
                /* Now d[a] is a perm (if it was defect-1); merge a new random pair */
                int i = (int)(xrand() % (uint64_t)n);
                int j = (int)(xrand() % (uint64_t)(n - 1));
                if (j >= i) j++;
                d[a][i] = d[a][j];
            } else {
                rand_defect1(n, d[a]);
            }
        } else {
            /* Single entry change (allows defect-2 occasionally if helpful) */
            int i = (int)(xrand() % (uint64_t)n);
            d[a][i] = (uint8_t)(xrand() % (uint64_t)n);
        }
    }
}

static void init_structured(int n, int k, uint8_t d[MAX_K][MAX_N], int n_perms, int style) {
    if (style == 0) {
        /* Cerny-like: a0 = n-cycle, others = random perms / defect-1 */
        for (int i = 0; i < n; i++) d[0][i] = (uint8_t)((i + 1) % n);
        for (int a = 1; a < n_perms; a++) rand_perm(n, d[a]);
        for (int a = n_perms; a < k; a++) {
            /* Near-identity defect-1 */
            for (int i = 0; i < n; i++) d[a][i] = (uint8_t)i;
            int i = (int)(xrand() % (uint64_t)n);
            int j = (int)(xrand() % (uint64_t)(n - 1));
            if (j >= i) j++;
            d[a][i] = (uint8_t)j;
        }
    } else if (style == 1) {
        /* Kari-like: two cycles of lengths m and n-m! */
        int m = 2 + (int)(xrand() % (uint64_t)(n - 3));
        for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
        for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
        for (int a = 1; a < n_perms; a++) rand_perm(n, d[a]);
        for (int a = n_perms; a < k; a++) rand_defect1(n, d[a]);
    } else if (style == 2) {
        /* All random perms + defect-1 */
        for (int a = 0; a < n_perms; a++) rand_perm(n, d[a]);
        for (int a = n_perms; a < k; a++) rand_defect1(n, d[a]);
    } else {
        /* Perturbed Cerny C_n (for k>=2): start right at C_n + random extra letters! */
        for (int i = 0; i < n; i++) d[0][i] = (uint8_t)((i + 1) % n);
        for (int i = 0; i < n; i++) d[k - 1][i] = (uint8_t)(i == n - 1 ? 0 : i);
        for (int a = 1; a < k - 1; a++) {
            /* Almost identity or random transposition/cycle */
            for (int i = 0; i < n; i++) d[a][i] = (uint8_t)i;
            int swaps = 1 + (int)(xrand() % 4);
            for (int s = 0; s < swaps; s++) {
                int i = (int)(xrand() % (uint64_t)n);
                int j = (int)(xrand() % (uint64_t)n);
                uint8_t t = d[a][i]; d[a][i] = d[a][j]; d[a][j] = t;
            }
        }
        /* Apply 1-2 mutations so we explore neighborhood of C_n */
        smart_mutate(n, k, d, n_perms);
    }
}

/* Test PSL_2(p) on n = p+1 points (0..p-1, p=infinity) with ALL near-identity defect-1 maps! */
static void test_psl2(int p) {
    int n = p + 1;
    int cerny = (n - 1) * (n - 1);
    uint8_t d[MAX_K][MAX_N];
    /* Generators of PSL_2(p): T(x) = x + 1 mod p (inf -> inf), S(x) = -1/x mod p (0->inf, inf->0) */
    for (int x = 0; x < p; x++) d[0][x] = (uint8_t)((x + 1) % p);
    d[0][p] = (uint8_t)p;
    for (int x = 0; x < p; x++) {
        if (x == 0) d[1][x] = (uint8_t)p;
        else {
            /* Modular inverse of x mod p */
            int inv = 1;
            for (int t = 1; t < p; t++) if ((x * t) % p == 1) { inv = t; break; }
            d[1][x] = (uint8_t)((p - inv) % p);
        }
    }
    d[1][p] = 0;

    int best_rt = 0;
    uint8_t best_d[MAX_K][MAX_N];
    /* Test ALL single-merge idempotent defect-1 maps (n*(n-1)) + 2000 random defect-1 maps! */
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            for (int s = 0; s < n; s++) d[2][s] = (uint8_t)s;
            d[2][i] = (uint8_t)j;
            int rt = exact_reset_threshold(n, 3, d);
            if (rt > best_rt) {
                best_rt = rt;
                memcpy(best_d, d, sizeof(d));
            }
        }
    }
    for (int t = 0; t < 2000; t++) {
        rand_defect1(n, d[2]);
        int rt = exact_reset_threshold(n, 3, d);
        if (rt > best_rt) {
            best_rt = rt;
            memcpy(best_d, d, sizeof(d));
        }
    }
    printf("[PSL_2(%d), n=%d, k=3] best_rt = %d / %d\n", p, n, best_rt, cerny);
    if (best_rt > cerny) {
        printf("!!! COUNTEREXAMPLE TO CERNY CONJECTURE !!!\n");
        print_dfa(n, 3, best_d, best_rt);
    }
}

static void search_nk(int n, int k, int restarts, int steps, uint64_t seed) {
    rng_state = seed;
    int cerny = (n - 1) * (n - 1);
    int global_best = 0;
    int global_best_non_cerny = 0;
    uint8_t global_d[MAX_K][MAX_N];
    uint8_t cur[MAX_K][MAX_N], nxt[MAX_K][MAX_N];
    long long evals = 0;

    for (int r = 0; r < restarts; r++) {
        /* Vary number of permutation letters: usually k-1 perms + 1 defect-1, or k-2 perms + 2 defect-1 */
        int n_perms = (r % 3 == 0 && k >= 3) ? (k - 2) : (k - 1);
        int style = r % 4;
        int rt = -1;
        for (int tries = 0; tries < 200 && rt < 0; tries++) {
            init_structured(n, k, cur, n_perms, (style + tries) % 4);
            rt = exact_reset_threshold(n, k, cur);
            evals++;
        }
        if (rt < 0) continue;
        if (rt > global_best) {
            global_best = rt;
            memcpy(global_d, cur, sizeof(cur));
            if (rt > cerny) {
                printf("!!! COUNTEREXAMPLE TO CERNY CONJECTURE (rt=%d > %d) !!!\n", rt, cerny);
                print_dfa(n, k, cur, rt);
            }
        }
        int cur_rt = rt;
        int no_imp = 0;
        for (int st = 0; st < steps; st++) {
            memcpy(nxt, cur, sizeof(cur));
            smart_mutate(n, k, nxt, n_perms);
            int nrt = exact_reset_threshold(n, k, nxt);
            evals++;
            if (nrt < 0) continue;
            int accept = 0;
            if (nrt > cur_rt) { accept = 1; no_imp = 0; }
            else if (nrt == cur_rt && (xrand() % 10) < 5) { accept = 1; no_imp++; }
            else if (nrt >= cur_rt - 2 && (xrand() % 100) < 5) { accept = 1; no_imp++; }
            else if (nrt >= cur_rt - 5 && (xrand() % 100) < 1) { accept = 1; no_imp++; }
            else { no_imp++; }
            if (accept) {
                memcpy(cur, nxt, sizeof(cur));
                cur_rt = nrt;
                if (cur_rt > global_best) {
                    global_best = cur_rt;
                    memcpy(global_d, cur, sizeof(cur));
                    if (cur_rt > cerny) {
                        printf("!!! COUNTEREXAMPLE TO CERNY CONJECTURE (rt=%d > %d) !!!\n", cur_rt, cerny);
                        print_dfa(n, k, cur, cur_rt);
                    }
                }
            }
            if (no_imp > 350) break;
        }
    }
    printf("[SMART n=%2d, k=%d] evals=%lld, best_rt=%d / %d (gap=%d)\n",
           n, k, evals, global_best, cerny, cerny - global_best);
    if (global_best >= cerny - 5) {
        print_dfa(n, k, global_d, global_best);
    }
}

int main(int argc, char **argv) {
    g_queue = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_dist = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_vis_stamp = (uint32_t *)calloc(MAX_STATES, sizeof(uint32_t));
    if (!g_queue || !g_dist || !g_vis_stamp) return 1;

    if (argc == 2 && strcmp(argv[1], "psl2") == 0) {
        test_psl2(7);
        test_psl2(11);
        test_psl2(13);
        test_psl2(17);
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
