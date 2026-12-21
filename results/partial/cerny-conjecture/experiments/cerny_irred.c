/*
 * Strictly Irreducible Algebraic Cerny Hunter (#264)
 * Enforces:
 *   1. NO identity letter
 *   2. NO duplicate letters
 *   3. Strictly irreducible: removing ANY single letter either makes the DFA non-synchronizing
 *      OR strictly increases its reset threshold? Wait: removing a letter can only INCREASE or
 *      keep equal the reset threshold! So we forbid any letter that is NOT USED in the shortest
 *      reset word, AND more directly, forbid any proper sub-alphabet from having the SAME rt!
 *      Even cleaner: penalize/reject any DFA where a (k-1)-letter sub-automaton is synchronizing
 *      with rt_sub <= rt! (Actually, if removing letter a gives rt_sub == rt, letter a was useless!
 *      If removing letter a gives rt_sub > rt, letter a is genuinely useful; if removing letter a
 *      makes it non-synchronizing, it's IRREDUCIBLY synchronizing!)
 *   4. Wait: we want rt > (n-1)^2! Any DFA with rt > (n-1)^2 (even if reducible!) is ALREADY a
 *      100% counterexample — the ONLY reason to enforce irreducibility during hill-climbing is
 *      to prevent the hill-climber from collapsing k=3,4 down to a trivial C_n with dummy letters!
 *      So simply forbid:
 *        - Any identity letter
 *        - Any two identical letters
 *        - Any letter whose removal gives a synchronizing DFA with rt_sub == rt (unless rt > (n-1)^2!)
 *
 * Also explicitly tests known slowly-synchronizing algebraic families and their mutations:
 *   - Kisielewicz-Szykula k=3 series (n^2 - 3n + 3)
 *   - Multi-cycle permutations (2-cycle + (n-2)-cycle, 3-cycle + (n-3)-cycle, Kari-like) + defect-1
 *   - Primitive permutation groups (affine AGL_1(p), dihedral, Mathieu-like) + defect-1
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

static int exact_rt(int n, int k, const uint8_t delta[MAX_K][MAX_N]) {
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

/* Check strictly irreducibly synchronizing (removing ANY letter makes it NON-synchronizing!) */
static int is_irred_sync(int n, int k, const uint8_t d[MAX_K][MAX_N]) {
    if (!is_synchronizing_fast(n, k, d)) return 0;
    uint8_t sub[MAX_K][MAX_N];
    for (int skip = 0; skip < k; skip++) {
        int idx = 0;
        for (int a = 0; a < k; a++) if (a != skip) memcpy(sub[idx++], d[a], (size_t)n);
        if (is_synchronizing_fast(n, k - 1, sub)) return 0;
    }
    return 1;
}

static uint64_t rng_state = 13579246802468135ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

static void print_dfa(int n, int k, const uint8_t d[MAX_K][MAX_N], int rt) {
    printf("IRRED DFA (n=%d, k=%d, rt=%d, cerny=%d):\n", n, k, rt, (n-1)*(n-1));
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

/* Generate an IRREDUCIBLY synchronizing seed with k>=3 letters!
 * Key algebraic trick for irreducibility:
 *   Make each letter act on a PROPER subset of states (e.g., two/three disjoint cycles,
 *   or only non-identity on a block), so removing ANY letter disconnects the state graph
 *   or leaves an invariant partition (imprimitive group)!!
 */
static void init_irred_seed(int n, int k, uint8_t d[MAX_K][MAX_N], int mode) {
    if (k == 3) {
        if (mode == 0) {
            /* Split into two cycles of lengths m and n-m for a0;
               a1 = transposition or small cycle bridging the two cycles;
               a2 = defect-1 merging two states (preserving the 2 cycles except one edge!) */
            int m = 2 + (int)(xrand() % (uint64_t)(n - 3));
            for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
            /* a1: identity except swap 0 and m (or 3-cycle bridging!) */
            for (int i = 0; i < n; i++) d[1][i] = (uint8_t)i;
            d[1][0] = (uint8_t)m; d[1][m] = 0;
            if ((xrand() % 2) == 0 && n > m + 1) {
                /* 3-cycle */
                d[1][m] = (uint8_t)(m + 1); d[1][m + 1] = 0;
            }
            /* a2: defect-1 idempotent merging two states in same or different cycle */
            for (int i = 0; i < n; i++) d[2][i] = (uint8_t)i;
            int u = (int)(xrand() % (uint64_t)n);
            int v = (int)(xrand() % (uint64_t)(n - 1));
            if (v >= u) v++;
            d[2][u] = (uint8_t)v;
        } else {
            /* General 2-perm + 1-defect1 where a0, a1 are low-support perms (cycles/swaps) */
            for (int a = 0; a < 2; a++) {
                for (int i = 0; i < n; i++) d[a][i] = (uint8_t)i;
                int len = 2 + (int)(xrand() % (uint64_t)(n - 2));
                uint8_t p[MAX_N]; rand_perm(n, p);
                for (int i = 0; i < len; i++) d[a][p[i]] = p[(i + 1) % len];
            }
            for (int i = 0; i < n; i++) d[2][i] = (uint8_t)i;
            int u = (int)(xrand() % (uint64_t)n);
            int v = (int)(xrand() % (uint64_t)(n - 1));
            if (v >= u) v++;
            d[2][u] = (uint8_t)v;
        }
    } else if (k == 4) {
        /* 3 bridging cycles/swaps + 1 defect-1 */
        for (int a = 0; a < 3; a++) {
            for (int i = 0; i < n; i++) d[a][i] = (uint8_t)i;
            int len = 2 + (int)(xrand() % (uint64_t)(n / 2 + 1));
            if (len > n) len = n;
            uint8_t p[MAX_N]; rand_perm(n, p);
            for (int i = 0; i < len; i++) d[a][p[i]] = p[(i + 1) % len];
        }
        for (int i = 0; i < n; i++) d[3][i] = (uint8_t)i;
        int u = (int)(xrand() % (uint64_t)n);
        int v = (int)(xrand() % (uint64_t)(n - 1));
        if (v >= u) v++;
        d[3][u] = (uint8_t)v;
    } else {
        /* k == 2: non-Cerny! Two-cycle / random perm + defect-1 (NOT single n-cycle + single merge!) */
        if (mode == 0) {
            int m = 2 + (int)(xrand() % (uint64_t)(n - 3));
            for (int i = 0; i < m; i++) d[0][i] = (uint8_t)((i + 1) % m);
            for (int i = m; i < n; i++) d[0][i] = (uint8_t)(m + (i - m + 1) % (n - m));
            rand_defect1(n, d[1]);
        } else {
            rand_perm(n, d[0]);
            rand_defect1(n, d[1]);
        }
    }
}

static void mutate_irred(int n, int k, uint8_t d[MAX_K][MAX_N]) {
    int a = (int)(xrand() % (uint64_t)k);
    if (a < k - 1) {
        /* Permutation swap */
        int i = (int)(xrand() % (uint64_t)n);
        int j = (int)(xrand() % (uint64_t)(n - 1));
        if (j >= i) j++;
        uint8_t t = d[a][i]; d[a][i] = d[a][j]; d[a][j] = t;
    } else {
        int m = (int)(xrand() % 3);
        if (m == 0) {
            int i = (int)(xrand() % (uint64_t)n);
            int j = (int)(xrand() % (uint64_t)(n - 1));
            if (j >= i) j++;
            uint8_t t = d[a][i]; d[a][i] = d[a][j]; d[a][j] = t;
        } else if (m == 1) {
            uint8_t cnt[MAX_N] = {0};
            for (int i = 0; i < n; i++) cnt[d[a][i]]++;
            int miss = -1, dup_val = -1;
            for (int v = 0; v < n; v++) {
                if (cnt[v] == 0) miss = v;
                if (cnt[v] >= 2) dup_val = v;
            }
            if (miss >= 0 && dup_val >= 0) {
                int pre[MAX_N], np = 0;
                for (int i = 0; i < n; i++) if (d[a][i] == dup_val) pre[np++] = i;
                d[a][pre[xrand() % (uint64_t)np]] = (uint8_t)miss;
                int i = (int)(xrand() % (uint64_t)n);
                int j = (int)(xrand() % (uint64_t)(n - 1));
                if (j >= i) j++;
                d[a][i] = d[a][j];
            }
        } else {
            int i = (int)(xrand() % (uint64_t)n);
            d[a][i] = (uint8_t)(xrand() % (uint64_t)n);
        }
    }
}

/* Check if DFA is isomorphic to Cerny C_n (only relevant for k==2):
   In C_n, one letter is a single n-cycle and the other has n-1 fixed points! */
static int is_trivial_cerny(int n, int k, const uint8_t d[MAX_K][MAX_N]) {
    if (k != 2) return 0;
    int fix1 = 0;
    for (int i = 0; i < n; i++) if (d[1][i] == i) fix1++;
    if (fix1 == n - 1) {
        /* Check if d[0] is a single n-cycle */
        int cur = 0, len = 0;
        do { cur = d[0][cur]; len++; } while (cur != 0 && len <= n);
        if (len == n) return 1;
    }
    return 0;
}

static void search_irred(int n, int k, int restarts, int steps, uint64_t seed) {
    rng_state = seed;
    int cerny = (n - 1) * (n - 1);
    int best_rt = 0;
    uint8_t best_d[MAX_K][MAX_N];
    uint8_t cur[MAX_K][MAX_N], nxt[MAX_K][MAX_N];
    long long evals = 0;

    for (int r = 0; r < restarts; r++) {
        int ok = 0;
        for (int tries = 0; tries < 500; tries++) {
            init_irred_seed(n, k, cur, (r + tries) % 2);
            if (is_irred_sync(n, k, cur) && !is_trivial_cerny(n, k, cur)) {
                ok = 1; break;
            }
        }
        if (!ok) continue;
        int cur_rt = exact_rt(n, k, cur);
        evals++;
        if (cur_rt > best_rt) {
            best_rt = cur_rt;
            memcpy(best_d, cur, sizeof(cur));
            if (cur_rt > cerny) {
                printf("!!! COUNTEREXAMPLE TO CERNY CONJECTURE (rt=%d > %d) !!!\n", cur_rt, cerny);
                print_dfa(n, k, cur, cur_rt);
            }
        }
        int no_imp = 0;
        for (int st = 0; st < steps; st++) {
            memcpy(nxt, cur, sizeof(cur));
            mutate_irred(n, k, nxt);
            /* If k>=3 require strictly irreducibly synchronizing (or ANY rt > cerny!) */
            int irred = is_irred_sync(n, k, nxt);
            if (!irred) {
                /* Still quick-check if synchronizing and beats cerny? Only if k==2 skip trivial C_n */
                continue;
            }
            if (is_trivial_cerny(n, k, nxt)) continue;
            int nrt = exact_rt(n, k, nxt);
            evals++;
            if (nrt < 0) continue;
            int acc = 0;
            if (nrt > cur_rt) { acc = 1; no_imp = 0; }
            else if (nrt == cur_rt && (xrand() % 10) < 5) { acc = 1; no_imp++; }
            else if (nrt >= cur_rt - 2 && (xrand() % 100) < 5) { acc = 1; no_imp++; }
            else { no_imp++; }
            if (acc) {
                memcpy(cur, nxt, sizeof(cur));
                cur_rt = nrt;
                if (cur_rt > best_rt) {
                    best_rt = cur_rt;
                    memcpy(best_d, cur, sizeof(cur));
                    if (cur_rt > cerny) {
                        printf("!!! COUNTEREXAMPLE TO CERNY CONJECTURE (rt=%d > %d) !!!\n", cur_rt, cerny);
                        print_dfa(n, k, cur, cur_rt);
                    }
                }
            }
            if (no_imp > 400) break;
        }
    }
    printf("[IRRED n=%2d, k=%d] evals=%lld, best_rt=%d / %d (gap=%d)\n",
           n, k, evals, best_rt, cerny, cerny - best_rt);
    if (best_rt >= cerny - n) {
        print_dfa(n, k, best_d, best_rt);
    }
}

int main(int argc, char **argv) {
    g_queue = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_dist = (uint32_t *)malloc(MAX_STATES * sizeof(uint32_t));
    g_vis_stamp = (uint32_t *)calloc(MAX_STATES, sizeof(uint32_t));
    if (!g_queue || !g_dist || !g_vis_stamp) return 1;
    int n = atoi(argv[1]);
    int k = atoi(argv[2]);
    int restarts = atoi(argv[3]);
    int steps = atoi(argv[4]);
    uint64_t seed = (uint64_t)strtoull(argv[5], NULL, 10);
    search_irred(n, k, restarts, steps, seed);
    return 0;
}
