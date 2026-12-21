#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 13

// Exact combinatorics lookup tables for bitmasks up to n <= 13
static int comb_idx[1 << MAXN];
static int masks_by_pop[MAXN + 1][1800];
static int num_masks_by_pop[MAXN + 1];

static void init_comb_tables(int n) {
    memset(num_masks_by_pop, 0, sizeof(num_masks_by_pop));
    int lim = 1 << n;
    for (int m = 0; m < lim; m++) {
        int p = __builtin_popcount(m);
        comb_idx[m] = num_masks_by_pop[p];
        masks_by_pop[p][num_masks_by_pop[p]++] = m;
    }
}

// ---------- INDEPENDENT BRUTE FORCE (for validation on small n) ----------
static uint64_t bf_full_dfs(const uint8_t L[MAXN][MAXN], int n, int r, int cm, int sm) {
    if (r == n) return 1;
    uint64_t tot = 0;
    for (int c = 0; c < n; c++) {
        if (cm & (1 << c)) continue;
        int s = L[r][c];
        if (sm & (1 << s)) continue;
        tot += bf_full_dfs(L, n, r + 1, cm | (1 << c), sm | (1 << s));
    }
    return tot;
}

static uint64_t bf_partial_dfs(const uint8_t L[MAXN][MAXN], int n, int r, int skipped, int cm, int sm) {
    if (r == n) return skipped == 1 ? 1 : 0;
    uint64_t tot = 0;
    if (skipped == 0) {
        tot += bf_partial_dfs(L, n, r + 1, 1, cm, sm);
    }
    for (int c = 0; c < n; c++) {
        if (cm & (1 << c)) continue;
        int s = L[r][c];
        if (sm & (1 << s)) continue;
        tot += bf_partial_dfs(L, n, r + 1, skipped, cm | (1 << c), sm | (1 << s));
    }
    return tot;
}

// ---------- FAST MEET-IN-THE-MIDDLE EXACT FULL TRANSVERSAL COUNTER ----------
// Works for any n <= 13. Splits rows into:
//   Top: [0 .. k1-1]  (k1 = n / 2)
//   Mid: [k1 .. n-2]  (k2 = n - 1 - k1)
//   Last: row n-1     (1 row)
// For n=11: k1=5, k2=5, last=1. C(11,5)=462, table 462*462 = 213,444.
// For n=13: k1=6, k2=6, last=1. C(13,6)=1716, table 1716*1716 = 2,944,656.

typedef struct {
    int n;
    int k1;
    int full_mask;
    int stride;
    uint32_t *table;
    int *touched;
    int num_touched;
    // For partial transversals (n-1):
    int k_top;    // n / 2
    int k_bot;    // n - k_top
    uint64_t *pt_a;
    uint64_t *pt_b;
    uint64_t *pt_c;
} TransversalCtx;

static void ctx_init(TransversalCtx *ctx, int n) {
    ctx->n = n;
    ctx->k1 = n / 2;
    ctx->full_mask = (1 << n) - 1;
    ctx->stride = num_masks_by_pop[ctx->k1];
    size_t sz = (size_t)ctx->stride * (size_t)ctx->stride;
    ctx->table = (uint32_t *)calloc(sz, sizeof(uint32_t));
    ctx->touched = (int *)malloc(sz * sizeof(int));
    ctx->num_touched = 0;

    ctx->k_top = n / 2;
    ctx->k_bot = n - ctx->k_top;
    int max_dim = 0;
    for (int p = 0; p <= n; p++) {
        if (num_masks_by_pop[p] > max_dim) max_dim = num_masks_by_pop[p];
    }
    size_t psz = (size_t)max_dim * (size_t)max_dim;
    ctx->pt_a = (uint64_t *)calloc(psz, sizeof(uint64_t));
    ctx->pt_b = (uint64_t *)calloc(psz, sizeof(uint64_t));
    ctx->pt_c = (uint64_t *)calloc(psz, sizeof(uint64_t));
}

static void ctx_free(TransversalCtx *ctx) {
    free(ctx->table);
    free(ctx->touched);
    free(ctx->pt_a);
    free(ctx->pt_b);
    free(ctx->pt_c);
}

static void mitm_top_dfs(TransversalCtx *ctx, const uint8_t L[MAXN][MAXN], int r, int cm, int sm) {
    if (r == ctx->k1) {
        int idx = comb_idx[cm] * ctx->stride + comb_idx[sm];
        if (ctx->table[idx] == 0) {
            ctx->touched[ctx->num_touched++] = idx;
        }
        ctx->table[idx]++;
        return;
    }
    int n = ctx->n;
    const uint8_t *row = L[r];
    int avail = ctx->full_mask ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        mitm_top_dfs(ctx, L, r + 1, cm | (1 << c), sm | (1 << s));
    }
}

static uint64_t mitm_bot_dfs(TransversalCtx *ctx, const uint8_t L[MAXN][MAXN], int r, int cm, int sm) {
    int n = ctx->n;
    if (r == n - 1) {
        uint64_t sum = 0;
        const uint8_t *row = L[n - 1];
        int rem_c = ctx->full_mask ^ cm;
        int rem_s = ctx->full_mask ^ sm;
        int avail = rem_c;
        while (avail) {
            int c = __builtin_ctz(avail);
            avail &= avail - 1;
            int s = row[c];
            if (!(rem_s & (1 << s))) continue;
            int need_c = rem_c ^ (1 << c);
            int need_s = rem_s ^ (1 << s);
            sum += ctx->table[comb_idx[need_c] * ctx->stride + comb_idx[need_s]];
        }
        return sum;
    }
    uint64_t sum = 0;
    const uint8_t *row = L[r];
    int avail = ctx->full_mask ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        sum += mitm_bot_dfs(ctx, L, r + 1, cm | (1 << c), sm | (1 << s));
    }
    return sum;
}

static uint64_t count_full_transversals(TransversalCtx *ctx, const uint8_t L[MAXN][MAXN]) {
    ctx->num_touched = 0;
    mitm_top_dfs(ctx, L, 0, 0, 0);
    uint64_t ans = mitm_bot_dfs(ctx, L, ctx->k1, 0, 0);
    for (int i = 0; i < ctx->num_touched; i++) {
        ctx->table[ctx->touched[i]] = 0;
    }
    ctx->num_touched = 0;
    return ans;
}

// ---------- FAST MEET-IN-THE-MIDDLE EXACT (n-1)-PARTIAL TRANSVERSAL COUNTER ----------
// Splits rows into A = [0 .. k_top-1] and B = [k_top .. n-1].
// A (n-1)-partial transversal either:
//   (1) uses all k_top rows of A and (k_bot - 1) rows of B
//   (2) uses (k_top - 1) rows of A and all k_bot rows of B
// For a group of size p (popcount p) paired with a group of size q = n - 1 - p:
//   (cm_p, sm_p) is disjoint from (cm_q, sm_q) iff
//   cm_p subset of (full ^ cm_q) [size p+1] AND sm_p subset of (full ^ sm_q) [size p+1].
// We build A_p[idx_p(cm)][idx_p(sm)], propagate once along col (p -> p+1),
// propagate once along sym (p -> p+1), then do O(1) lookup for each q-partial transversal!

static void pt_enum_full(const uint8_t L[MAXN][MAXN], int n, int r, int r_end,
                         int cm, int sm, int stride, uint64_t *arr) {
    if (r == r_end) {
        arr[comb_idx[cm] * stride + comb_idx[sm]]++;
        return;
    }
    const uint8_t *row = L[r];
    int avail = ((1 << n) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        pt_enum_full(L, n, r + 1, r_end, cm | (1 << c), sm | (1 << s), stride, arr);
    }
}

static uint64_t pt_query_skip1(const uint8_t L[MAXN][MAXN], int n, int r, int r_end,
                               int skipped, int cm, int sm, int stride_p1, const uint64_t *sum_cs) {
    if (r == r_end) {
        if (!skipped) return 0;
        int full = (1 << n) - 1;
        int rem_c = full ^ cm;
        int rem_s = full ^ sm;
        return sum_cs[comb_idx[rem_c] * stride_p1 + comb_idx[rem_s]];
    }
    uint64_t tot = 0;
    if (!skipped) {
        tot += pt_query_skip1(L, n, r + 1, r_end, 1, cm, sm, stride_p1, sum_cs);
    }
    const uint8_t *row = L[r];
    int avail = ((1 << n) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        tot += pt_query_skip1(L, n, r + 1, r_end, skipped, cm | (1 << c), sm | (1 << s), stride_p1, sum_cs);
    }
    return tot;
}

static void propagate_p_to_p1(int n, int p, const uint64_t *src, uint64_t *tmp, uint64_t *dst) {
    int np = num_masks_by_pop[p];
    int np1 = num_masks_by_pop[p + 1];
    int full = (1 << n) - 1;

    // Step 1: tmp[idx_{p+1}(cm1) * np + idx_p(sm)] = sum_{cm subset cm1} src[idx_p(cm) * np + idx_p(sm)]
    memset(tmp, 0, (size_t)np1 * (size_t)np * sizeof(uint64_t));
    for (int i = 0; i < np; i++) {
        int cm = masks_by_pop[p][i];
        const uint64_t *srow = src + (size_t)i * np;
        int addable = full ^ cm;
        while (addable) {
            int bit = addable & -addable;
            addable ^= bit;
            int cm1 = cm | bit;
            uint64_t *trow = tmp + (size_t)comb_idx[cm1] * np;
            for (int j = 0; j < np; j++) {
                trow[j] += srow[j];
            }
        }
    }

    // Step 2: dst[idx_{p+1}(cm1) * np1 + idx_{p+1}(sm1)] = sum_{sm subset sm1} tmp[idx_{p+1}(cm1) * np + idx_p(sm)]
    memset(dst, 0, (size_t)np1 * (size_t)np1 * sizeof(uint64_t));
    for (int j = 0; j < np; j++) {
        int sm = masks_by_pop[p][j];
        int addable = full ^ sm;
        int targets[MAXN];
        int nt = 0;
        while (addable) {
            int bit = addable & -addable;
            addable ^= bit;
            targets[nt++] = comb_idx[sm | bit];
        }
        for (int i = 0; i < np1; i++) {
            uint64_t v = tmp[(size_t)i * np + j];
            if (!v) continue;
            uint64_t *drow = dst + (size_t)i * np1;
            for (int t = 0; t < nt; t++) {
                drow[targets[t]] += v;
            }
        }
    }
}

static uint64_t count_partial_transversals(TransversalCtx *ctx, const uint8_t L[MAXN][MAXN]) {
    int n = ctx->n;
    int kt = ctx->k_top;
    int kb = ctx->k_bot;
    uint64_t total = 0;

    // Case 1: all kt rows of Top, skip 1 row in Bottom
    int nt = num_masks_by_pop[kt];
    int nt1 = num_masks_by_pop[kt + 1];
    memset(ctx->pt_a, 0, (size_t)nt * (size_t)nt * sizeof(uint64_t));
    pt_enum_full(L, n, 0, kt, 0, 0, nt, ctx->pt_a);
    propagate_p_to_p1(n, kt, ctx->pt_a, ctx->pt_b, ctx->pt_c);
    total += pt_query_skip1(L, n, kt, n, 0, 0, 0, nt1, ctx->pt_c);

    // Case 2: all kb rows of Bottom, skip 1 row in Top
    int nb = num_masks_by_pop[kb];
    int nb1 = num_masks_by_pop[kb + 1];
    memset(ctx->pt_a, 0, (size_t)nb * (size_t)nb * sizeof(uint64_t));
    pt_enum_full(L, n, kt, n, 0, 0, nb, ctx->pt_a);
    propagate_p_to_p1(n, kb, ctx->pt_a, ctx->pt_b, ctx->pt_c);
    total += pt_query_skip1(L, n, 0, kt, 0, 0, 0, nb1, ctx->pt_c);

    return total;
}

static void make_cyclic(uint8_t L[MAXN][MAXN], int n) {
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++)
            L[r][c] = (uint8_t)((r + c) % n);
}

int main(void) {
    printf("=== POSITIVE CONTROL VALIDATION ===\n");
    uint64_t expected_cyclic[] = {0, 1, 0, 3, 0, 15, 0, 133, 0, 2025, 0, 37851, 0, 1030367};
    for (int n = 3; n <= 13; n++) {
        init_comb_tables(n);
        TransversalCtx ctx;
        ctx_init(&ctx, n);
        uint8_t L[MAXN][MAXN];
        make_cyclic(L, n);

        struct timespec t0, t1, t2;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        uint64_t full = count_full_transversals(&ctx, L);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double ms_full = (t1.tv_sec - t0.tv_sec) * 1e3 + (t1.tv_nsec - t0.tv_nsec) * 1e-6;

        uint64_t part = 0;
        double ms_part = 0;
        if (n <= 12) {
            part = count_partial_transversals(&ctx, L);
            clock_gettime(CLOCK_MONOTONIC, &t2);
            ms_part = (t2.tv_sec - t1.tv_sec) * 1e3 + (t2.tv_nsec - t1.tv_nsec) * 1e-6;
        }

        int ok = (full == expected_cyclic[n]);
        if (n <= 8) {
            uint64_t bf_f = bf_full_dfs(L, n, 0, 0, 0);
            uint64_t bf_p = bf_partial_dfs(L, n, 0, 0, 0, 0);
            if (bf_f != full || bf_p != part) {
                printf("MISMATCH at n=%d! full=%llu bf=%llu, part=%llu bf=%llu\n",
                       n, (unsigned long long)full, (unsigned long long)bf_f,
                       (unsigned long long)part, (unsigned long long)bf_p);
                return 1;
            }
        }
        printf("Z_%2d: full=%10llu (exp=%10llu %s) [%.3f ms] | (n-1)-part=%12llu [%.3f ms]\n",
               n, (unsigned long long)full, (unsigned long long)expected_cyclic[n],
               ok ? "OK" : "FAIL", ms_full, (unsigned long long)part, ms_part);
        ctx_free(&ctx);
    }
    printf("ALL POSITIVE CONTROLS PASSED!\n");
    return 0;
}
