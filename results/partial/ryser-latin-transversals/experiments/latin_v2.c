#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXN 13

// ---------- PRNG ----------
typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(Rng *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static void rng_seed(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}
static inline int rng_int(Rng *r, int b) { return (int)(rng_next(r) % (uint64_t)b); }
static inline double rng_dbl(Rng *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }

// ---------- COMBINATORIAL TABLES ----------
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

typedef struct { uint8_t a[MAXN][MAXN]; } Latin;

static int verify_latin(const Latin *L, int n) {
    int full = (1 << n) - 1;
    for (int r = 0; r < n; r++) {
        int m = 0;
        for (int c = 0; c < n; c++) {
            int s = L->a[r][c];
            if (s >= n) return 0;
            m |= (1 << s);
        }
        if (m != full) return 0;
    }
    for (int c = 0; c < n; c++) {
        int m = 0;
        for (int r = 0; r < n; r++) m |= (1 << L->a[r][c]);
        if (m != full) return 0;
    }
    return 1;
}

static void print_latin(const Latin *L, int n) {
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) printf("%2d ", L->a[r][c]);
        printf("\n");
    }
}

// ---------- PER-THREAD EXACT COUNTER ----------
typedef struct {
    int n, k1, full_mask, stride;
    uint16_t *table;
    int *touched, num_touched;
    int k_top, k_bot;
    uint32_t *pt_a, *pt_b, *pt_c;
} EvalCtx;

static void eval_ctx_init(EvalCtx *ctx, int n) {
    ctx->n = n;
    ctx->k1 = n / 2;
    ctx->full_mask = (1 << n) - 1;
    ctx->stride = num_masks_by_pop[ctx->k1];
    size_t sz = (size_t)ctx->stride * (size_t)ctx->stride;
    ctx->table = (uint16_t *)calloc(sz, sizeof(uint16_t));
    ctx->touched = (int *)malloc(sz * sizeof(int));
    ctx->num_touched = 0;

    ctx->k_top = n / 2;
    ctx->k_bot = n - ctx->k_top;
    int max_dim = 0;
    for (int p = 0; p <= n; p++) if (num_masks_by_pop[p] > max_dim) max_dim = num_masks_by_pop[p];
    size_t psz = (size_t)max_dim * (size_t)max_dim;
    ctx->pt_a = (uint32_t *)calloc(psz, sizeof(uint32_t));
    ctx->pt_b = (uint32_t *)calloc(psz, sizeof(uint32_t));
    ctx->pt_c = (uint32_t *)calloc(psz, sizeof(uint32_t));
}

static void eval_ctx_free(EvalCtx *ctx) {
    free(ctx->table); free(ctx->touched);
    free(ctx->pt_a); free(ctx->pt_b); free(ctx->pt_c);
}

static void mitm_top(EvalCtx *ctx, const Latin *L, int r, int cm, int sm) {
    if (r == ctx->k1) {
        int idx = comb_idx[cm] * ctx->stride + comb_idx[sm];
        if (ctx->table[idx] == 0) ctx->touched[ctx->num_touched++] = idx;
        ctx->table[idx]++;
        return;
    }
    const uint8_t *row = L->a[r];
    int avail = ctx->full_mask ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        mitm_top(ctx, L, r + 1, cm | (1 << c), sm | (1 << s));
    }
}

static uint64_t mitm_bot(EvalCtx *ctx, const Latin *L, int r, int cm, int sm) {
    int n = ctx->n;
    if (r == n - 1) {
        uint64_t sum = 0;
        const uint8_t *row = L->a[n - 1];
        int rem_c = ctx->full_mask ^ cm;
        int rem_s = ctx->full_mask ^ sm;
        int avail = rem_c;
        while (avail) {
            int c = __builtin_ctz(avail);
            avail &= avail - 1;
            int s = row[c];
            if (!(rem_s & (1 << s))) continue;
            sum += ctx->table[comb_idx[rem_c ^ (1 << c)] * ctx->stride + comb_idx[rem_s ^ (1 << s)]];
        }
        return sum;
    }
    uint64_t sum = 0;
    const uint8_t *row = L->a[r];
    int avail = ctx->full_mask ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        sum += mitm_bot(ctx, L, r + 1, cm | (1 << c), sm | (1 << s));
    }
    return sum;
}

static uint64_t count_full(EvalCtx *ctx, const Latin *L) {
    ctx->num_touched = 0;
    mitm_top(ctx, L, 0, 0, 0);
    uint64_t ans = mitm_bot(ctx, L, ctx->k1, 0, 0);
    for (int i = 0; i < ctx->num_touched; i++) ctx->table[ctx->touched[i]] = 0;
    ctx->num_touched = 0;
    return ans;
}

static void pt_enum_full(const Latin *L, int n, int r, int r_end,
                         int cm, int sm, int stride, uint32_t *arr) {
    if (r == r_end) { arr[comb_idx[cm] * stride + comb_idx[sm]]++; return; }
    const uint8_t *row = L->a[r];
    int avail = ((1 << n) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        pt_enum_full(L, n, r + 1, r_end, cm | (1 << c), sm | (1 << s), stride, arr);
    }
}

static uint64_t pt_query_skip1(const Latin *L, int n, int r, int r_end,
                               int skipped, int cm, int sm, int stride_p1, const uint32_t *sum_cs) {
    if (r == r_end) {
        if (!skipped) return 0;
        int full = (1 << n) - 1;
        return sum_cs[comb_idx[full ^ cm] * stride_p1 + comb_idx[full ^ sm]];
    }
    uint64_t tot = 0;
    if (!skipped) tot += pt_query_skip1(L, n, r + 1, r_end, 1, cm, sm, stride_p1, sum_cs);
    const uint8_t *row = L->a[r];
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

static void propagate_p_to_p1_u32(int n, int p, const uint32_t *src, uint32_t *tmp, uint32_t *dst) {
    int np = num_masks_by_pop[p], np1 = num_masks_by_pop[p + 1], full = (1 << n) - 1;
    memset(tmp, 0, (size_t)np1 * (size_t)np * sizeof(uint32_t));
    for (int i = 0; i < np; i++) {
        const uint32_t *srow = src + (size_t)i * np;
        int any = 0;
        for (int j = 0; j < np; j++) if (srow[j]) { any = 1; break; }
        if (!any) continue;
        int cm = masks_by_pop[p][i];
        int addable = full ^ cm;
        while (addable) {
            int bit = addable & -addable;
            addable ^= bit;
            uint32_t *trow = tmp + (size_t)comb_idx[cm | bit] * np;
            for (int j = 0; j < np; j++) trow[j] += srow[j];
        }
    }
    memset(dst, 0, (size_t)np1 * (size_t)np1 * sizeof(uint32_t));
    for (int j = 0; j < np; j++) {
        int sm = masks_by_pop[p][j];
        int addable = full ^ sm;
        int targets[MAXN], nt = 0;
        while (addable) {
            int bit = addable & -addable;
            addable ^= bit;
            targets[nt++] = comb_idx[sm | bit];
        }
        for (int i = 0; i < np1; i++) {
            uint32_t v = tmp[(size_t)i * np + j];
            if (!v) continue;
            uint32_t *drow = dst + (size_t)i * np1;
            for (int t = 0; t < nt; t++) drow[targets[t]] += v;
        }
    }
}

static uint64_t count_partial(EvalCtx *ctx, const Latin *L) {
    int n = ctx->n, kt = ctx->k_top, kb = ctx->k_bot;
    uint64_t total = 0;
    int nt = num_masks_by_pop[kt], nt1 = num_masks_by_pop[kt + 1];
    memset(ctx->pt_a, 0, (size_t)nt * (size_t)nt * sizeof(uint32_t));
    pt_enum_full(L, n, 0, kt, 0, 0, nt, ctx->pt_a);
    propagate_p_to_p1_u32(n, kt, ctx->pt_a, ctx->pt_b, ctx->pt_c);
    total += pt_query_skip1(L, n, kt, n, 0, 0, 0, nt1, ctx->pt_c);

    int nb = num_masks_by_pop[kb], nb1 = num_masks_by_pop[kb + 1];
    memset(ctx->pt_a, 0, (size_t)nb * (size_t)nb * sizeof(uint32_t));
    pt_enum_full(L, n, kt, n, 0, 0, nb, ctx->pt_a);
    propagate_p_to_p1_u32(n, kb, ctx->pt_a, ctx->pt_b, ctx->pt_c);
    total += pt_query_skip1(L, n, 0, kt, 0, 0, 0, nb1, ctx->pt_c);
    return total;
}

// ---------- MOVES & EXACT STEEPEST DESCENT OVER ALL KEMPE CYCLES ----------
static void move_jm(Latin *L, int n, Rng *rng) {
    int8_t M[MAXN][MAXN][MAXN];
    memset(M, 0, sizeof(M));
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++) M[r][c][L->a[r][c]] = 1;
    int improper = 0, ir = 0, ic = 0, is = 0, steps = 0;
    do {
        int r0, c0, s0;
        if (!improper) {
            do { r0 = rng_int(rng, n); c0 = rng_int(rng, n); s0 = rng_int(rng, n); }
            while (M[r0][c0][s0] != 0);
        } else { r0 = ir; c0 = ic; s0 = is; }

        int rc[2], nr = 0, cc[2], nc = 0, sc[2], ns = 0;
        for (int r = 0; r < n; r++) if (M[r][c0][s0] == 1) rc[nr++] = r;
        for (int c = 0; c < n; c++) if (M[r0][c][s0] == 1) cc[nc++] = c;
        for (int s = 0; s < n; s++) if (M[r0][c0][s] == 1) sc[ns++] = s;
        int r1 = rc[nr == 1 ? 0 : rng_int(rng, 2)];
        int c1 = cc[nc == 1 ? 0 : rng_int(rng, 2)];
        int s1 = sc[ns == 1 ? 0 : rng_int(rng, 2)];

        M[r0][c0][s0]++; M[r1][c1][s0]++; M[r1][c0][s1]++; M[r0][c1][s1]++;
        M[r1][c0][s0]--; M[r0][c1][s0]--; M[r0][c0][s1]--; M[r1][c1][s1]--;
        if (M[r1][c1][s1] == -1) { improper = 1; ir = r1; ic = c1; is = s1; }
        else improper = 0;
        steps++;
    } while (improper && steps < 4000);
    if (!improper) {
        for (int r = 0; r < n; r++)
            for (int c = 0; c < n; c++)
                for (int s = 0; s < n; s++)
                    if (M[r][c][s] == 1) { L->a[r][c] = (uint8_t)s; break; }
    }
}

static int random_cycle_move(Latin *L, int n, Rng *rng) {
    int type = rng_int(rng, 3);
    int a = rng_int(rng, n), b = rng_int(rng, n - 1);
    if (b >= a) b++;

    int vis[MAXN] = {0}, cyc[MAXN][MAXN], clen[MAXN], ncyc = 0;
    if (type == 0) { // rows
        uint8_t pos2[MAXN];
        for (int c = 0; c < n; c++) pos2[L->a[b][c]] = (uint8_t)c;
        for (int c = 0; c < n; c++) if (!vis[c]) {
            int cur = c, len = 0;
            while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = pos2[L->a[a][cur]]; }
            clen[ncyc++] = len;
        }
        if (ncyc <= 1) return 0;
        int pick = rng_int(rng, ncyc);
        for (int i = 0; i < clen[pick]; i++) {
            int c = cyc[pick][i];
            uint8_t t = L->a[a][c]; L->a[a][c] = L->a[b][c]; L->a[b][c] = t;
        }
    } else if (type == 1) { // cols
        uint8_t pos2[MAXN];
        for (int r = 0; r < n; r++) pos2[L->a[r][b]] = (uint8_t)r;
        for (int r = 0; r < n; r++) if (!vis[r]) {
            int cur = r, len = 0;
            while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = pos2[L->a[cur][a]]; }
            clen[ncyc++] = len;
        }
        if (ncyc <= 1) return 0;
        int pick = rng_int(rng, ncyc);
        for (int i = 0; i < clen[pick]; i++) {
            int r = cyc[pick][i];
            uint8_t t = L->a[r][a]; L->a[r][a] = L->a[r][b]; L->a[r][b] = t;
        }
    } else { // syms
        uint8_t c1[MAXN], c2[MAXN], r2c[MAXN];
        for (int r = 0; r < n; r++)
            for (int c = 0; c < n; c++) {
                if (L->a[r][c] == a) c1[r] = (uint8_t)c;
                else if (L->a[r][c] == b) { c2[r] = (uint8_t)c; r2c[c] = (uint8_t)r; }
            }
        for (int r = 0; r < n; r++) if (!vis[r]) {
            int cur = r, len = 0;
            while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = r2c[c1[cur]]; }
            clen[ncyc++] = len;
        }
        if (ncyc <= 1) return 0;
        int pick = rng_int(rng, ncyc);
        for (int i = 0; i < clen[pick]; i++) {
            int r = cyc[pick][i];
            L->a[r][c1[r]] = (uint8_t)b;
            L->a[r][c2[r]] = (uint8_t)a;
        }
    }
    return 1;
}

static void random_move(Latin *L, int n, Rng *rng) {
    if (rng_int(rng, 100) < 75) {
        if (!random_cycle_move(L, n, rng)) move_jm(L, n, rng);
    } else {
        move_jm(L, n, rng);
    }
}

static int G_N = 11, G_MODE = 0, G_THREADS = 10;
static double G_SECS = 30.0;
static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static uint64_t G_BEST_VAL = UINT64_MAX;
static Latin G_BEST_LATIN;
static atomic_uint_fast64_t G_EVALS = 0;
static atomic_int G_STOP = 0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static uint64_t eval_L(EvalCtx *ctx, const Latin *L) {
    atomic_fetch_add(&G_EVALS, 1);
    return (G_MODE == 0) ? count_full(ctx, L) : count_partial(ctx, L);
}

// Exact steepest-descent polish over ALL single row/col/symbol Kempe cycle swaps!
static uint64_t steepest_kempe_polish(EvalCtx *ctx, Latin *L, uint64_t cur_val, double t_end) {
    int n = ctx->n;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        uint64_t best_val = cur_val;
        Latin best_L = *L;
        int improved = 0;

        // 1. All row pairs
        for (int r1 = 0; r1 < n; r1++) {
            for (int r2 = r1 + 1; r2 < n; r2++) {
                uint8_t pos2[MAXN];
                for (int c = 0; c < n; c++) pos2[L->a[r2][c]] = (uint8_t)c;
                int vis[MAXN] = {0}, cyc[MAXN][MAXN], clen[MAXN], ncyc = 0;
                for (int c = 0; c < n; c++) if (!vis[c]) {
                    int cur = c, len = 0;
                    while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = pos2[L->a[r1][cur]]; }
                    clen[ncyc++] = len;
                }
                if (ncyc <= 1) continue;
                int lim = (ncyc == 2) ? 1 : ncyc; // complement of 2-cycle is same up to row swap
                for (int k = 0; k < lim; k++) {
                    Latin cand = *L;
                    for (int i = 0; i < clen[k]; i++) {
                        int c = cyc[k][i];
                        uint8_t t = cand.a[r1][c]; cand.a[r1][c] = cand.a[r2][c]; cand.a[r2][c] = t;
                    }
                    uint64_t v = eval_L(ctx, &cand);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done_iter; }
                }
            }
        }
        // 2. All col pairs
        for (int c1 = 0; c1 < n; c1++) {
            for (int c2 = c1 + 1; c2 < n; c2++) {
                uint8_t pos2[MAXN];
                for (int r = 0; r < n; r++) pos2[L->a[r][c2]] = (uint8_t)r;
                int vis[MAXN] = {0}, cyc[MAXN][MAXN], clen[MAXN], ncyc = 0;
                for (int r = 0; r < n; r++) if (!vis[r]) {
                    int cur = r, len = 0;
                    while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = pos2[L->a[cur][c1]]; }
                    clen[ncyc++] = len;
                }
                if (ncyc <= 1) continue;
                int lim = (ncyc == 2) ? 1 : ncyc;
                for (int k = 0; k < lim; k++) {
                    Latin cand = *L;
                    for (int i = 0; i < clen[k]; i++) {
                        int r = cyc[k][i];
                        uint8_t t = cand.a[r][c1]; cand.a[r][c1] = cand.a[r][c2]; cand.a[r][c2] = t;
                    }
                    uint64_t v = eval_L(ctx, &cand);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done_iter; }
                }
            }
        }
        // 3. All symbol pairs
        for (int s1 = 0; s1 < n; s1++) {
            for (int s2 = s1 + 1; s2 < n; s2++) {
                uint8_t c1[MAXN], c2[MAXN], r2c[MAXN];
                for (int r = 0; r < n; r++)
                    for (int c = 0; c < n; c++) {
                        if (L->a[r][c] == s1) c1[r] = (uint8_t)c;
                        else if (L->a[r][c] == s2) { c2[r] = (uint8_t)c; r2c[c] = (uint8_t)r; }
                    }
                int vis[MAXN] = {0}, cyc[MAXN][MAXN], clen[MAXN], ncyc = 0;
                for (int r = 0; r < n; r++) if (!vis[r]) {
                    int cur = r, len = 0;
                    while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = r2c[c1[cur]]; }
                    clen[ncyc++] = len;
                }
                if (ncyc <= 1) continue;
                int lim = (ncyc == 2) ? 1 : ncyc;
                for (int k = 0; k < lim; k++) {
                    Latin cand = *L;
                    for (int i = 0; i < clen[k]; i++) {
                        int r = cyc[k][i];
                        cand.a[r][c1[r]] = (uint8_t)s2;
                        cand.a[r][c2[r]] = (uint8_t)s1;
                    }
                    uint64_t v = eval_L(ctx, &cand);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done_iter; }
                }
            }
        }

    done_iter:
        if (!improved) break;
        *L = best_L;
        cur_val = best_val;
        if (cur_val == 0) break;
    }
    return cur_val;
}

// ---------- STRUCTURED SEEDS ----------
static void seed_cyclic(Latin *L, int n) {
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++) L->a[r][c] = (uint8_t)((r + c) % n);
}

// Closed-form (m+1)-bad-cell parity-obstructed square with Z_m subsquare for n = 2m+1 (m even: n=5,9,13)!
static void seed_wanless_block_4k1(Latin *L, int n) {
    int m = (n - 1) / 2; // 4 for n=9, 6 for n=13
    // A = {0..m} (size m+1), B = {m+1..2m} (size m)
    for (int r = 0; r <= m; r++) {
        for (int j = 0; j < m; j++) {
            L->a[r][m + 1 + j] = (uint8_t)((r + j) % (m + 1));
            L->a[m + 1 + j][r] = (uint8_t)((r + j) % (m + 1));
        }
    }
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            L->a[m + 1 + i][m + 1 + j] = (uint8_t)(m + 1 + ((i + j) % m));
    for (int r = 0; r <= m; r++) {
        for (int c = 0; c <= m; c++) {
            if (r == c) L->a[r][c] = (uint8_t)((r + m) % (m + 1));
            else L->a[r][c] = (uint8_t)(m + ((r - c + m + 1) % (m + 1)));
        }
    }
}

// Prolongation of an (n-1)x(n-1) square that is 1-intercalate away from Z_{n-1} (or D_{(n-1)/2})!
// Gives an n x n Latin square that agrees with Z_{n-1} on ~86% of the top-left (n-1)x(n-1) block!
static int find_one_transversal_dfs(const Latin *L, int m, int r, int cm, int sm, int *out_c) {
    if (r == m) return 1;
    int avail = ((1 << m) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        int s = L->a[r][c];
        if (sm & (1 << s)) continue;
        out_c[r] = c;
        if (find_one_transversal_dfs(L, m, r + 1, cm | (1 << c), sm | (1 << s), out_c)) return 1;
    }
    return 0;
}

static void seed_near_cyclic_prolong(Latin *L, int n, Rng *rng, int base_kind) {
    int m = n - 1; // even! e.g. m=10 for n=11, m=8 for n=9, m=12 for n=13
    Latin sub;
    if (base_kind == 0) {
        seed_cyclic(&sub, m);
    } else if (base_kind == 1 && (m % 2 == 0)) {
        // Dihedral D_{m/2}
        int h = m / 2;
        for (int r = 0; r < m; r++)
            for (int c = 0; c < m; c++) {
                int rr = r >= h, cr = c >= h, ra = r % h, ca = c % h;
                int s;
                if (!rr && !cr) s = (ra + ca) % h;
                else if (!rr && cr) s = h + ((ca - ra + h) % h);
                else if (rr && !cr) s = h + ((ra + ca) % h);
                else s = (ca - ra + h) % h;
                sub.a[r][c] = (uint8_t)s;
            }
    } else {
        seed_cyclic(&sub, m);
    }

    // Flip 1 (or 2) intercalate(s) in sub until it has a full transversal!
    // In Z_m (m even), (r, c), (r, c+m/2), (r+m/2, c), (r+m/2, c+m/2) is ALWAYS an intercalate!
    int h = m / 2;
    int tr_c[MAXN];
    int ok = 0;
    for (int tries = 0; tries < 50 && !ok; tries++) {
        Latin tmp = sub;
        int nflips = 1 + (tries / 15);
        for (int f = 0; f < nflips; f++) {
            if (base_kind == 0 && f == 0) {
                int r0 = rng_int(rng, h), c0 = rng_int(rng, h);
                uint8_t a = tmp.a[r0][c0], b = tmp.a[r0][c0 + h];
                tmp.a[r0][c0] = b; tmp.a[r0][c0 + h] = a;
                tmp.a[r0 + h][c0] = a; tmp.a[r0 + h][c0 + h] = b;
            } else {
                random_move(&tmp, m, rng);
            }
        }
        if (find_one_transversal_dfs(&tmp, m, 0, 0, 0, tr_c)) {
            sub = tmp;
            ok = 1;
        }
    }
    if (!ok) { seed_cyclic(L, n); return; }

    // Prolong sub along tr_c to size n!
    for (int r = 0; r < m; r++)
        for (int c = 0; c < m; c++) L->a[r][c] = sub.a[r][c];
    for (int r = 0; r < m; r++) {
        int c = tr_c[r];
        uint8_t s = L->a[r][c];
        L->a[r][c] = (uint8_t)m;
        L->a[r][m] = s;
        L->a[m][c] = s;
    }
    L->a[m][m] = (uint8_t)m;
}

// Even-order group tables for #485:
// n=10: Z_10, D_5
// n=12: Z_12, Z_2 x Z_6, D_6, A_4, Dic_3
static void seed_group_even(Latin *L, int n, int which) {
    if (which == 0) { seed_cyclic(L, n); return; }
    if (n == 10) {
        // D_5
        for (int r = 0; r < 10; r++)
            for (int c = 0; c < 10; c++) {
                int rr = r >= 5, cr = c >= 5, ra = r % 5, ca = c % 5;
                int s = (!rr && !cr) ? (ra + ca) % 5 :
                        (!rr && cr) ? 5 + ((ca - ra + 5) % 5) :
                        (rr && !cr) ? 5 + ((ra + ca) % 5) : (ca - ra + 5) % 5;
                L->a[r][c] = (uint8_t)s;
            }
        return;
    }
    if (n == 12) {
        if (which == 1) {
            // Z_2 x Z_6
            for (int r = 0; r < 12; r++)
                for (int c = 0; c < 12; c++)
                    L->a[r][c] = (uint8_t)(((r / 6) ^ (c / 6)) * 6 + ((r % 6 + c % 6) % 6));
        } else if (which == 2) {
            // D_6
            for (int r = 0; r < 12; r++)
                for (int c = 0; c < 12; c++) {
                    int rr = r >= 6, cr = c >= 6, ra = r % 6, ca = c % 6;
                    int s = (!rr && !cr) ? (ra + ca) % 6 :
                            (!rr && cr) ? 6 + ((ca - ra + 6) % 6) :
                            (rr && !cr) ? 6 + ((ra + ca) % 6) : (ca - ra + 6) % 6;
                    L->a[r][c] = (uint8_t)s;
                }
        } else if (which == 3) {
            // Dic_3
            for (int r = 0; r < 12; r++)
                for (int c = 0; c < 12; c++) {
                    int rb = r >= 6, cb = c >= 6, ri = r % 6, ci = c % 6;
                    int s = (!rb && !cb) ? (ri + ci) % 6 :
                            (!rb && cb) ? 6 + ((ri + ci) % 6) :
                            (rb && !cb) ? 6 + ((ri - ci + 6) % 6) : (ri - ci + 9) % 6;
                    L->a[r][c] = (uint8_t)s;
                }
        } else {
            // A_4 = V_4 semidirect Z_3 (elements (v in 0..3, t in 0..2))
            // Z_3 acts on V_4 by cycling 1->2->3->1, 0->0
            const int act[3][4] = {{0,1,2,3}, {0,2,3,1}, {0,3,1,2}};
            for (int r = 0; r < 12; r++)
                for (int c = 0; c < 12; c++) {
                    int rv = r % 4, rt = r / 4;
                    int cv = c % 4, ct = c / 4;
                    int sv = rv ^ act[rt][cv];
                    int st = (rt + ct) % 3;
                    L->a[r][c] = (uint8_t)(st * 4 + sv);
                }
        }
        return;
    }
    seed_cyclic(L, n);
}

// Parity-biased Z_2 seed for any odd n
static void seed_z2_parity(Latin *L, int n, Rng *rng) {
    if (n % 4 == 1) { seed_wanless_block_4k1(L, n); return; }
    // For n = 11: k_odd = 5 (15 bad cells)
    seed_cyclic(L, n);
    for (int i = 0; i < 20; i++) move_jm(L, n, rng);
    int k_odd = (n / 2) | 1;
    int cur = 0;
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++)
            if (((r < k_odd) ^ (c < k_odd) ^ (L->a[r][c] < k_odd)) == 1) cur++;
    for (int it = 0; it < 3000; it++) {
        Latin cand = *L;
        random_move(&cand, n, rng);
        int sc = 0;
        for (int r = 0; r < n; r++)
            for (int c = 0; c < n; c++)
                if (((r < k_odd) ^ (c < k_odd) ^ (cand.a[r][c] < k_odd)) == 1) sc++;
        double T = 1.5 * pow(0.03, (double)it / 3000.0);
        if (sc <= cur || rng_dbl(rng) < exp((cur - sc) / T)) { *L = cand; cur = sc; }
    }
}

static void report_if_best(const Latin *L, uint64_t val, int tid, double t0) {
    if (val < G_BEST_VAL) {
        pthread_mutex_lock(&G_LOCK);
        if (val < G_BEST_VAL) {
            G_BEST_VAL = val;
            G_BEST_LATIN = *L;
            printf("[t=%.1fs T%d] NEW GLOBAL BEST: %llu (valid=%d)\n",
                   now_sec() - t0, tid, (unsigned long long)val, verify_latin(L, G_N));
            fflush(stdout);
            if (val == 0) atomic_store(&G_STOP, 1);
        }
        pthread_mutex_unlock(&G_LOCK);
    }
}

typedef struct { int tid; double t0; } WArg;

static void *worker_v2(void *argp) {
    WArg *wa = (WArg *)argp;
    int tid = wa->tid, n = G_N;
    double t_end = wa->t0 + G_SECS;

    Rng rng;
    rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(tid + 31) * 0x9e3779b97f4a7c15ULL));
    EvalCtx ctx;
    eval_ctx_init(&ctx, n);

    int restart = 0;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        Latin cur;
        int kind = (tid + restart * 3) % 8;
        restart++;

        if (G_MODE == 0) {
            if (kind == 0 || kind == 1) seed_near_cyclic_prolong(&cur, n, &rng, 0);
            else if (kind == 2) seed_near_cyclic_prolong(&cur, n, &rng, 1);
            else if (kind == 3 || kind == 4) seed_z2_parity(&cur, n, &rng);
            else if (kind == 5) {
                seed_near_cyclic_prolong(&cur, n, &rng, 0);
                int k = 1 + rng_int(&rng, 4);
                for (int i = 0; i < k; i++) random_move(&cur, n, &rng);
            } else {
                // ILS kick from global best!
                pthread_mutex_lock(&G_LOCK);
                int has = (G_BEST_VAL < UINT64_MAX);
                if (has) cur = G_BEST_LATIN;
                pthread_mutex_unlock(&G_LOCK);
                if (!has) seed_near_cyclic_prolong(&cur, n, &rng, 0);
                else {
                    int k = 1 + rng_int(&rng, 5);
                    for (int i = 0; i < k; i++) random_move(&cur, n, &rng);
                }
            }
        } else {
            if (kind < 5) {
                seed_group_even(&cur, n, kind % 5);
                if (restart > 1) {
                    int k = 1 + rng_int(&rng, 6);
                    for (int i = 0; i < k; i++) random_move(&cur, n, &rng);
                }
            } else {
                pthread_mutex_lock(&G_LOCK);
                int has = (G_BEST_VAL < UINT64_MAX);
                if (has) cur = G_BEST_LATIN;
                pthread_mutex_unlock(&G_LOCK);
                if (!has) seed_group_even(&cur, n, tid % 5);
                else {
                    int k = 1 + rng_int(&rng, 5);
                    for (int i = 0; i < k; i++) random_move(&cur, n, &rng);
                }
            }
        }

        uint64_t cur_val = eval_L(&ctx, &cur);
        report_if_best(&cur, cur_val, tid, wa->t0);

        // Initial steepest polish on fresh structured seeds!
        if (restart <= 2 && n <= 11) {
            cur_val = steepest_kempe_polish(&ctx, &cur, cur_val, t_end);
            report_if_best(&cur, cur_val, tid, wa->t0);
        }

        Latin loc_best = cur;
        uint64_t loc_best_val = cur_val;

        int sa_steps = (n <= 9) ? 4000 : (n == 10 ? 3500 : (n == 11 ? 3000 : 600));
        double T_hi = (tid % 3 == 0) ? 0.30 : (tid % 3 == 1 ? 0.12 : 0.05);
        double T_lo = 0.001;

        for (int step = 0; step < sa_steps && !atomic_load(&G_STOP); step++) {
            if ((step & 31) == 0 && now_sec() >= t_end) break;
            double frac = (double)step / (double)sa_steps;
            double T = T_hi * pow(T_lo / T_hi, frac);

            Latin cand = cur;
            random_move(&cand, n, &rng);
            uint64_t cval = eval_L(&ctx, &cand);

            double delta = log((double)cval + 1.0) - log((double)cur_val + 1.0);
            if (cval <= cur_val || rng_dbl(&rng) < exp(-delta / T)) {
                cur = cand; cur_val = cval;
                if (cval < loc_best_val) {
                    loc_best = cand; loc_best_val = cval;
                    report_if_best(&cand, cval, tid, wa->t0);
                }
            }
        }

        // Exact Kempe steepest-descent polish from local best!
        if (!atomic_load(&G_STOP) && now_sec() < t_end && n <= 11) {
            loc_best_val = steepest_kempe_polish(&ctx, &loc_best, loc_best_val, t_end);
            report_if_best(&loc_best, loc_best_val, tid, wa->t0);
        }
    }

    eval_ctx_free(&ctx);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        printf("Usage: %s <n> <mode: 0=full, 1=partial> <seconds> [threads]\n", argv[0]);
        return 1;
    }
    G_N = atoi(argv[1]);
    G_MODE = atoi(argv[2]);
    G_SECS = atof(argv[3]);
    if (argc >= 5) G_THREADS = atoi(argv[4]);
    init_comb_tables(G_N);

    // Quick report of deterministic structured seeds BEFORE search!
    EvalCtx chk;
    eval_ctx_init(&chk, G_N);
    printf("=== LATIN V2 SEARCH: n=%d, mode=%s, time=%.1fs, threads=%d ===\n",
           G_N, G_MODE == 0 ? "FULL_TRANSVERSALS" : "(n-1)_PARTIAL_TRANSVERSALS", G_SECS, G_THREADS);
    if (G_MODE == 0 && G_N % 4 == 1) {
        Latin wb; seed_wanless_block_4k1(&wb, G_N);
        uint64_t v = count_full(&chk, &wb);
        printf("  Seed wanless_block_4k1(%d): full=%llu (valid=%d)\n",
               G_N, (unsigned long long)v, verify_latin(&wb, G_N));
    }
    if (G_MODE == 1) {
        int ng = (G_N == 12) ? 5 : 2;
        const char *gnames10[] = {"Z_10", "D_5"};
        const char *gnames12[] = {"Z_12", "Z_2xZ_6", "D_6", "Dic_3", "A_4"};
        for (int g = 0; g < ng; g++) {
            Latin grp; seed_group_even(&grp, G_N, g);
            uint64_t f = count_full(&chk, &grp), p = count_partial(&chk, &grp);
            printf("  Group %-8s: full=%8llu, (n-1)-part=%10llu (valid=%d)\n",
                   G_N == 12 ? gnames12[g] : gnames10[g],
                   (unsigned long long)f, (unsigned long long)p, verify_latin(&grp, G_N));
        }
    }
    fflush(stdout);

    double t0 = now_sec();
    pthread_t th[32];
    WArg args[32];
    for (int i = 0; i < G_THREADS; i++) {
        args[i].tid = i; args[i].t0 = t0;
        pthread_create(&th[i], NULL, worker_v2, &args[i]);
    }
    for (int i = 0; i < G_THREADS; i++) pthread_join(th[i], NULL);

    double dt = now_sec() - t0;
    uint64_t ev = atomic_load(&G_EVALS);
    printf("=== DONE n=%d mode=%d in %.2fs | evals=%llu (%.1f/s) | BEST=%llu (valid=%d) ===\n",
           G_N, G_MODE, dt, (unsigned long long)ev, ev / dt,
           (unsigned long long)G_BEST_VAL, verify_latin(&G_BEST_LATIN, G_N));
    uint64_t f_chk = count_full(&chk, &G_BEST_LATIN);
    uint64_t p_chk = (G_N <= 12) ? count_partial(&chk, &G_BEST_LATIN) : 0;
    printf("RE-VERIFIED: full=%llu, (n-1)-partial=%llu\n",
           (unsigned long long)f_chk, (unsigned long long)p_chk);
    print_latin(&G_BEST_LATIN, G_N);
    eval_ctx_free(&chk);
    return 0;
}
