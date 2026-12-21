#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXN 13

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

static int comb_idx[1 << MAXN];
static int masks_by_pop[MAXN + 1][1800];
static int num_masks_by_pop[MAXN + 1];

static void init_comb_tables(int n) {
    memset(num_masks_by_pop, 0, sizeof(num_masks_by_pop));
    for (int m = 0; m < (1 << n); m++) {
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
        for (int c = 0; c < n; c++) { if (L->a[r][c] >= n) return 0; m |= (1 << L->a[r][c]); }
        if (m != full) return 0;
    }
    for (int c = 0; c < n; c++) {
        int m = 0;
        for (int r = 0; r < n; r++) m |= (1 << L->a[r][c]);
        if (m != full) return 0;
    }
    return 1;
}

typedef struct {
    int n, k1, full_mask, stride;
    uint16_t *table;
    int *touched, num_touched;
    int k_top, k_bot;
    uint32_t *pt_a, *pt_b, *pt_c;
} EvalCtx;

static void eval_ctx_init(EvalCtx *ctx, int n) {
    ctx->n = n; ctx->k1 = n / 2; ctx->full_mask = (1 << n) - 1;
    ctx->stride = num_masks_by_pop[ctx->k1];
    size_t sz = (size_t)ctx->stride * (size_t)ctx->stride;
    ctx->table = (uint16_t *)calloc(sz, sizeof(uint16_t));
    ctx->touched = (int *)malloc(sz * sizeof(int));
    ctx->num_touched = 0;

    ctx->k_top = n / 2; ctx->k_bot = n - ctx->k_top;
    int md = 0;
    for (int p = 0; p <= n; p++) if (num_masks_by_pop[p] > md) md = num_masks_by_pop[p];
    size_t psz = (size_t)md * (size_t)md;
    ctx->pt_a = (uint32_t *)calloc(psz, sizeof(uint32_t));
    ctx->pt_b = (uint32_t *)calloc(psz, sizeof(uint32_t));
    ctx->pt_c = (uint32_t *)calloc(psz, sizeof(uint32_t));
}
static void eval_ctx_free(EvalCtx *ctx) {
    free(ctx->table); free(ctx->touched); free(ctx->pt_a); free(ctx->pt_b); free(ctx->pt_c);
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
        int c = __builtin_ctz(avail); avail &= avail - 1;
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
        int rem_c = ctx->full_mask ^ cm, rem_s = ctx->full_mask ^ sm, avail = rem_c;
        while (avail) {
            int c = __builtin_ctz(avail); avail &= avail - 1;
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
        int c = __builtin_ctz(avail); avail &= avail - 1;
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

static void pt_enum_full(const Latin *L, int n, int r, int r_end, int cm, int sm, int stride, uint32_t *arr) {
    if (r == r_end) { arr[comb_idx[cm] * stride + comb_idx[sm]]++; return; }
    const uint8_t *row = L->a[r];
    int avail = ((1 << n) - 1) ^ cm;
    while (avail) {
        int c = __builtin_ctz(avail); avail &= avail - 1;
        int s = row[c];
        if (sm & (1 << s)) continue;
        pt_enum_full(L, n, r + 1, r_end, cm | (1 << c), sm | (1 << s), stride, arr);
    }
}
static uint64_t pt_query_skip1(const Latin *L, int n, int r, int r_end, int skipped, int cm, int sm, int stride_p1, const uint32_t *sum_cs) {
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
        int c = __builtin_ctz(avail); avail &= avail - 1;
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
        int any = 0; for (int j = 0; j < np; j++) if (srow[j]) { any = 1; break; }
        if (!any) continue;
        int cm = masks_by_pop[p][i], addable = full ^ cm;
        while (addable) {
            int bit = addable & -addable; addable ^= bit;
            uint32_t *trow = tmp + (size_t)comb_idx[cm | bit] * np;
            for (int j = 0; j < np; j++) trow[j] += srow[j];
        }
    }
    memset(dst, 0, (size_t)np1 * (size_t)np1 * sizeof(uint32_t));
    for (int j = 0; j < np; j++) {
        int sm = masks_by_pop[p][j], addable = full ^ sm, targets[MAXN], nt = 0;
        while (addable) { int bit = addable & -addable; addable ^= bit; targets[nt++] = comb_idx[sm | bit]; }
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

// ---------- MOVES ----------
static void move_jm(Latin *L, int n, Rng *rng) {
    int8_t M[MAXN][MAXN][MAXN];
    memset(M, 0, sizeof(M));
    for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) M[r][c][L->a[r][c]] = 1;
    int imp = 0, ir = 0, ic = 0, is = 0, st = 0;
    do {
        int r0, c0, s0;
        if (!imp) {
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
        if (M[r1][c1][s1] == -1) { imp = 1; ir = r1; ic = c1; is = s1; } else imp = 0;
        st++;
    } while (imp && st < 4000);
    if (!imp) {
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
    if (type == 0) {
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
    } else if (type == 1) {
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
    } else {
        uint8_t c1[MAXN], c2[MAXN], r2c[MAXN];
        for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) {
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
            L->a[r][c1[r]] = (uint8_t)b; L->a[r][c2[r]] = (uint8_t)a;
        }
    }
    return 1;
}

static void random_move(Latin *L, int n, Rng *rng) {
    if (rng_int(rng, 100) < 65) { if (!random_cycle_move(L, n, rng)) move_jm(L, n, rng); }
    else move_jm(L, n, rng);
}

// ---------- GLOBAL ARCHIVE FOR PARALLEL ILS ----------
#define ELITE_CAP 16
static int G_N = 11;
static double G_SECS = 60.0;
static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static uint64_t G_ELITE_VAL[ELITE_CAP];
static Latin G_ELITE_L[ELITE_CAP];
static int G_ELITE_N = 0;
static uint64_t G_BEST = UINT64_MAX;
static Latin G_BEST_L;
static atomic_uint_fast64_t G_EVALS = 0;
static atomic_int G_STOP = 0;

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void archive_insert(const Latin *L, uint64_t v, int tid, double t0, const char *tag) {
    pthread_mutex_lock(&G_LOCK);
    if (v < G_BEST) {
        G_BEST = v; G_BEST_L = *L;
        printf("[t=%.1fs T%d %s] NEW GLOBAL BEST: %llu (valid=%d)\n",
               now_sec() - t0, tid, tag, (unsigned long long)v, verify_latin(L, G_N));
        fflush(stdout);
        if (v == 0) atomic_store(&G_STOP, 1);
    }
    // Check if exact duplicate already in elite
    int dup = 0;
    for (int i = 0; i < G_ELITE_N; i++) {
        if (G_ELITE_VAL[i] == v && memcmp(G_ELITE_L[i].a, L->a, sizeof(L->a)) == 0) { dup = 1; break; }
    }
    if (!dup) {
        if (G_ELITE_N < ELITE_CAP) {
            G_ELITE_VAL[G_ELITE_N] = v;
            G_ELITE_L[G_ELITE_N] = *L;
            G_ELITE_N++;
        } else {
            int worst = 0;
            for (int i = 1; i < ELITE_CAP; i++) if (G_ELITE_VAL[i] > G_ELITE_VAL[worst]) worst = i;
            if (v < G_ELITE_VAL[worst]) {
                G_ELITE_VAL[worst] = v;
                G_ELITE_L[worst] = *L;
            }
        }
    }
    pthread_mutex_unlock(&G_LOCK);
}

// Steepest Kempe polish + optional JM sampling when Kempe-stuck!
static uint64_t full_local_polish(EvalCtx *ctx, Latin *L, uint64_t cur_val, double t_end, Rng *rng, int jm_samples) {
    int n = ctx->n;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        uint64_t best_val = cur_val;
        Latin best_L = *L;
        int improved = 0;

        // Exhaust all single row, col, symbol Kempe cycle swaps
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
                int lim = (ncyc == 2) ? 1 : ncyc;
                for (int k = 0; k < lim; k++) {
                    Latin cand = *L;
                    for (int i = 0; i < clen[k]; i++) {
                        int c = cyc[k][i];
                        uint8_t t = cand.a[r1][c]; cand.a[r1][c] = cand.a[r2][c]; cand.a[r2][c] = t;
                    }
                    uint64_t v = count_full(ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done; }
                }
            }
        }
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
                    uint64_t v = count_full(ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done; }
                }
            }
        }
        for (int s1 = 0; s1 < n; s1++) {
            for (int s2 = s1 + 1; s2 < n; s2++) {
                uint8_t c1[MAXN], c2[MAXN], r2c[MAXN];
                for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) {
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
                        cand.a[r][c1[r]] = (uint8_t)s2; cand.a[r][c2[r]] = (uint8_t)s1;
                    }
                    uint64_t v = count_full(ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done; }
                }
            }
        }

        // If Kempe-local-minimum, try jm_samples single JM moves to escape!
        if (!improved && jm_samples > 0) {
            for (int j = 0; j < jm_samples && now_sec() < t_end; j++) {
                Latin cand = *L;
                move_jm(&cand, n, rng);
                uint64_t v = count_full(ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                if (v < best_val) { best_val = v; best_L = cand; improved = 1; break; }
            }
        }
    done:
        if (!improved) break;
        *L = best_L; cur_val = best_val;
        if (cur_val == 0) break;
    }
    return cur_val;
}

// Target-table guided seed: minimizes mismatches against a target (n+1)x(n+1) zero-transversal group table
// OR 2 disjoint Z_4 subsquares OR (5,6) Z_2+Z_6+N_5 hybrid!
static const uint8_t N5_SQUARE[5][5] = {
    {0,1,2,3,4},
    {1,0,3,4,2},
    {2,4,0,1,3},
    {3,2,4,0,1},
    {4,3,1,2,0}
};

static void seed_structured(Latin *L, int n, Rng *rng, int kind) {
    for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) L->a[r][c] = (uint8_t)((r + c) % n);
    for (int i = 0; i < 30; i++) move_jm(L, n, rng);

    // Build target matrix T[r][c] (value >= n means "no target") and mod-2 weights
    uint8_t T[MAXN][MAXN];
    memset(T, 255, sizeof(T));
    int use_z2 = 0, z2_cut = (n / 2) | 1;

    if (kind == 0) {
        // Contract Z_{n+1} (r + c) mod (n+1)
        int M = n + 1;
        for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) {
            int s = (r + c) % M;
            if (s < n) T[r][c] = (uint8_t)s;
        }
        use_z2 = 1; // also penalize mod-2!
    } else if (kind == 1 && n == 11) {
        // Contract Dic_3 (order 12, 0 transversals!)
        for (int r = 0; r < 11; r++) for (int c = 0; c < 11; c++) {
            int rb = r >= 6, cb = c >= 6, ri = r % 6, ci = c % 6;
            int s = (!rb && !cb) ? (ri + ci) % 6 :
                    (!rb && cb) ? 6 + ((ri + ci) % 6) :
                    (rb && !cb) ? 6 + ((ri - ci + 6) % 6) : (ri - ci + 9) % 6;
            if (s < 11) T[r][c] = (uint8_t)s;
        }
    } else if (kind == 2 && n == 11) {
        // (5, 6) Z_2-parity + Z_6 on 6x6 & 5x5 + N_5 (3-transversal!) on off-diagonal 5x5s!
        use_z2 = 2; // cut = 5
        for (int r = 5; r < 11; r++) for (int c = 5; c < 11; c++) T[r][c] = (uint8_t)(5 + ((r - 5 + c - 5) % 6));
        for (int r = 0; r < 5; r++) for (int c = 0; c < 5; c++) T[r][c] = (uint8_t)(5 + ((r + c) % 6));
        for (int r = 0; r < 5; r++) for (int c = 5; c < 10; c++) T[r][c] = N5_SQUARE[r][c - 5];
        for (int r = 5; r < 10; r++) for (int c = 0; c < 5; c++) T[r][c] = N5_SQUARE[r - 5][c];
    } else if (kind == 3 && n == 11) {
        // Two disjoint Z_4 subsquares on [0..3]x[0..3] and [4..7]x[4..7]!
        for (int r = 0; r < 4; r++) for (int c = 0; c < 4; c++) T[r][c] = (uint8_t)((r + c) % 4);
        for (int r = 4; r < 8; r++) for (int c = 4; c < 8; c++) T[r][c] = (uint8_t)(4 + ((r - 4 + c - 4) % 4));
    } else if (kind == 4) {
        // Contract Z_{n-1} on top-left (n-1)x(n-1)
        int M = n - 1;
        for (int r = 0; r < M; r++) for (int c = 0; c < M; c++) T[r][c] = (uint8_t)((r + c) % M);
    } else {
        // Pure Z_2 parity (n=9: 5 bad cells + Z_4 subsquare; n=11: 15 bad cells + Z_6 on 6x6)
        use_z2 = 2;
        int b = (n == 9) ? 5 : 5;
        int m = n - b;
        for (int r = b; r < n; r++) for (int c = b; c < n; c++) T[r][c] = (uint8_t)(b + ((r - b + c - b) % m));
    }

    int cur = 0;
    #define SCORE_SEED(sq, out) do { \
        int _sc = 0; \
        for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) { \
            uint8_t v = (sq).a[r][c]; \
            if (T[r][c] < n && v != T[r][c]) _sc += 2; \
            if (use_z2 == 1 && (((r + c + v) & 1) != 0)) _sc += 3; \
            else if (use_z2 == 2 && (((r < z2_cut) ^ (c < z2_cut) ^ (v < z2_cut)) == 1)) _sc += 5; \
        } \
        (out) = _sc; \
    } while (0)

    SCORE_SEED(*L, cur);
    int iters = 40000;
    for (int it = 0; it < iters; it++) {
        Latin cand = *L;
        random_move(&cand, n, rng);
        int sc; SCORE_SEED(cand, sc);
        double T_sa = 3.0 * pow(0.005, (double)it / iters);
        if (sc <= cur || rng_dbl(rng) < exp((cur - sc) / T_sa)) { *L = cand; cur = sc; }
    }
    #undef SCORE_SEED
}

typedef struct { int tid; double t0; } WArg;

static void *worker_v4(void *argp) {
    WArg *wa = (WArg *)argp;
    int tid = wa->tid, n = G_N;
    double t_end = wa->t0 + G_SECS;
    Rng rng; rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(tid + 777) * 0x517cc1b727220a95ULL));
    EvalCtx ctx; eval_ctx_init(&ctx, n);

    // Phase 1: Diverse structured seeds + immediate deep polish!
    int iter = 0;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        Latin cur;
        int do_fresh = (iter == 0) || (tid < 3 && (iter % 3 == 0)) || (G_ELITE_N == 0);
        iter++;

        if (do_fresh) {
            seed_structured(&cur, n, &rng, (tid + iter) % 6);
            uint64_t v = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
            v = full_local_polish(&ctx, &cur, v, t_end, &rng, 40);
            archive_insert(&cur, v, tid, wa->t0, "seed+pol");
        } else {
            // Pick an elite square, apply a GENTLE perturbation (1 JM move or 1-2 cycle moves), and polish!
            pthread_mutex_lock(&G_LOCK);
            int idx = rng_int(&rng, G_ELITE_N);
            // Bias toward the best!
            if (rng_int(&rng, 2) == 0) {
                cur = G_BEST_L;
            } else {
                cur = G_ELITE_L[idx];
            }
            pthread_mutex_unlock(&G_LOCK);

            int kick_kind = rng_int(&rng, 5);
            if (kick_kind == 0) {
                move_jm(&cur, n, &rng);
            } else if (kick_kind == 1) {
                move_jm(&cur, n, &rng);
                move_jm(&cur, n, &rng);
            } else if (kick_kind == 2) {
                random_cycle_move(&cur, n, &rng);
                move_jm(&cur, n, &rng);
            } else if (kick_kind == 3) {
                random_cycle_move(&cur, n, &rng);
                random_cycle_move(&cur, n, &rng);
            } else {
                // Cold-temperature short SA tunnel around elite (T_hi = 0.04, T_lo = 0.002!)
                uint64_t cv = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
                Latin best_l = cur; uint64_t best_v = cv;
                for (int s = 0; s < 400 && now_sec() < t_end; s++) {
                    Latin cand = cur;
                    random_move(&cand, n, &rng);
                    uint64_t v = count_full(&ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                    double T = 0.04 * pow(0.05, (double)s / 400.0);
                    double d = log((double)v + 1.0) - log((double)cv + 1.0);
                    if (v <= cv || rng_dbl(&rng) < exp(-d / T)) {
                        cur = cand; cv = v;
                        if (v < best_v) { best_v = v; best_l = cand; }
                    }
                }
                cur = best_l;
            }
            uint64_t v = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
            v = full_local_polish(&ctx, &cur, v, t_end, &rng, 60);
            archive_insert(&cur, v, tid, wa->t0, "ILS");
        }
    }
    eval_ctx_free(&ctx);
    return NULL;
}

int main(int argc, char **argv) {
    // Quick extra #485 test at n=10: Z_2 x N_5 (direct product of Z_2 and 3-transversal 5x5 square!)
    {
        init_comb_tables(10);
        EvalCtx c10; eval_ctx_init(&c10, 10);
        Latin Z2N5;
        for (int r = 0; r < 10; r++)
            for (int c = 0; c < 10; c++)
                Z2N5.a[r][c] = (uint8_t)((((r / 5) ^ (c / 5)) * 5) + N5_SQUARE[r % 5][c % 5]);
        printf("=== BONUS #485 TEST: Z_2 x N_5 (n=10): valid=%d, full=%llu, 9-partial=%llu ===\n",
               verify_latin(&Z2N5, 10), (unsigned long long)count_full(&c10, &Z2N5),
               (unsigned long long)count_partial(&c10, &Z2N5));
        eval_ctx_free(&c10);
    }

    if (argc < 3) return 0;
    G_N = atoi(argv[1]);
    G_SECS = atof(argv[2]);
    init_comb_tables(G_N);

    printf("\n=== LATIN V4 PARALLEL ILS + KEMPE/JM POLISH: n=%d, time=%.1fs ===\n", G_N, G_SECS);
    fflush(stdout);
    double t0 = now_sec();
    pthread_t th[10]; WArg args[10];
    for (int i = 0; i < 10; i++) { args[i].tid = i; args[i].t0 = t0; pthread_create(&th[i], NULL, worker_v4, &args[i]); }
    for (int i = 0; i < 10; i++) pthread_join(th[i], NULL);

    double dt = now_sec() - t0;
    printf("=== DONE n=%d in %.2fs | evals=%llu (%.1f/s) | BEST=%llu (valid=%d) ===\n",
           G_N, dt, (unsigned long long)atomic_load(&G_EVALS),
           atomic_load(&G_EVALS) / dt, (unsigned long long)G_BEST, verify_latin(&G_BEST_L, G_N));
    for (int r = 0; r < G_N; r++) {
        for (int c = 0; c < G_N; c++) printf("%2d ", G_BEST_L.a[r][c]);
        printf("\n");
    }
    return 0;
}
