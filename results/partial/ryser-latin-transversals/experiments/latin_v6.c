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
static int num_masks_by_pop[MAXN + 1];
static void init_comb_tables(int n) {
    memset(num_masks_by_pop, 0, sizeof(num_masks_by_pop));
    for (int m = 0; m < (1 << n); m++) comb_idx[m] = num_masks_by_pop[__builtin_popcount(m)]++;
}

typedef struct { uint8_t a[MAXN][MAXN]; } Latin;

static int verify_latin(const Latin *L, int n) {
    int full = (1 << n) - 1;
    for (int r = 0; r < n; r++) {
        int m = 0; for (int c = 0; c < n; c++) { if (L->a[r][c] >= n) return 0; m |= (1 << L->a[r][c]); }
        if (m != full) return 0;
    }
    for (int c = 0; c < n; c++) {
        int m = 0; for (int r = 0; r < n; r++) m |= (1 << L->a[r][c]);
        if (m != full) return 0;
    }
    return 1;
}

typedef struct {
    int n, k1, full_mask, stride;
    uint16_t *table;
    int *touched, num_touched;
} EvalCtx;

static void eval_ctx_init(EvalCtx *ctx, int n) {
    ctx->n = n; ctx->k1 = n / 2; ctx->full_mask = (1 << n) - 1;
    ctx->stride = num_masks_by_pop[ctx->k1];
    size_t sz = (size_t)ctx->stride * (size_t)ctx->stride;
    ctx->table = (uint16_t *)calloc(sz, sizeof(uint16_t));
    ctx->touched = (int *)malloc(sz * sizeof(int));
    ctx->num_touched = 0;
}
static void eval_ctx_free(EvalCtx *ctx) { free(ctx->table); free(ctx->touched); }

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

static int count_intercalates(const Latin *L, int n) {
    int cnt = 0;
    for (int r1 = 0; r1 < n; r1++)
        for (int r2 = r1 + 1; r2 < n; r2++)
            for (int c1 = 0; c1 < n; c1++) {
                uint8_t a = L->a[r1][c1], b = L->a[r2][c1];
                for (int c2 = c1 + 1; c2 < n; c2++)
                    if (L->a[r1][c2] == b && L->a[r2][c2] == a) cnt++;
            }
    return cnt;
}

static int move_jm_capped(Latin *L, int n, Rng *rng, int max_steps) {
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
    } while (imp && st < max_steps);
    if (!imp) {
        for (int r = 0; r < n; r++)
            for (int c = 0; c < n; c++)
                for (int s = 0; s < n; s++)
                    if (M[r][c][s] == 1) { L->a[r][c] = (uint8_t)s; break; }
        return st;
    }
    return 0;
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
    int r = rng_int(rng, 100);
    if (r < 60) { if (!random_cycle_move(L, n, rng)) move_jm_capped(L, n, rng, 2000); }
    else if (r < 85) { if (!move_jm_capped(L, n, rng, 15)) move_jm_capped(L, n, rng, 2000); } // SHORT JM (small trade!)
    else move_jm_capped(L, n, rng, 2000);
}

// Seed from 1737 (n=11) or 83 (n=9)
static const uint8_t SEED_1737[11][11] = {
 {7,1,2,3,4,5,0,8,6,9,10},
 {1,7,8,5,10,6,9,2,0,3,4},
 {6,0,3,4,5,1,8,9,7,10,2},
 {3,9,5,6,0,8,10,4,2,7,1},
 {0,8,9,10,6,7,2,3,1,4,5},
 {5,6,1,8,9,4,7,0,10,2,3},
 {2,5,0,7,3,10,1,6,4,8,9},
 {4,10,6,2,8,9,5,7,3,1,0},
 {8,2,4,1,7,0,3,10,9,5,6},
 {9,3,10,0,1,2,4,5,8,6,7},
 {10,4,7,9,2,3,6,1,5,0,8}
};
static const uint8_t SEED_1964[11][11] = {
 {0,1,8,6,9,2,5,7,3,4,10},
 {1,2,3,4,10,6,7,8,0,5,9},
 {2,3,7,10,6,4,8,9,5,1,0},
 {3,4,2,8,0,5,9,10,6,7,1},
 {4,5,1,0,8,9,10,6,7,3,2},
 {5,10,4,1,2,7,6,0,8,9,3},
 {6,7,5,2,3,8,0,1,9,10,4},
 {7,8,9,3,4,0,1,2,10,6,5},
 {8,9,10,7,5,1,2,3,4,0,6},
 {9,0,6,5,1,10,3,4,2,8,7},
 {10,6,0,9,7,3,4,5,1,2,8}
};
static const uint8_t SEED_83[9][9] = {
 {4,5,8,7,6,0,1,2,3},
 {6,0,5,8,7,1,2,3,4},
 {7,6,1,5,8,2,3,4,0},
 {8,7,6,2,5,3,4,0,1},
 {5,8,7,6,3,4,0,1,2},
 {1,2,0,3,4,7,6,5,8},
 {2,4,3,1,0,5,7,8,6},
 {0,3,2,4,1,8,5,6,7},
 {3,1,4,0,2,6,8,7,5}
};

// Maximize intercalates seed!
static void seed_max_intercalates(Latin *L, int n, Rng *rng) {
    for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) L->a[r][c] = (uint8_t)((r + c) % n);
    for (int i = 0; i < 60; i++) move_jm_capped(L, n, rng, 2000);
    int cur = count_intercalates(L, n);
    for (int it = 0; it < 2000; it++) {
        Latin cand = *L;
        random_move(&cand, n, rng);
        int sc = count_intercalates(&cand, n);
        if (sc >= cur || rng_dbl(rng) < exp((sc - cur) / 1.5)) { *L = cand; cur = sc; }
    }
}

#define ELITE_CAP 24
static int G_N = 11;
static double G_SECS = 60.0;
static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static uint64_t G_ELITE_V[ELITE_CAP];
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
        printf("[t=%.1fs T%d %s] NEW BEST: %llu (inter=%d, valid=%d)\n",
               now_sec() - t0, tid, tag, (unsigned long long)v, count_intercalates(L, G_N), verify_latin(L, G_N));
        fflush(stdout);
        if (v == 0) atomic_store(&G_STOP, 1);
    }
    int dup = 0;
    for (int i = 0; i < G_ELITE_N; i++)
        if (G_ELITE_V[i] == v && memcmp(G_ELITE_L[i].a, L->a, sizeof(L->a)) == 0) { dup = 1; break; }
    if (!dup) {
        if (G_ELITE_N < ELITE_CAP) { G_ELITE_V[G_ELITE_N] = v; G_ELITE_L[G_ELITE_N] = *L; G_ELITE_N++; }
        else {
            int w = 0; for (int i = 1; i < ELITE_CAP; i++) if (G_ELITE_V[i] > G_ELITE_V[w]) w = i;
            if (v < G_ELITE_V[w]) { G_ELITE_V[w] = v; G_ELITE_L[w] = *L; }
        }
    }
    pthread_mutex_unlock(&G_LOCK);
}

// Fast FIRST-IMPROVEMENT Kempe + short-JM descent!
static uint64_t fast_polish(EvalCtx *ctx, Latin *L, uint64_t cur_v, double t_end, Rng *rng) {
    int n = ctx->n;
    typedef struct { int type, a, b; } Pair;
    Pair pairs[3 * 78];
    int np = 0;
    for (int t = 0; t < 3; t++)
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) pairs[np++] = (Pair){t, a, b};

    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        // Shuffle pairs for fast first-improvement!
        for (int i = np - 1; i > 0; i--) {
            int j = rng_int(rng, i + 1);
            Pair tmp = pairs[i]; pairs[i] = pairs[j]; pairs[j] = tmp;
        }
        int improved = 0;
        for (int pi = 0; pi < np && !improved && now_sec() < t_end; pi++) {
            int type = pairs[pi].type, a = pairs[pi].a, b = pairs[pi].b;
            int vis[MAXN] = {0}, cyc[MAXN][MAXN], clen[MAXN], ncyc = 0;
            uint8_t c1[MAXN], c2[MAXN], r2c[MAXN];
            if (type == 0) {
                uint8_t pos2[MAXN]; for (int c = 0; c < n; c++) pos2[L->a[b][c]] = (uint8_t)c;
                for (int c = 0; c < n; c++) if (!vis[c]) {
                    int cur = c, len = 0;
                    while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = pos2[L->a[a][cur]]; }
                    clen[ncyc++] = len;
                }
            } else if (type == 1) {
                uint8_t pos2[MAXN]; for (int r = 0; r < n; r++) pos2[L->a[r][b]] = (uint8_t)r;
                for (int r = 0; r < n; r++) if (!vis[r]) {
                    int cur = r, len = 0;
                    while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = pos2[L->a[cur][a]]; }
                    clen[ncyc++] = len;
                }
            } else {
                for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) {
                    if (L->a[r][c] == a) c1[r] = (uint8_t)c;
                    else if (L->a[r][c] == b) { c2[r] = (uint8_t)c; r2c[c] = (uint8_t)r; }
                }
                for (int r = 0; r < n; r++) if (!vis[r]) {
                    int cur = r, len = 0;
                    while (!vis[cur]) { vis[cur] = 1; cyc[ncyc][len++] = cur; cur = r2c[c1[cur]]; }
                    clen[ncyc++] = len;
                }
            }
            if (ncyc <= 1) continue;
            int lim = (ncyc == 2) ? 1 : ncyc;
            for (int k = 0; k < lim; k++) {
                Latin cand = *L;
                if (type == 0) {
                    for (int i = 0; i < clen[k]; i++) { int c = cyc[k][i]; uint8_t t = cand.a[a][c]; cand.a[a][c] = cand.a[b][c]; cand.a[b][c] = t; }
                } else if (type == 1) {
                    for (int i = 0; i < clen[k]; i++) { int r = cyc[k][i]; uint8_t t = cand.a[r][a]; cand.a[r][a] = cand.a[r][b]; cand.a[r][b] = t; }
                } else {
                    for (int i = 0; i < clen[k]; i++) { int r = cyc[k][i]; cand.a[r][c1[r]] = (uint8_t)b; cand.a[r][c2[r]] = (uint8_t)a; }
                }
                uint64_t v = count_full(ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                if (v < cur_v) { *L = cand; cur_v = v; improved = 1; if (v == 0) return 0; break; }
            }
        }
        // Try 80 short JM moves (small 3-row/3-col trades!) when Kempe-local-optimal
        if (!improved) {
            for (int j = 0; j < 80 && now_sec() < t_end; j++) {
                Latin cand = *L;
                if (!move_jm_capped(&cand, n, rng, 12)) move_jm_capped(&cand, n, rng, 2000);
                uint64_t v = count_full(ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                if (v < cur_v) { *L = cand; cur_v = v; improved = 1; if (v == 0) return 0; break; }
            }
        }
        if (!improved) break;
    }
    return cur_v;
}

typedef struct { int tid; double t0; } WArg;

static void *worker_v6(void *argp) {
    WArg *wa = (WArg *)argp;
    int tid = wa->tid, n = G_N;
    double t_end = wa->t0 + G_SECS;
    Rng rng; rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(tid + 2026) * 0x9e3779b97f4a7c15ULL));
    EvalCtx ctx; eval_ctx_init(&ctx, n);

    int iter = 0;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        Latin cur;
        if (iter == 0 && tid < 4) {
            // Start from known best seed!
            if (n == 11) {
                if (tid < 3) for (int r=0;r<11;r++) for (int c=0;c<11;c++) cur.a[r][c] = SEED_1737[r][c];
                else for (int r=0;r<11;r++) for (int c=0;c<11;c++) cur.a[r][c] = SEED_1964[r][c];
            } else {
                for (int r=0;r<9;r++) for (int c=0;c<9;c++) cur.a[r][c] = SEED_83[r][c];
            }
            if (tid > 0) random_move(&cur, n, &rng);
        } else if (tid >= 7 || (iter % 5 == 0 && tid >= 4)) {
            // UNBIASED random Latin square OR intercalate-maximized Latin square!
            if (rng_int(&rng, 2) == 0) {
                seed_max_intercalates(&cur, n, &rng);
            } else {
                for (int r=0;r<n;r++) for (int c=0;c<n;c++) cur.a[r][c] = (uint8_t)((r+c)%n);
                for (int i=0;i<80;i++) move_jm_capped(&cur, n, &rng, 2000);
            }
            // Fast cooling SA to find a fresh basin!
            uint64_t cv = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
            Latin lb = cur; uint64_t lv = cv;
            int steps = (n == 9) ? 2000 : 1200;
            for (int s = 0; s < steps && now_sec() < t_end; s++) {
                Latin cand = cur; random_move(&cand, n, &rng);
                uint64_t v = count_full(&ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                double T = 0.25 * pow(0.004, (double)s / steps);
                if (v <= cv || rng_dbl(&rng) < exp(-(log((double)v+1) - log((double)cv+1)) / T)) {
                    cur = cand; cv = v;
                    if (v < lv) { lb = cand; lv = v; }
                }
            }
            cur = lb;
        } else {
            // Elite ILS: pick from elite (biased to best!), do gentle 1-3 move kick or cold SA tunnel!
            pthread_mutex_lock(&G_LOCK);
            int has = (G_ELITE_N > 0);
            if (has) cur = (rng_int(&rng, 2) == 0) ? G_BEST_L : G_ELITE_L[rng_int(&rng, G_ELITE_N)];
            pthread_mutex_unlock(&G_LOCK);
            if (!has) { seed_max_intercalates(&cur, n, &rng); }
            else {
                int mode = rng_int(&rng, 4);
                if (mode == 0) {
                    if (!move_jm_capped(&cur, n, &rng, 10)) move_jm_capped(&cur, n, &rng, 2000);
                } else if (mode == 1) {
                    random_move(&cur, n, &rng);
                    random_move(&cur, n, &rng);
                } else if (mode == 2) {
                    random_move(&cur, n, &rng);
                    random_move(&cur, n, &rng);
                    random_move(&cur, n, &rng);
                } else {
                    // Cold SA tunnel (T: 0.06 -> 0.002)
                    uint64_t cv = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
                    Latin lb = cur; uint64_t lv = cv;
                    for (int s = 0; s < 500 && now_sec() < t_end; s++) {
                        Latin cand = cur; random_move(&cand, n, &rng);
                        uint64_t v = count_full(&ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
                        double T = 0.06 * pow(0.03, (double)s / 500.0);
                        if (v <= cv || rng_dbl(&rng) < exp(-(log((double)v+1) - log((double)cv+1)) / T)) {
                            cur = cand; cv = v;
                            if (v < lv) { lb = cand; lv = v; }
                        }
                    }
                    cur = lb;
                }
            }
        }
        iter++;
        uint64_t v = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
        v = fast_polish(&ctx, &cur, v, t_end, &rng);
        archive_insert(&cur, v, tid, wa->t0, (tid >= 7) ? "fresh" : "ILS");
    }
    eval_ctx_free(&ctx);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { printf("Usage: %s <n> <seconds>\n", argv[0]); return 1; }
    G_N = atoi(argv[1]); G_SECS = atof(argv[2]);
    init_comb_tables(G_N);
    printf("=== LATIN V6 FAST-POLISH + INTERCALATE + UNBIASED ILS: n=%d, time=%.1fs ===\n", G_N, G_SECS);
    fflush(stdout);
    double t0 = now_sec();
    pthread_t th[10]; WArg args[10];
    for (int i = 0; i < 10; i++) { args[i].tid = i; args[i].t0 = t0; pthread_create(&th[i], NULL, worker_v6, &args[i]); }
    for (int i = 0; i < 10; i++) pthread_join(th[i], NULL);
    double dt = now_sec() - t0;
    printf("=== DONE n=%d in %.2fs | evals=%llu (%.1f/s) | BEST=%llu (inter=%d, valid=%d) ===\n",
           G_N, dt, (unsigned long long)atomic_load(&G_EVALS), atomic_load(&G_EVALS)/dt,
           (unsigned long long)G_BEST, count_intercalates(&G_BEST_L, G_N), verify_latin(&G_BEST_L, G_N));
    for (int r = 0; r < G_N; r++) {
        for (int c = 0; c < G_N; c++) printf("%2d ", G_BEST_L.a[r][c]);
        printf("\n");
    }
    return 0;
}
