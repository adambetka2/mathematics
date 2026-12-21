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

// Semisymmetric closed-form block construction for n = 2m+1 (m even: n = 5, 9, 13)!
// A = {0..m} (size m+1 odd), B = {m+1..2m} (size m even)
static void make_semisym_4k1(Latin *L, int n) {
    int m = (n - 1) / 2;
    int a = m + 1;
    // B x B: semisymmetric Z_m: s = (-i - j) mod m
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            L->a[a + i][a + j] = (uint8_t)(a + ((m - ((i + j) % m)) % m));
    // A x A: diagonal r==c -> r; off-diagonal r!=c -> a + ((c - r - 1 + a) % a)
    for (int r = 0; r < a; r++) {
        for (int c = 0; c < a; c++) {
            if (r == c) L->a[r][c] = (uint8_t)r;
            else L->a[r][c] = (uint8_t)(a + ((c - r - 1 + a) % a));
        }
    }
    // Semisymmetry completion: (r, c, b) -> (c, b, r) and (b, r, c)
    for (int r = 0; r < a; r++) {
        for (int j = 0; j < m; j++) {
            // (r, c, a+j) has c = (r + j + 1) % a
            int c = (r + j + 1) % a;
            L->a[c][a + j] = (uint8_t)r;
            L->a[a + j][r] = (uint8_t)c;
        }
    }
}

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
    if (rng_int(rng, 100) < 75) { if (!random_cycle_move(L, n, rng)) move_jm(L, n, rng); }
    else move_jm(L, n, rng);
}

// Build a near-Z_{n+1} contracted square of order n (maximizing agreement with (r+c) mod (n+1)!)
// AND/OR near-Z_{n+1} mod-2 + mod-(n+1) hybrid!
// For n=11: target T[r][c] = (r + c) % 12 (when < 11), weighted by:
//   - strong penalty for mod-2 mismatch (r + c + s) % 2 != 0 (target = 15 bad cells!)
//   - medium penalty for mod-12 mismatch (r + c) % 12 != s!
static void seed_near_Z_plus1(Latin *L, int n, Rng *rng, int mode) {
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++) L->a[r][c] = (uint8_t)((r + c) % n);
    for (int i = 0; i < 30; i++) move_jm(L, n, rng);

    int M = n + 1; // even! 10 for n=9, 12 for n=11, 14 for n=13
    // mode 0: minimize mod-M mismatch (r+c)%M != s
    // mode 1: minimize 4*(mod-2 mismatch) + (mod-M mismatch)
    // mode 2: minimize 4*(mod-2 mismatch) + (mod-4 mismatch) (Z_4 obstruction!)
    // mode 3: minimize mod-2 mismatch with (6,5) split + Z_6 structure in 6x6 block!
    // mode 4: minimize mismatch with Z_{n-1} on top-left (n-1)x(n-1) PLUS mod-2!
    int score = 0;
    #define CALC_SCORE(sq, out) do { \
        int _s = 0; \
        for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) { \
            int v = (sq).a[r][c]; \
            if (mode == 0) { if (((r + c) % M) != v) _s++; } \
            else if (mode == 1) { \
                if (((r + c + v) & 1) != 0) _s += 4; \
                if (((r + c) % M) != v) _s += 1; \
            } else if (mode == 2) { \
                if (((r + c + v) & 1) != 0) _s += 5; \
                if (((r + c - v + 40) & 3) != 0) _s += 1; \
            } else if (mode == 3) { \
                int pr = (r < 5), pc = (c < 5), ps = (v < 5); \
                if ((pr ^ pc ^ ps) == 1) _s += 6; \
                if (r >= 5 && c >= 5 && v >= 5 && (((r - 5) + (c - 5)) % 6 != (v - 5))) _s += 1; \
                if (r < 5 && c < 5 && v >= 5 && ((r + c) % 6 != (v - 5))) _s += 1; \
            } else { \
                if (r < n - 1 && c < n - 1) { \
                    if (((r + c + v) & 1) != 0) _s += 4; \
                    if (((r + c) % (n - 1)) != v) _s += 1; \
                } \
            } \
        } \
        (out) = _s; \
    } while (0)

    CALC_SCORE(*L, score);
    int iters = 25000;
    for (int it = 0; it < iters; it++) {
        Latin cand = *L;
        random_move(&cand, n, rng);
        int sc;
        CALC_SCORE(cand, sc);
        double T = 3.0 * pow(0.01, (double)it / (double)iters);
        if (sc <= score || rng_dbl(rng) < exp((score - sc) / T)) {
            *L = cand; score = sc;
        }
    }
    #undef CALC_SCORE
}

static uint64_t steepest_kempe_polish(EvalCtx *ctx, Latin *L, uint64_t cur_val, double t_end, atomic_uint_fast64_t *evals, atomic_int *stop) {
    int n = ctx->n;
    struct timespec ts;
    while (!atomic_load(stop)) {
        clock_gettime(CLOCK_MONOTONIC, &ts);
        if (ts.tv_sec + ts.tv_nsec * 1e-9 >= t_end) break;
        uint64_t best_val = cur_val;
        Latin best_L = *L;
        int improved = 0;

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
                    uint64_t v = count_full(ctx, &cand); atomic_fetch_add(evals, 1);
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
                    uint64_t v = count_full(ctx, &cand); atomic_fetch_add(evals, 1);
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
                    uint64_t v = count_full(ctx, &cand); atomic_fetch_add(evals, 1);
                    if (v < best_val) { best_val = v; best_L = cand; improved = 1; if (v == 0) goto done; }
                }
            }
        }
    done:
        if (!improved) break;
        *L = best_L; cur_val = best_val;
        if (cur_val == 0) break;
    }
    return cur_val;
}

static int G_N = 11;
static double G_SECS = 60.0;
static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static uint64_t G_BEST = UINT64_MAX;
static Latin G_BEST_L;
static atomic_uint_fast64_t G_EVALS = 0;
static atomic_int G_STOP = 0;

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void maybe_update(const Latin *L, uint64_t v, int tid, double t0, const char *tag) {
    if (v < G_BEST) {
        pthread_mutex_lock(&G_LOCK);
        if (v < G_BEST) {
            G_BEST = v; G_BEST_L = *L;
            printf("[t=%.1fs T%d %s] NEW BEST: %llu (valid=%d)\n",
                   now_sec() - t0, tid, tag, (unsigned long long)v, verify_latin(L, G_N));
            fflush(stdout);
            if (v == 0) atomic_store(&G_STOP, 1);
        }
        pthread_mutex_unlock(&G_LOCK);
    }
}

typedef struct { int tid; double t0; } WArg;

static void *worker_v3(void *argp) {
    WArg *wa = (WArg *)argp;
    int tid = wa->tid, n = G_N;
    double t_end = wa->t0 + G_SECS;
    Rng rng; rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(tid + 101) * 0x9e3779b97f4a7c15ULL));
    EvalCtx ctx; eval_ctx_init(&ctx, n);

    int restart = 0;
    while (!atomic_load(&G_STOP) && now_sec() < t_end) {
        Latin cur;
        int kind = (tid + restart) % 7;
        restart++;
        if (kind < 5) {
            seed_near_Z_plus1(&cur, n, &rng, kind);
        } else {
            pthread_mutex_lock(&G_LOCK);
            int has = (G_BEST < UINT64_MAX);
            if (has) cur = G_BEST_L;
            pthread_mutex_unlock(&G_LOCK);
            if (!has) seed_near_Z_plus1(&cur, n, &rng, 1);
            else {
                int kicks = 1 + rng_int(&rng, 4);
                for (int k = 0; k < kicks; k++) random_move(&cur, n, &rng);
            }
        }
        uint64_t cv = count_full(&ctx, &cur); atomic_fetch_add(&G_EVALS, 1);
        maybe_update(&cur, cv, tid, wa->t0, "seed");

        cv = steepest_kempe_polish(&ctx, &cur, cv, t_end, &G_EVALS, &G_STOP);
        maybe_update(&cur, cv, tid, wa->t0, "polish0");

        Latin loc_best = cur; uint64_t loc_v = cv;
        int steps = (n == 9) ? 3000 : 2500;
        double T_hi = (tid % 2 == 0) ? 0.25 : 0.10, T_lo = 0.001;
        for (int s = 0; s < steps && !atomic_load(&G_STOP); s++) {
            if ((s & 31) == 0 && now_sec() >= t_end) break;
            double T = T_hi * pow(T_lo / T_hi, (double)s / steps);
            Latin cand = cur;
            random_move(&cand, n, &rng);
            uint64_t v = count_full(&ctx, &cand); atomic_fetch_add(&G_EVALS, 1);
            double d = log((double)v + 1.0) - log((double)cv + 1.0);
            if (v <= cv || rng_dbl(&rng) < exp(-d / T)) {
                cur = cand; cv = v;
                if (v < loc_v) {
                    loc_best = cand; loc_v = v;
                    maybe_update(&cand, v, tid, wa->t0, "SA");
                }
            }
        }
        if (!atomic_load(&G_STOP) && now_sec() < t_end) {
            loc_v = steepest_kempe_polish(&ctx, &loc_best, loc_v, t_end, &G_EVALS, &G_STOP);
            maybe_update(&loc_best, loc_v, tid, wa->t0, "polish1");
        }
    }
    eval_ctx_free(&ctx);
    return NULL;
}

int main(int argc, char **argv) {
    // First test semisymmetric closed-form squares for n=5, 9, 13!
    printf("=== SEMISYMMETRIC BLOCK CONSTRUCTIONS (n = 4k+1) ===\n");
    int test_ns[] = {5, 9, 13};
    for (int i = 0; i < 3; i++) {
        int tn = test_ns[i];
        init_comb_tables(tn);
        EvalCtx ctx; eval_ctx_init(&ctx, tn);
        Latin L; make_semisym_4k1(&L, tn);
        uint64_t t = count_full(&ctx, &L);
        printf("  semisym_4k1(%2d): valid=%d, full transversals = %llu\n", tn, verify_latin(&L, tn), (unsigned long long)t);
        eval_ctx_free(&ctx);
    }
    if (argc < 3) return 0;

    G_N = atoi(argv[1]);
    G_SECS = atof(argv[2]);
    init_comb_tables(G_N);

    // Quick test of all 5 near-Z_{n+1} / parity seeds!
    printf("\n=== LATIN V3 (NEAR-Z_{n+1} / MOD-2 / Z_6-BLOCK) SEARCH: n=%d, time=%.1fs ===\n", G_N, G_SECS);
    fflush(stdout);
    double t0 = now_sec();
    pthread_t th[10]; WArg args[10];
    for (int i = 0; i < 10; i++) { args[i].tid = i; args[i].t0 = t0; pthread_create(&th[i], NULL, worker_v3, &args[i]); }
    for (int i = 0; i < 10; i++) pthread_join(th[i], NULL);

    double dt = now_sec() - t0;
    printf("=== DONE n=%d in %.2fs | evals=%llu | BEST=%llu (valid=%d) ===\n",
           G_N, dt, (unsigned long long)atomic_load(&G_EVALS),
           (unsigned long long)G_BEST, verify_latin(&G_BEST_L, G_N));
    for (int r = 0; r < G_N; r++) {
        for (int c = 0; c < G_N; c++) printf("%2d ", G_BEST_L.a[r][c]);
        printf("\n");
    }
    return 0;
}
