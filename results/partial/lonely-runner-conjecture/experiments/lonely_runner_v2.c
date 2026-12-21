#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXK 32

typedef struct { int64_t p, q; } Rat;
static inline int rat_lt(Rat a, Rat b) { return (__int128)a.p * b.q < (__int128)b.p * a.q; }
static inline int rat_le(Rat a, Rat b) { return (__int128)a.p * b.q <= (__int128)b.p * a.q; }
static inline int rat_gt(Rat a, Rat b) { return (__int128)a.p * b.q > (__int128)b.p * a.q; }
static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a; if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

typedef struct { int runner; int64_t m; Rat lo, hi; } StreamItem;
static inline void heap_push(StreamItem *h, int *sz, StreamItem it) {
    int i = (*sz)++;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (!rat_lt(it.lo, h[p].lo)) break;
        h[i] = h[p]; i = p;
    }
    h[i] = it;
}
static inline StreamItem heap_pop(StreamItem *h, int *sz) {
    StreamItem top = h[0];
    int n = --(*sz);
    if (n == 0) return top;
    h[0] = h[n];
    int i = 0;
    while (1) {
        int l = 2 * i + 1, r = 2 * i + 2, best = i;
        if (l < n && rat_lt(h[l].lo, h[best].lo)) best = l;
        if (r < n && rat_lt(h[r].lo, h[best].lo)) best = r;
        if (best == i) break;
        StreamItem tmp = h[i]; h[i] = h[best]; h[best] = tmp;
        i = best;
    }
    return top;
}

static int is_covered_exact(const int64_t *s, int k, int64_t dp, int64_t dq, Rat *witness_out) {
    StreamItem heap[MAXK]; int hsz = 0;
    Rat cur = {0, 1};
    for (int i = 0; i < k; i++) {
        Rat r0 = {dp, s[i] * dq};
        if (rat_gt(r0, cur)) cur = r0;
        StreamItem it = {i, 1, {dq - dp, s[i] * dq}, {dq + dp, s[i] * dq}};
        heap_push(heap, &hsz, it);
    }
    Rat half = {1, 2};
    while (hsz > 0) {
        if (rat_gt(cur, half)) return 1;
        StreamItem it = heap_pop(heap, &hsz);
        if (!rat_lt(it.lo, cur)) {
            if (rat_le(cur, half)) { if (witness_out) *witness_out = cur; return 0; }
            return 1;
        }
        if (rat_gt(it.hi, cur)) cur = it.hi;
        int64_t nm = it.m + 1, si = s[it.runner];
        if (2 * (nm * dq - dp) <= si * dq) {
            StreamItem nxt = {it.runner, nm, {nm * dq - dp, si * dq}, {nm * dq + dp, si * dq}};
            heap_push(heap, &hsz, nxt);
        }
    }
    if (rat_gt(cur, half)) return 1;
    if (witness_out) *witness_out = cur;
    return 0;
}

// Fast double sweep returning BOTH exact uncovered measure AND count of uncovered gaps at delta = 1/(k+1)
typedef struct { int runner; int64_t m; double lo, hi; } DItem;
static inline void dheap_push(DItem *h, int *sz, DItem it) {
    int i = (*sz)++;
    while (i > 0) { int p = (i - 1) >> 1; if (it.lo >= h[p].lo) break; h[i] = h[p]; i = p; }
    h[i] = it;
}
static inline DItem dheap_pop(DItem *h, int *sz) {
    DItem top = h[0]; int n = --(*sz);
    if (n == 0) return top;
    h[0] = h[n]; int i = 0;
    while (1) {
        int l = 2 * i + 1, r = 2 * i + 2, best = i;
        if (l < n && h[l].lo < h[best].lo) best = l;
        if (r < n && h[r].lo < h[best].lo) best = r;
        if (best == i) break;
        DItem tmp = h[i]; h[i] = h[best]; h[best] = tmp; i = best;
    }
    return top;
}

// Evaluate uncovered measure at exact delta = 1/(k+1) PLUS count of uncovered gaps (even zero-width boundary touch points!)
static double sweep_exact_thresh(const int64_t *s, int k, double delta, int *num_gaps_out) {
    DItem heap[MAXK]; int hsz = 0;
    double inv_s[MAXK], cur = 0.0;
    for (int i = 0; i < k; i++) {
        inv_s[i] = 1.0 / (double)s[i];
        double r0 = delta * inv_s[i];
        if (r0 > cur) cur = r0;
        DItem it = {i, 1, (1.0 - delta) * inv_s[i], (1.0 + delta) * inv_s[i]};
        dheap_push(heap, &hsz, it);
    }
    double uncov = 0.0;
    int gaps = 0;
    while (hsz > 0) {
        if (cur > 0.5 + 1e-12) break;
        DItem it = dheap_pop(heap, &hsz);
        if (it.lo >= cur - 1e-13) {
            double end = it.lo < 0.5 ? it.lo : 0.5;
            if (end >= cur - 1e-13) {
                if (end > cur) uncov += (end - cur);
                gaps++;
            }
            if (it.hi > cur) cur = it.hi;
        } else if (it.hi > cur) {
            cur = it.hi;
        }
        int64_t nm = it.m + 1;
        double nlo = ((double)nm - delta) * inv_s[it.runner];
        if (nlo <= 0.5 + 1e-12) {
            DItem nxt = {it.runner, nm, nlo, ((double)nm + delta) * inv_s[it.runner]};
            dheap_push(heap, &hsz, nxt);
        }
    }
    if (cur <= 0.5 + 1e-12) {
        if (cur < 0.5) uncov += (0.5 - cur);
        gaps++;
    }
    if (num_gaps_out) *num_gaps_out = gaps;
    return uncov;
}

// Fast necessary condition check: how many m in {2..k+1} fail to divide ANY s_i?
static int missing_divisors(const int64_t *s, int k) {
    int miss = 0;
    for (int m = 2; m <= k + 1; m++) {
        int ok = 0;
        for (int i = 0; i < k; i++) if (s[i] % m == 0) { ok = 1; break; }
        if (!ok) miss++;
    }
    return miss;
}

// PRNG
typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(Rng *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9; uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45); return res;
}
static void rng_seed(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL; uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}
static inline int64_t rng_int(Rng *r, int64_t b) { return (int64_t)(rng_next(r) % (uint64_t)b); }
static inline double rng_dbl(Rng *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}
static void normalize(int64_t *s, int k) {
    qsort(s, (size_t)k, sizeof(int64_t), cmp_i64);
    int64_t g = s[0];
    for (int i = 1; i < k; i++) g = gcd64(g, s[i]);
    if (g > 1) for (int i = 0; i < k; i++) s[i] /= g;
}

static int G_K = 17;
static int64_t G_MAXS = 600;
static double G_SECS = 15.0;
static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static double G_BEST_UNCOV = 1e9;
static int G_BEST_GAPS = 1000000;
static int64_t G_BEST_S[MAXK];
static atomic_uint_fast64_t G_EVALS = 0;
static atomic_int G_FOUND = 0;

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

// Build a valid divisor-complete seed: EVERY m in {2..k+1} divides at least one s_i!
// Strategy: include {k+1, k, ..., ceil((k+1)/2)} (which automatically covers ALL m <= k+1!),
// OR combine some of them via lcm, and fill remaining slots with small/smooth/covering speeds!
static void make_div_complete_seed(int64_t *s, int k, Rng *rng, int style) {
    int p = 0;
    if (style == 0) {
        // Take {1, 2, ..., k+1} minus ONE element d <= (k+1)/2 (so EVERY m <= k+1 still divides some element!)
        int drop = 1 + (int)rng_int(rng, (k + 1) / 2);
        for (int v = 1; v <= k + 1; v++) if (v != drop) s[p++] = v;
    } else if (style == 1) {
        // Drop 2 or 3 small elements from {1..k+1}, replace with multiples / lcms!
        int used[2000] = {0};
        for (int v = (k + 1) / 2 + 1; v <= k + 1; v++) { s[p++] = v; used[v] = 1; }
        while (p < k) {
            int64_t v = 1 + rng_int(rng, k * 3);
            if (v < 2000 && !used[v]) { s[p++] = v; used[v] = 1; }
        }
    } else {
        // Pack high divisors via lcm into fewer slots, leaving more slots for low-speed wide intervals!
        // Put 1, 2, 3, 4, 5, 6, ... plus multiples covering all m <= k+1
        int64_t cand[MAXK];
        int half = (k + 1) / 2;
        int nreq = (k + 1) - half; // elements half+1 .. k+1
        for (int i = 0; i < nreq; i++) cand[i] = half + 1 + i;
        // Randomly merge pairs via lcm if <= G_MAXS
        int len = nreq;
        for (int t = 0; t < 4 && len > 4; t++) {
            int i = (int)rng_int(rng, len), j = (int)rng_int(rng, len - 1);
            if (j >= i) j++;
            int64_t L = cand[i] / gcd64(cand[i], cand[j]) * cand[j];
            if (L <= G_MAXS) {
                cand[i] = L;
                cand[j] = cand[--len];
            }
        }
        for (int i = 0; i < len && p < k; i++) {
            int dup = 0;
            for (int j = 0; j < p; j++) if (s[j] == cand[i]) dup = 1;
            if (!dup) s[p++] = cand[i];
        }
        // Fill remaining with small distinct integers (wide intervals!)
        for (int64_t v = 1; p < k; v++) {
            int64_t pick = (rng_int(rng, 3) == 0) ? (1 + rng_int(rng, k * 4)) : v;
            int dup = 0;
            for (int j = 0; j < p; j++) if (s[j] == pick) dup = 1;
            if (!dup && pick <= G_MAXS) s[p++] = pick;
        }
    }
    normalize(s, k);
}

typedef struct { int tid; double t0; } WArg;

static void *worker_lr2(void *argp) {
    WArg *wa = (WArg *)argp;
    int k = G_K;
    double delta = 1.0 / (double)(k + 1);
    Rng rng; rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(wa->tid + 99) * 0x9e3779b97f4a7c15ULL));

    int restart = 0;
    while (!atomic_load(&G_FOUND) && (now_sec() - wa->t0) < G_SECS) {
        int64_t cur[MAXK];
        make_div_complete_seed(cur, k, &rng, (wa->tid + restart) % 3);
        restart++;

        int cur_gaps = 0;
        double cur_u = sweep_exact_thresh(cur, k, delta, &cur_gaps);
        int cur_miss = missing_divisors(cur, k);
        double cur_obj = cur_u + 0.002 * cur_miss + 1e-6 * cur_gaps;

        for (int step = 0; step < 15000 && !atomic_load(&G_FOUND); step++) {
            if ((step & 255) == 0 && (now_sec() - wa->t0) >= G_SECS) break;

            int64_t cand[MAXK];
            memcpy(cand, cur, (size_t)k * sizeof(int64_t));

            int idx = (int)rng_int(&rng, k);
            int mk = (int)rng_int(&rng, 4);
            int64_t val;
            if (mk == 0) {
                val = cand[idx] + (rng_int(&rng, 2) ? 1 : -1) * (1 + rng_int(&rng, 4));
            } else if (mk == 1) {
                // Keep divisor structure: multiply/divide by small factor or add multiple of divisor
                int j = (int)rng_int(&rng, k);
                int m = 2 + (int)rng_int(&rng, 5);
                val = rng_int(&rng, 2) ? cand[j] * m : cand[j] / m;
            } else if (mk == 2) {
                // Small integer (wide interval!)
                val = 1 + rng_int(&rng, 4 * k);
            } else {
                // Random multiple of a required divisor m in {2..k+1}
                int m = 2 + (int)rng_int(&rng, k);
                val = m * (1 + rng_int(&rng, G_MAXS / m));
            }
            if (val < 1 || val > G_MAXS) continue;
            int dup = 0;
            for (int j = 0; j < k; j++) if (j != idx && cand[j] == val) { dup = 1; break; }
            if (dup) continue;
            cand[idx] = val;
            normalize(cand, k);

            int miss = missing_divisors(cand, k);
            // Fast prune if too many missing divisors!
            if (miss > 1 && rng_int(&rng, 10) != 0) continue;

            int gaps = 0;
            double u = sweep_exact_thresh(cand, k, delta, &gaps);
            atomic_fetch_add(&G_EVALS, 1);

            if (u < 1e-9 || gaps == 0) {
                // 100% EXACT RATIONAL CHECK!
                Rat w;
                int cov = is_covered_exact(cand, k, 1, k + 1, &w);
                if (cov == 1) {
                    pthread_mutex_lock(&G_LOCK);
                    printf("\n!!! EXACT COUNTEREXAMPLE FOR LONELY RUNNER k=%d (thresh 1/%d) !!!\nSpeeds: ", k, k + 1);
                    for (int i = 0; i < k; i++) printf("%lld ", (long long)cand[i]);
                    printf("\n"); fflush(stdout);
                    memcpy(G_BEST_S, cand, (size_t)k * sizeof(int64_t));
                    G_BEST_UNCOV = 0.0; G_BEST_GAPS = 0;
                    atomic_store(&G_FOUND, 1);
                    pthread_mutex_unlock(&G_LOCK);
                    break;
                }
            }

            double obj = u + 0.002 * miss + 1e-6 * gaps;
            double T = 0.003 * pow(0.002, (double)step / 15000.0);
            if (obj <= cur_obj || rng_dbl(&rng) < exp((cur_obj - obj) / T)) {
                memcpy(cur, cand, (size_t)k * sizeof(int64_t));
                cur_obj = obj; cur_u = u; cur_gaps = gaps; cur_miss = miss;
                if (miss == 0 && (u < G_BEST_UNCOV - 1e-12 || (fabs(u - G_BEST_UNCOV) < 1e-12 && gaps < G_BEST_GAPS))) {
                    pthread_mutex_lock(&G_LOCK);
                    if (u < G_BEST_UNCOV - 1e-12 || (fabs(u - G_BEST_UNCOV) < 1e-12 && gaps < G_BEST_GAPS)) {
                        G_BEST_UNCOV = u; G_BEST_GAPS = gaps;
                        memcpy(G_BEST_S, cand, (size_t)k * sizeof(int64_t));
                    }
                    pthread_mutex_unlock(&G_LOCK);
                }
            }
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) { printf("Usage: %s <k> <max_s> <secs>\n", argv[0]); return 1; }
    G_K = atoi(argv[1]); G_MAXS = atoll(argv[2]); G_SECS = atof(argv[3]);
    printf("=== LONELY RUNNER V2 (DIVISOR-COMPLETE!) k=%d (thresh 1/%d), max_s=%lld, time=%.1fs ===\n",
           G_K, G_K + 1, (long long)G_MAXS, G_SECS);
    fflush(stdout);
    double t0 = now_sec();
    pthread_t th[10]; WArg args[10];
    for (int i = 0; i < 10; i++) { args[i].tid = i; args[i].t0 = t0; pthread_create(&th[i], NULL, worker_lr2, &args[i]); }
    for (int i = 0; i < 10; i++) pthread_join(th[i], NULL);
    double dt = now_sec() - t0;
    printf("DONE k=%d in %.2fs | evals=%llu (%.0f/s) | best_uncov=%.9f | best_gaps=%d\n",
           G_K, dt, (unsigned long long)atomic_load(&G_EVALS), atomic_load(&G_EVALS)/dt, G_BEST_UNCOV, G_BEST_GAPS);
    printf("Best divisor-complete speeds: ");
    for (int i = 0; i < G_K; i++) printf("%lld ", (long long)G_BEST_S[i]);
    printf("\n");
    Rat w;
    int cov = is_covered_exact(G_BEST_S, G_K, 1, G_K + 1, &w);
    printf("EXACT CHECK at 1/%d: covered=%d, witness=%lld/%lld\n", G_K + 1, cov, (long long)w.p, (long long)w.q);
    return 0;
}
