#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXK 32

// ---------- EXACT RATIONAL COMPARISON (__int128, ZERO OVERFLOW) ----------
typedef struct {
    int64_t p;
    int64_t q; // always > 0
} Rat;

static inline int rat_lt(Rat a, Rat b) {
    return (__int128)a.p * b.q < (__int128)b.p * a.q;
}
static inline int rat_le(Rat a, Rat b) {
    return (__int128)a.p * b.q <= (__int128)b.p * a.q;
}
static inline int rat_gt(Rat a, Rat b) {
    return (__int128)a.p * b.q > (__int128)b.p * a.q;
}

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

// ---------- EXACT K-WAY MERGE SWEEP AT RATIONAL THRESHOLD delta = dp / dq ----------
// Tests whether the open intervals B_i = { t in [0, 1/2] : ||s_i * t|| < dp/dq }
// cover ALL of [0, 1/2].
// Returns:
//   1 if [0, 1/2] is COMPLETELY covered (meaning max_{t} min_i ||s_i t|| < dp/dq !!)
//   0 if there exists a witness t* in [0, 1/2] with min_i ||s_i t*|| >= dp/dq
// Also outputs witness t* if uncovered, and approximate uncovered measure.
typedef struct {
    int runner;
    int64_t m;
    Rat lo;
    Rat hi;
} StreamItem;

static inline void heap_push(StreamItem *h, int *sz, StreamItem it) {
    int i = (*sz)++;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (!rat_lt(it.lo, h[p].lo)) break;
        h[i] = h[p];
        i = p;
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
    // Open interval for (s_i, m): ((m*dq - dp) / (s_i*dq), (m*dq + dp) / (s_i*dq))
    // For m = 0: covers [0, dp / (s_i*dq))
    // Rightmost initial coverage from m=0 is max_i dp / (s_i * dq) = dp / (min_s * dq)
    StreamItem heap[MAXK];
    int hsz = 0;

    Rat cur = {0, 1};
    for (int i = 0; i < k; i++) {
        Rat r0 = {dp, s[i] * dq};
        if (rat_gt(r0, cur)) cur = r0;
        if (s[i] >= 2) {
            // Next interval is m = 1
            StreamItem it;
            it.runner = i;
            it.m = 1;
            it.lo = (Rat){dq - dp, s[i] * dq};
            it.hi = (Rat){dq + dp, s[i] * dq};
            heap_push(heap, &hsz, it);
        } else {
            // s[i] == 1: m = 1 centered at 1 -> left endpoint (dq - dp)/dq; can overlap 1/2 if dp/dq > 1/2 (not here)
            StreamItem it;
            it.runner = i;
            it.m = 1;
            it.lo = (Rat){dq - dp, dq};
            it.hi = (Rat){dq + dp, dq};
            heap_push(heap, &hsz, it);
        }
    }

    Rat half = {1, 2};
    while (hsz > 0) {
        if (rat_gt(cur, half)) return 1; // strictly past 1/2 -> [0, 1/2] fully covered!
        StreamItem it = heap_pop(heap, &hsz);
        if (!rat_lt(it.lo, cur)) {
            // it.lo >= cur -> cur itself is NOT in any open interval!
            if (rat_le(cur, half)) {
                if (witness_out) *witness_out = cur;
                return 0;
            }
            return 1;
        }
        if (rat_gt(it.hi, cur)) cur = it.hi;

        // Advance this runner to m+1 if lo <= 1/2
        int64_t nm = it.m + 1;
        int64_t si = s[it.runner];
        // Need (nm*dq - dp) / (si*dq) <= 1/2  <=>  2*(nm*dq - dp) <= si*dq
        if (2 * (nm * dq - dp) <= si * dq) {
            StreamItem nxt;
            nxt.runner = it.runner;
            nxt.m = nm;
            nxt.lo = (Rat){nm * dq - dp, si * dq};
            nxt.hi = (Rat){nm * dq + dp, si * dq};
            heap_push(heap, &hsz, nxt);
        }
    }

    if (rat_gt(cur, half)) return 1;
    if (witness_out) *witness_out = cur;
    return 0;
}

// Fast double-precision k-way sweep returning:
//   uncovered_measure at threshold delta, AND exact max gap via binary search!
typedef struct {
    int runner;
    int64_t m;
    double lo;
    double hi;
} DItem;

static inline void dheap_push(DItem *h, int *sz, DItem it) {
    int i = (*sz)++;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (it.lo >= h[p].lo) break;
        h[i] = h[p];
        i = p;
    }
    h[i] = it;
}

static inline DItem dheap_pop(DItem *h, int *sz) {
    DItem top = h[0];
    int n = --(*sz);
    if (n == 0) return top;
    h[0] = h[n];
    int i = 0;
    while (1) {
        int l = 2 * i + 1, r = 2 * i + 2, best = i;
        if (l < n && h[l].lo < h[best].lo) best = l;
        if (r < n && h[r].lo < h[best].lo) best = r;
        if (best == i) break;
        DItem tmp = h[i]; h[i] = h[best]; h[best] = tmp;
        i = best;
    }
    return top;
}

static double sweep_uncovered_double(const int64_t *s, int k, double delta, double *sample_t) {
    DItem heap[MAXK];
    int hsz = 0;
    double inv_s[MAXK];
    double cur = 0.0;
    for (int i = 0; i < k; i++) {
        inv_s[i] = 1.0 / (double)s[i];
        double r0 = delta * inv_s[i];
        if (r0 > cur) cur = r0;
        DItem it = {i, 1, (1.0 - delta) * inv_s[i], (1.0 + delta) * inv_s[i]};
        dheap_push(heap, &hsz, it);
    }
    double uncov = 0.0;
    double best_t = -1.0;
    while (hsz > 0) {
        if (cur >= 0.5) break;
        DItem it = dheap_pop(heap, &hsz);
        if (it.lo > cur) {
            double end = it.lo < 0.5 ? it.lo : 0.5;
            if (end > cur) {
                uncov += (end - cur);
                if (best_t < 0.0) best_t = 0.5 * (cur + end);
            }
            cur = it.hi;
        } else if (it.hi > cur) {
            cur = it.hi;
        }
        int64_t nm = it.m + 1;
        double nlo = ((double)nm - delta) * inv_s[it.runner];
        if (nlo <= 0.5) {
            DItem nxt = {it.runner, nm, nlo, ((double)nm + delta) * inv_s[it.runner]};
            dheap_push(heap, &hsz, nxt);
        }
    }
    if (cur < 0.5) {
        uncov += (0.5 - cur);
        if (best_t < 0.0) best_t = 0.5 * (cur + 0.5);
    }
    if (sample_t) *sample_t = best_t;
    return uncov;
}

static double approx_max_gap(const int64_t *s, int k) {
    double lo = 0.0, hi = 0.5;
    for (int it = 0; it < 28; it++) {
        double mid = 0.5 * (lo + hi);
        if (sweep_uncovered_double(s, k, mid, NULL) > 0.0) lo = mid;
        else hi = mid;
    }
    return 0.5 * (lo + hi);
}

// Verify witness exact min distance
static Rat eval_min_dist_exact(const int64_t *s, int k, Rat t) {
    Rat best = {1, 2};
    for (int i = 0; i < k; i++) {
        // || s[i] * t.p / t.q ||
        int64_t num = (int64_t)(((__int128)s[i] * t.p) % t.q);
        if (2 * num > t.q) num = t.q - num;
        Rat d = {num, t.q};
        if (rat_lt(d, best)) best = d;
    }
    int64_t g = gcd64(best.p, best.q);
    best.p /= g; best.q /= g;
    return best;
}

// ---------- POSITIVE CONTROLS ----------
static void run_positive_controls(void) {
    printf("=== LONELY RUNNER POSITIVE CONTROLS ===\n");
    // 1. Standard tight sets {1, 2, ..., k} -> exact gap 1/(k+1)
    for (int k = 1; k <= 12; k++) {
        int64_t s[MAXK];
        for (int i = 0; i < k; i++) s[i] = i + 1;
        Rat w;
        int cov_eq = is_covered_exact(s, k, 1, k + 1, &w);
        int cov_gt = is_covered_exact(s, k, 10001, 10000LL * (k + 1), NULL);
        Rat d = eval_min_dist_exact(s, k, w);
        double ap = approx_max_gap(s, k);
        if (cov_eq != 0 || cov_gt != 1 || d.p * (k + 1) != d.q) {
            printf("FAIL on {1..%d}: cov_eq=%d cov_gt=%d d=%lld/%lld\n",
                   k, cov_eq, cov_gt, (long long)d.p, (long long)d.q);
            exit(1);
        }
        printf("  {1..%2d}: exact max gap = %lld/%lld (approx %.6f) [OK]\n",
               k, (long long)d.p, (long long)d.q, ap);
    }

    // 2. Known sporadic tight sets (Goddyn-Wong / Bohman-Holzman-Kleitman / Tao)
    // k=3: {1, 3, 4} -> max gap? At t=1/4: 1/4, 1/4, 0; at t=2/7? 2/7, 1/7, 1/7; at t=1/2? Wait:
    // Actually known tight sets:
    // k=4: {1, 3, 4, 7} -> max gap = 1/5? Let's check!
    // k=5: {1, 2, 3, 4, 5}, {1, 3, 4, 5, 9}?
    // k=6: {1, 2, 3, 4, 5, 7}? No, {1, 2, 3, 4, 5, 6} -> 1/7; {1, 2, 3, 5, 6, 7}?
    struct { int k; int64_t s[10]; const char *name; } cases[] = {
        {3, {1, 2, 3}, "{1,2,3}"},
        {3, {1, 3, 4}, "{1,3,4}"},
        {4, {1, 3, 4, 7}, "{1,3,4,7}"},
        {4, {1, 2, 3, 5}, "{1,2,3,5}"},
        {5, {1, 2, 3, 4, 5}, "{1,2,3,4,5}"},
        {5, {1, 2, 3, 5, 7}, "{1,2,3,5,7}"},
        {6, {1, 2, 3, 4, 5, 7}, "{1,2,3,4,5,7}"},
        {7, {1, 2, 3, 4, 5, 6, 7}, "{1,2,3,4,5,6,7}"},
    };
    for (int c = 0; c < 8; c++) {
        int k = cases[c].k;
        Rat w;
        int cov = is_covered_exact(cases[c].s, k, 1, k + 1, &w);
        double ap = approx_max_gap(cases[c].s, k);
        Rat d = eval_min_dist_exact(cases[c].s, k, w);
        printf("  %-18s (k=%d, 1/(k+1)=%.6f): cov=%d witness=%lld/%lld dist=%lld/%lld approx=%.6f\n",
               cases[c].name, k, 1.0/(k+1), cov, (long long)w.p, (long long)w.q,
               (long long)d.p, (long long)d.q, ap);
        if (cov != 0) { printf("UNEXPECTED COUNTEREXAMPLE ON POSITIVE CONTROL!\n"); exit(1); }
    }
    printf("ALL LONELY RUNNER POSITIVE CONTROLS PASSED!\n\n");
}

// ---------- PRNG ----------
typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(Rng *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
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
static inline int64_t rng_int(Rng *r, int64_t b) { return (int64_t)(rng_next(r) % (uint64_t)b); }
static inline double rng_dbl(Rng *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }

// ---------- STRUCTURED & EVOLUTIONARY SEARCH AT OPEN FRONTIER k >= 15 ----------
static int G_K = 15;
static double G_SECS = 15.0;
static int64_t G_MAXS = 240;
static int G_THREADS = 10;

static pthread_mutex_t G_LOCK = PTHREAD_MUTEX_INITIALIZER;
static double G_BEST_GAP = 1.0;
static double G_BEST_UNCOV = 1.0;
static int64_t G_BEST_S[MAXK];
static atomic_uint_fast64_t G_EVALS = 0;
static atomic_int G_FOUND = 0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

static void normalize_set(int64_t *s, int k) {
    qsort(s, (size_t)k, sizeof(int64_t), cmp_i64);
    int64_t g = s[0];
    for (int i = 1; i < k; i++) g = gcd64(g, s[i]);
    if (g > 1) for (int i = 0; i < k; i++) s[i] /= g;
}

static int is_valid_set(const int64_t *s, int k) {
    for (int i = 0; i < k; i++) {
        if (s[i] <= 0) return 0;
        for (int j = i + 1; j < k; j++) if (s[i] == s[j]) return 0;
    }
    return 1;
}

// Pool of smooth / highly-composite / structured speeds
static int64_t SMOOTH_POOL[2000];
static int N_SMOOTH = 0;

static void build_smooth_pool(int64_t maxs) {
    N_SMOOTH = 0;
    for (int64_t x = 1; x <= maxs; x++) {
        int64_t t = x;
        while (t % 2 == 0) t /= 2;
        while (t % 3 == 0) t /= 3;
        while (t % 5 == 0) t /= 5;
        while (t % 7 == 0) t /= 7;
        while (t % 11 == 0) t /= 11;
        if (t == 1 || x <= 60) {
            SMOOTH_POOL[N_SMOOTH++] = x;
        }
    }
}

typedef struct { int tid; double t0; } WArg;

static void init_speeds(int64_t *s, int k, int tid, int restart, Rng *rng) {
    int kind = (tid + restart) % 5;
    if (kind == 0) {
        // Perturbation of {1, 2, ..., k} (known exact tight 1/(k+1)!)
        for (int i = 0; i < k; i++) s[i] = i + 1;
        int swaps = 1 + (int)rng_int(rng, 4);
        for (int w = 0; w < swaps; w++) {
            int idx = (int)rng_int(rng, k);
            int64_t val = 1 + rng_int(rng, k * 4);
            int dup = 0;
            for (int j = 0; j < k; j++) if (s[j] == val) dup = 1;
            if (!dup) s[idx] = val;
        }
    } else if (kind == 1) {
        // Goddyn-Wong style: skip 1 or 2 from {1..k+2} or add multiples of 2,3
        int skip = 1 + (int)rng_int(rng, k);
        int p = 0;
        for (int v = 1; p < k; v++) {
            if (v == skip) continue;
            s[p++] = v;
        }
    } else if (kind == 2) {
        // Smooth pool subset (high pairwise gcds!)
        int p = 0;
        s[p++] = 1;
        while (p < k) {
            int64_t v = SMOOTH_POOL[rng_int(rng, N_SMOOTH)];
            int dup = 0;
            for (int j = 0; j < p; j++) if (s[j] == v) dup = 1;
            if (!dup) s[p++] = v;
        }
    } else if (kind == 3) {
        // Divisors of highly composite number (720, 840, 1260, 2520) or multiples of 1..k
        int64_t hcn[] = {360, 720, 840, 1260, 2520};
        int64_t M = hcn[rng_int(rng, 5)];
        int64_t divs[200]; int nd = 0;
        for (int64_t d = 1; d <= M && d <= G_MAXS; d++) if (M % d == 0) divs[nd++] = d;
        int p = 0;
        while (p < k && p < nd) {
            int64_t v = divs[rng_int(rng, nd)];
            int dup = 0;
            for (int j = 0; j < p; j++) if (s[j] == v) dup = 1;
            if (!dup) s[p++] = v;
        }
        while (p < k) {
            int64_t v = 1 + rng_int(rng, G_MAXS);
            int dup = 0;
            for (int j = 0; j < p; j++) if (s[j] == v) dup = 1;
            if (!dup) s[p++] = v;
        }
    } else {
        // Arithmetic progression / shifted
        int64_t step = 1 + rng_int(rng, 4);
        int64_t start = 1 + rng_int(rng, 3);
        for (int i = 0; i < k; i++) s[i] = start + i * step;
    }
    normalize_set(s, k);
}

static void *lr_worker(void *argp) {
    WArg *wa = (WArg *)argp;
    int k = G_K;
    double thresh = 1.0 / (double)(k + 1);
    // Test slightly BELOW threshold (0.995/(k+1)) to guide SA smoothly toward covering ALL of [0,1/2]!
    double probe_delta = thresh * 0.999;

    Rng rng;
    rng_seed(&rng, (uint64_t)time(NULL) ^ ((uint64_t)(wa->tid + 17) * 0x517cc1b727220a95ULL));

    int restart = 0;
    while (!atomic_load(&G_FOUND) && (now_sec() - wa->t0) < G_SECS) {
        int64_t cur[MAXK];
        init_speeds(cur, k, wa->tid, restart++, &rng);
        double cur_uncov = sweep_uncovered_double(cur, k, probe_delta, NULL);

        for (int step = 0; step < 25000 && !atomic_load(&G_FOUND); step++) {
            if ((step & 255) == 0 && (now_sec() - wa->t0) >= G_SECS) break;

            int64_t cand[MAXK];
            memcpy(cand, cur, (size_t)k * sizeof(int64_t));

            // Propose move: replace 1 (or 2) speeds
            int nchg = (rng_int(&rng, 6) == 0) ? 2 : 1;
            for (int c = 0; c < nchg; c++) {
                int idx = (int)rng_int(&rng, k);
                int64_t val;
                int mk = (int)rng_int(&rng, 4);
                if (mk == 0) {
                    val = cand[idx] + (rng_int(&rng, 2) ? 1 : -1) * (1 + rng_int(&rng, 5));
                    if (val < 1) val = 1 + rng_int(&rng, 20);
                    if (val > G_MAXS) val = G_MAXS;
                } else if (mk == 1) {
                    val = SMOOTH_POOL[rng_int(&rng, N_SMOOTH)];
                } else if (mk == 2) {
                    // Multiplicative neighbor: s_j * m or s_j / m
                    int j = (int)rng_int(&rng, k);
                    int mult = 2 + (int)rng_int(&rng, 4);
                    val = (rng_int(&rng, 2) == 0) ? cand[j] * mult : (cand[j] / mult);
                    if (val < 1 || val > G_MAXS) val = 1 + rng_int(&rng, G_MAXS);
                } else {
                    val = 1 + rng_int(&rng, G_MAXS);
                }
                int dup = 0;
                for (int j = 0; j < k; j++) if (j != idx && cand[j] == val) { dup = 1; break; }
                if (!dup && val >= 1 && val <= G_MAXS) cand[idx] = val;
            }
            if (!is_valid_set(cand, k)) continue;
            normalize_set(cand, k);

            // Fast exact check at 1/(k+1) FIRST if probe is very small!
            double c_uncov = sweep_uncovered_double(cand, k, probe_delta, NULL);
            atomic_fetch_add(&G_EVALS, 1);

            if (c_uncov < 1e-4) {
                // Run 100% EXACT rational check at 1/(k+1)!
                Rat w;
                int cov = is_covered_exact(cand, k, 1, k + 1, &w);
                if (cov == 1) {
                    pthread_mutex_lock(&G_LOCK);
                    printf("\n!!! EXACT COUNTEREXAMPLE FOUND FOR k=%d (1/(k+1)=1/%d) !!!\nSpeeds: ", k, k + 1);
                    for (int i = 0; i < k; i++) printf("%lld ", (long long)cand[i]);
                    printf("\n");
                    fflush(stdout);
                    G_BEST_GAP = approx_max_gap(cand, k);
                    memcpy(G_BEST_S, cand, (size_t)k * sizeof(int64_t));
                    atomic_store(&G_FOUND, 1);
                    pthread_mutex_unlock(&G_LOCK);
                    break;
                }
            }

            double T = 0.004 * pow(0.001, (double)step / 25000.0);
            if (c_uncov <= cur_uncov || rng_dbl(&rng) < exp((cur_uncov - c_uncov) / T)) {
                memcpy(cur, cand, (size_t)k * sizeof(int64_t));
                cur_uncov = c_uncov;

                if (c_uncov < G_BEST_UNCOV) {
                    double gap = approx_max_gap(cand, k);
                    pthread_mutex_lock(&G_LOCK);
                    if (c_uncov < G_BEST_UNCOV || gap < G_BEST_GAP - 1e-9) {
                        if (c_uncov < G_BEST_UNCOV) G_BEST_UNCOV = c_uncov;
                        if (gap < G_BEST_GAP) G_BEST_GAP = gap;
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
    run_positive_controls();
    if (argc < 4) {
        printf("Usage: %s <k_moving> <max_speed> <seconds>\n", argv[0]);
        return 0;
    }
    G_K = atoi(argv[1]);
    G_MAXS = atoll(argv[2]);
    G_SECS = atof(argv[3]);
    build_smooth_pool(G_MAXS);

    printf("=== LONELY RUNNER SEARCH: k=%d moving (%d total, thresh=1/%d=%.6f), max_s=%lld, time=%.1fs ===\n",
           G_K, G_K + 1, G_K + 1, 1.0 / (G_K + 1), (long long)G_MAXS, G_SECS);
    fflush(stdout);

    double t0 = now_sec();
    pthread_t th[32];
    WArg args[32];
    for (int i = 0; i < G_THREADS; i++) {
        args[i].tid = i; args[i].t0 = t0;
        pthread_create(&th[i], NULL, lr_worker, &args[i]);
    }
    for (int i = 0; i < G_THREADS; i++) pthread_join(th[i], NULL);

    double dt = now_sec() - t0;
    uint64_t ev = atomic_load(&G_EVALS);
    printf("DONE k=%d in %.2fs | evals=%llu (%.0f/sec) | best_gap=%.8f (1/(k+1)=%.8f) | best_uncov=%.8f\n",
           G_K, dt, (unsigned long long)ev, ev / dt, G_BEST_GAP, 1.0 / (G_K + 1), G_BEST_UNCOV);
    printf("Best speeds: ");
    for (int i = 0; i < G_K; i++) printf("%lld ", (long long)G_BEST_S[i]);
    printf("\n");
    Rat w;
    int cov = is_covered_exact(G_BEST_S, G_K, 1, G_K + 1, &w);
    Rat d = eval_min_dist_exact(G_BEST_S, G_K, w);
    printf("EXACT CHECK: covered=%d witness=%lld/%lld min_dist=%lld/%lld\n",
           cov, (long long)w.p, (long long)w.q, (long long)d.p, (long long)d.q);
    return 0;
}
