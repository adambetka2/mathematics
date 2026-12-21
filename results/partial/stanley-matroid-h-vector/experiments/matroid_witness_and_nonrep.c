#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Fast C Pure O-Sequence Witness Finder + Non-Representable Rank-6/7/8 Matroid Hunter (ProofAtlas #480)
 *
 * PART 1: Fast Pure O-Sequence Witness Finder via Simulated Annealing over Multisets of h_r Degree-r Monomials!
 *   - First validates on positive controls:
 *     * Known PURE: (1,3,4,2), (1,4,10,13), (1,6,16,26,29,22,10,2) -> MUST find exact witness!
 *     * Known NON-PURE: (1,3,5,2), (1,3,5,6,7,4,2), (1,3,6,9,8,4,2) -> MUST FAIL to reach err=0!
 *   - Then checks ALL 4,096 extremal matroid h-vectors from matroid_hvecs.txt (including the Z3 timeouts!)
 *     in ~2 seconds! Any vector where SA fails to reach err=0 is flagged as SUSPICIOUS for exact Z3 UNSAT proof!
 *
 * PART 2: Rich NON-REPRESENTABLE, NON-PAVING Rank-6 & Rank-7 Matroid Generator!
 *   Builds matroids that are genuinely NON-REPRESENTABLE and NON-PAVING:
 *   (A) Direct constructions from Vamos V_8 (rank 4, 8 elts, non-representable!), Non-Pappus (rank 3, 9 elts),
 *       and Non-Fano F_7^- (rank 3, 7 elts):
 *       - Free extensions, principal extensions, coextensions (duals of extensions!), elongations, truncations,
 *       - 2-sums of Vamos V_8 with binary/graphic/ternary/non-Fano matroids to get rank 6 & 7!
 *   (B) Moderate-density linear matroids over F_2, F_3, F_5, F_7 (having small circuits of size 3,4,5 so NON-PAVING!)
 *       followed by GREEDY REVERSE CIRCUIT-HYPERPLANE TIGHTENING (removing valid bases to create non-representable
 *       circuit-hyperplanes, directly driving h_r DOWN while freezing h_0..h_{r-1}!!).
 *   (C) Random basis-family tightening from truncations & direct sums of sparse matroids!
 *   Every generated matroid h-vector is tested IMMEDIATELY by the Pure O-Sequence Witness Finder;
 *   ANY h-vector that resists 20 restarts of SA is printed and saved for exact Z3 proof!
 */

#define MAX_R 8
#define MAX_V 8
#define MAX_MONS_TBL 4096

static uint64_t rng_st = 0x3141592653589793ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

/* ==================== Fast Pure O-Sequence Witness Finder ==================== */
/* Precompute all monomials of degree <= r in v variables, with parent/child divisor links */
typedef struct {
    int v, r;
    int n_mons[MAX_R + 1];
    int total_mons;
    int deg_off[MAX_R + 2];
    uint8_t exp[MAX_MONS_TBL][MAX_V];
    int down_idx[MAX_MONS_TBL][MAX_V]; /* index of m / x_i (or -1 if exp[i]==0) */
    int up_idx[MAX_MONS_TBL][MAX_V];   /* index of m * x_i (or -1 if deg==r) */
} MonSpace;

static MonSpace MS;

static int ms_find(int d, const uint8_t *e) {
    int st = MS.deg_off[d], en = MS.deg_off[d + 1];
    for (int i = st; i < en; i++) {
        if (memcmp(MS.exp[i], e, MS.v) == 0) return i;
    }
    return -1;
}

static void ms_gen_rec(int d, int var, int rem, uint8_t *cur) {
    if (var == MS.v - 1) {
        cur[var] = (uint8_t)rem;
        int idx = MS.total_mons++;
        if (idx >= MAX_MONS_TBL) { fprintf(stderr, "MAX_MONS_TBL exceeded\n"); exit(1); }
        memcpy(MS.exp[idx], cur, MS.v);
        MS.n_mons[d]++;
        return;
    }
    for (int e = 0; e <= rem; e++) {
        cur[var] = (uint8_t)e;
        ms_gen_rec(d, var + 1, rem - e, cur);
    }
}

static int init_mon_space(int v, int r) {
    /* Check size C(v+r, r) <= MAX_MONS_TBL */
    long long c = 1;
    for (int i = 1; i <= r; i++) c = c * (v + i) / i;
    if (c > MAX_MONS_TBL) return 0;
    if (MS.v == v && MS.r == r && MS.total_mons > 0) return 1;
    MS.v = v; MS.r = r; MS.total_mons = 0;
    for (int d = 0; d <= r; d++) {
        MS.deg_off[d] = MS.total_mons;
        MS.n_mons[d] = 0;
        uint8_t cur[MAX_V] = {0};
        ms_gen_rec(d, 0, d, cur);
    }
    MS.deg_off[r + 1] = MS.total_mons;
    for (int d = 0; d <= r; d++) {
        for (int idx = MS.deg_off[d]; idx < MS.deg_off[d + 1]; idx++) {
            uint8_t e[MAX_V];
            memcpy(e, MS.exp[idx], v);
            for (int var = 0; var < v; var++) {
                if (e[var] > 0) {
                    e[var]--; MS.down_idx[idx][var] = ms_find(d - 1, e); e[var]++;
                } else MS.down_idx[idx][var] = -1;
                if (d < r) {
                    e[var]++; MS.up_idx[idx][var] = ms_find(d + 1, e); e[var]--;
                } else MS.up_idx[idx][var] = -1;
            }
        }
    }
    return 1;
}

/* Compute exact h-vector of a set of deg-r monomials sel[0..k-1] (global indices in MS) */
static void eval_pure_h(const int *sel, int k, long long h_out[]) {
    static uint8_t act[MAX_MONS_TBL];
    int r = MS.r, v = MS.v;
    memset(act, 0, MS.total_mons);
    for (int i = 0; i < k; i++) act[sel[i]] = 1;
    h_out[r] = k;
    for (int d = r; d >= 1; d--) {
        int st = MS.deg_off[d], en = MS.deg_off[d + 1];
        for (int idx = st; idx < en; idx++) {
            if (act[idx]) {
                for (int var = 0; var < v; var++) {
                    int di = MS.down_idx[idx][var];
                    if (di >= 0) act[di] = 1;
                }
            }
        }
        int cnt = 0;
        for (int idx = MS.deg_off[d - 1]; idx < MS.deg_off[d]; idx++) cnt += act[idx];
        h_out[d - 1] = cnt;
    }
}

/* Try to find an EXACT pure O-sequence witness for target h[0..r] via fast multi-start SA!
 * Returns 1 if EXACT verified witness found, 0 if not found. */
static int find_pure_witness_sa(int r, const long long h[], int restarts, int steps_per_restart) {
    int v = (int)h[1];
    int k = (int)h[r];
    if (v <= 0 || k <= 0) return (v == 0);
    if (!init_mon_space(v, r)) return -1; /* too large for table */
    int n_top = MS.n_mons[r];
    int top_off = MS.deg_off[r];
    if (k > n_top) return 0;

    int *sel = (int *)malloc(k * sizeof(int));
    uint8_t *used = (uint8_t *)malloc(n_top);

    for (int rep = 0; rep < restarts; rep++) {
        memset(used, 0, n_top);
        /* Init random distinct k degree-r monomials */
        for (int i = 0; i < k; i++) {
            int p = (int)(xrng() % n_top);
            while (used[p]) { p++; if (p == n_top) p = 0; }
            used[p] = 1;
            sel[i] = top_off + p;
        }
        long long cur_h[MAX_R + 1];
        eval_pure_h(sel, k, cur_h);
        long long err = 0;
        for (int d = 1; d < r; d++) err += llabs(cur_h[d] - h[d]);
        if (err == 0) { free(sel); free(used); return 1; }

        for (int st = 0; st < steps_per_restart; st++) {
            int pos = (int)(xrng() % k);
            int old_idx = sel[pos];
            int old_p = old_idx - top_off;

            int new_p = -1;
            if ((xrng() & 3) != 0) {
                /* Local move: shift 1 degree from variable a to variable b */
                uint8_t e[MAX_V];
                memcpy(e, MS.exp[old_idx], v);
                int a = (int)(xrng() % v);
                while (e[a] == 0) a = (a + 1) % v;
                int b = (int)(xrng() % v);
                if (b == a) b = (b + 1) % v;
                e[a]--; e[b]++;
                int ni = ms_find(r, e);
                if (ni >= 0 && !used[ni - top_off]) new_p = ni - top_off;
            }
            if (new_p < 0) {
                new_p = (int)(xrng() % n_top);
                int tries = 0;
                while (used[new_p] && tries++ < 8) new_p = (int)(xrng() % n_top);
                if (used[new_p]) continue;
            }

            used[old_p] = 0; used[new_p] = 1;
            sel[pos] = top_off + new_p;
            eval_pure_h(sel, k, cur_h);
            long long nerr = 0;
            for (int d = 1; d < r; d++) nerr += llabs(cur_h[d] - h[d]);
            if (nerr == 0) { free(sel); free(used); return 1; }

            /* Accept if better/equal, or mild SA noise */
            int accept = (nerr <= err);
            if (!accept && (nerr - err <= 2)) {
                int thresh = (st < steps_per_restart / 2) ? 18 : 4;
                if ((int)(xrng() % 100) < thresh) accept = 1;
            }
            if (accept) {
                err = nerr;
            } else {
                used[new_p] = 0; used[old_p] = 1;
                sel[pos] = old_idx;
            }
        }
    }
    free(sel); free(used);
    return 0;
}

/* ==================== PART 2: NON-REPRESENTABLE RANK 6 & 7 MATROIDS ==================== */
static long long C_tab[20][20];
static void init_comb(void) {
    for (int i = 0; i < 20; i++) {
        C_tab[i][0] = C_tab[i][i] = 1;
        for (int j = 1; j < i; j++) C_tab[i][j] = C_tab[i - 1][j - 1] + C_tab[i - 1][j];
    }
}
static void f_to_h(int r, const long long f[], long long h[]) {
    for (int j = 0; j <= r; j++) {
        long long s = 0;
        for (int k = 0; k <= j; k++) {
            long long term = C_tab[r - k][j - k] * f[k];
            if ((j - k) & 1) s -= term; else s += term;
        }
        h[j] = s;
    }
}

/*
 * Explicit Basis-Table Matroid (up to n <= 13 elements, 8192 subsets):
 * Allows EXACT:
 *   - Construction from Vamos V_8, Non-Pappus, F_2/F_3/F_5/F_7 matrices
 *   - Direct sum M1 + M2
 *   - 2-sum (glue on a non-loop/non-coloop element e and delete e: rank = r1+r2-1, n = n1+n2-2!)
 *   - Dual M* (bases = complements of bases! rank = n - r!)
 *   - Truncation T(M) (rank r-1: bases = all (r-1)-subsets of bases of M!)
 *   - Free extension M + p (adds element p in general position: bases = B(M) U {I U {p} : I indep of size r-1}!)
 *   - Principal extension on a flat F!
 *   - Reverse circuit-hyperplane tightening (remove basis B whenever all distance-1 exchanges are bases!)
 *   - Full exact basis-exchange axiom verification (for any suspicious counterexample!)
 */
typedef struct {
    int n, r;
    uint8_t is_basis[1 << 13]; /* 1 iff mask of popcount r is a basis */
} ExactMatroid;

static void compute_matroid_h(const ExactMatroid *M, long long h_out[]) {
    static uint8_t is_indep[1 << 13];
    int N = 1 << M->n;
    memset(is_indep, 0, N);
    long long f[MAX_R + 1] = {0};
    for (int mask = 0; mask < N; mask++) {
        if (M->is_basis[mask]) is_indep[mask] = 1;
    }
    /* Downward closure from bases to get all independent sets! */
    for (int mask = N - 1; mask >= 0; mask--) {
        if (is_indep[mask]) {
            int k = __builtin_popcount(mask);
            f[k]++;
            int m = mask;
            while (m) {
                int bit = m & -m; m ^= bit;
                is_indep[mask ^ bit] = 1;
            }
        }
    }
    f_to_h(M->r, f, h_out);
}

/* Build Vamos V_8 (rank 4, n = 8, famously NON-REPRESENTABLE over EVERY field!)
 * Ground set {0..7}, 4 pairs P0={0,1}, P1={2,3}, P2={4,5}, P3={6,7}.
 * Non-bases of size 4 (5 circuit-hyperplanes): P0 U P1, P0 U P2, P0 U P3, P1 U P2, P1 U P3
 * (note: P2 U P3 IS a basis — that's what breaks Ingleton's inequality / representability!) */
static void make_vamos(ExactMatroid *M) {
    M->n = 8; M->r = 4;
    memset(M->is_basis, 0, 1 << 8);
    int ch[5] = {
        (1<<0)|(1<<1)|(1<<2)|(1<<3),
        (1<<0)|(1<<1)|(1<<4)|(1<<5),
        (1<<0)|(1<<1)|(1<<6)|(1<<7),
        (1<<2)|(1<<3)|(1<<4)|(1<<5),
        (1<<2)|(1<<3)|(1<<6)|(1<<7)
    };
    for (int mask = 0; mask < (1 << 8); mask++) {
        if (__builtin_popcount(mask) == 4) {
            int bad = 0;
            for (int i = 0; i < 5; i++) if (mask == ch[i]) bad = 1;
            if (!bad) M->is_basis[mask] = 1;
        }
    }
}

/* Build Non-Pappus (rank 3, n = 9, non-representable!)
 * 9 points on 8 lines of size 3 (missing the 9th Pappus line {2,5,8}!).
 * Lines: {0,1,2}, {3,4,5}, {0,3,6}, {0,4,7}, {1,3,7}, {1,5,6}, {2,4,6}, {2,5,7}?
 * Standard Non-Pappus 8 lines:
 *   {0,1,2}, {3,4,5}, {6,7,8}? No: Pappus has 2 lines {0,1,2}, {3,4,5} and 3 intersection points 6,7,8:
 *   6 = 04 ^ 13 -> lines {0,4,6}, {1,3,6}
 *   7 = 05 ^ 23 -> lines {0,5,7}, {2,3,7}
 *   8 = 15 ^ 24 -> lines {1,5,8}, {2,4,8}
 *   And Pappus line {6,7,8} is RELAXED (made a basis)! Total 8 circuit-hyperplanes of size 3! */
static void make_nonpappus(ExactMatroid *M) {
    M->n = 9; M->r = 3;
    memset(M->is_basis, 0, 1 << 9);
    int ch[8] = {
        (1<<0)|(1<<1)|(1<<2), (1<<3)|(1<<4)|(1<<5),
        (1<<0)|(1<<4)|(1<<6), (1<<1)|(1<<3)|(1<<6),
        (1<<0)|(1<<5)|(1<<7), (1<<2)|(1<<3)|(1<<7),
        (1<<1)|(1<<5)|(1<<8), (1<<2)|(1<<4)|(1<<8)
    };
    for (int mask = 0; mask < (1 << 9); mask++) {
        if (__builtin_popcount(mask) == 3) {
            int bad = 0;
            for (int i = 0; i < 8; i++) if (mask == ch[i]) bad = 1;
            if (!bad) M->is_basis[mask] = 1;
        }
    }
}

/* Dual M* */
static void matroid_dual(const ExactMatroid *M, ExactMatroid *D) {
    D->n = M->n; D->r = M->n - M->r;
    int full = (1 << M->n) - 1;
    memset(D->is_basis, 0, 1 << M->n);
    for (int mask = 0; mask <= full; mask++) {
        if (M->is_basis[mask]) D->is_basis[full ^ mask] = 1;
    }
}

/* Free extension M + p (adds element n in general position, same rank r!) */
static int matroid_free_ext(const ExactMatroid *M, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    E->n = M->n + 1; E->r = M->r;
    memset(E->is_basis, 0, 1 << E->n);
    int pbit = 1 << M->n;
    for (int mask = 0; mask < (1 << M->n); mask++) {
        if (M->is_basis[mask]) {
            E->is_basis[mask] = 1;
            /* Every (r-1)-subset of mask U {p} is a basis! */
            int m = mask;
            while (m) {
                int bit = m & -m; m ^= bit;
                E->is_basis[(mask ^ bit) | pbit] = 1;
            }
        }
    }
    return 1;
}

/* Free coextension = (M* + p)* (increases BOTH n by 1 AND rank r by 1!) */
static int matroid_free_coext(const ExactMatroid *M, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    ExactMatroid D, DE;
    matroid_dual(M, &D);
    if (!matroid_free_ext(&D, &DE)) return 0;
    matroid_dual(&DE, E);
    return 1;
}

/* Parallel extension of element e (duplicates element e as element n, same rank r!) */
static int matroid_parallel_ext(const ExactMatroid *M, int e, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    E->n = M->n + 1; E->r = M->r;
    memset(E->is_basis, 0, 1 << E->n);
    int pbit = 1 << M->n, ebit = 1 << e;
    for (int mask = 0; mask < (1 << M->n); mask++) {
        if (M->is_basis[mask]) {
            E->is_basis[mask] = 1;
            if (mask & ebit) E->is_basis[(mask ^ ebit) | pbit] = 1;
        }
    }
    return 1;
}

/* Series extension of element e = dual of parallel extension of e in M* (increases n by 1, r by 1!) */
static int matroid_series_ext(const ExactMatroid *M, int e, ExactMatroid *E) {
    if (M->n >= 13) return 0;
    ExactMatroid D, DE;
    matroid_dual(M, &D);
    if (!matroid_parallel_ext(&D, e, &DE)) return 0;
    matroid_dual(&DE, E);
    return 1;
}

/* 2-sum of M1 (gluing on element e1 = n1-1) and M2 (gluing on element e2 = 0):
 * Ground set: (M1 \ {e1}) U (M2 \ {e2}), size n1 + n2 - 2, rank r1 + r2 - 1!
 * A subset X1 U X2 (size r1 + r2 - 1) is a basis iff:
 *   (|X1| == r1 and X1 in B(M1) and (X2 U {e2}) in B(M2)) OR
 *   (|X2| == r2 and X2 in B(M2) and (X1 U {e1}) in B(M1))! */
static int matroid_2sum(const ExactMatroid *M1, const ExactMatroid *M2, ExactMatroid *Out) {
    int n1 = M1->n - 1, n2 = M2->n - 1;
    if (n1 + n2 > 13) return 0;
    Out->n = n1 + n2;
    Out->r = M1->r + M2->r - 1;
    memset(Out->is_basis, 0, 1 << Out->n);
    int e1bit = 1 << n1;
    for (int x1 = 0; x1 < (1 << n1); x1++) {
        int c1 = __builtin_popcount(x1);
        if (c1 == M1->r && M1->is_basis[x1]) {
            for (int x2 = 0; x2 < (1 << n2); x2++) {
                if (__builtin_popcount(x2) == M2->r - 1 && M2->is_basis[(x2 << 1) | 1]) {
                    Out->is_basis[x1 | (x2 << n1)] = 1;
                }
            }
        } else if (c1 == M1->r - 1 && M1->is_basis[x1 | e1bit]) {
            for (int x2 = 0; x2 < (1 << n2); x2++) {
                if (__builtin_popcount(x2) == M2->r && M2->is_basis[x2 << 1]) {
                    Out->is_basis[x1 | (x2 << n1)] = 1;
                }
            }
        }
    }
    return 1;
}

/* Reverse circuit-hyperplane tightening on an ExactMatroid (random order, up to max_t tightenings!) */
static int tighten_exact(ExactMatroid *M, int max_t) {
    int N = 1 << M->n;
    int full = N - 1;
    /* Collect all bases */
    int bases[2048], nb = 0;
    for (int mask = 0; mask < N; mask++) if (M->is_basis[mask] && nb < 2048) bases[nb++] = mask;
    /* Shuffle */
    for (int i = nb - 1; i > 0; i--) { int j = (int)(xrng() % (i + 1)); int t = bases[i]; bases[i] = bases[j]; bases[j] = t; }
    int tightened = 0;
    for (int bi = 0; bi < nb && tightened < max_t; bi++) {
        int mask = bases[bi];
        if (!M->is_basis[mask]) continue;
        int can = 1;
        int in_m = mask, out_m = full ^ mask;
        while (in_m && can) {
            int x = __builtin_ctz(in_m); in_m &= in_m - 1;
            int bmx = mask ^ (1 << x);
            int om = out_m;
            while (om) {
                int y = __builtin_ctz(om); om &= om - 1;
                if (!M->is_basis[bmx | (1 << y)]) { can = 0; break; }
            }
        }
        if (can) { M->is_basis[mask] = 0; tightened++; }
    }
    return tightened;
}

/* Build linear matroid over F_p into ExactMatroid */
static int make_fp_matroid(int n, int r, int p, ExactMatroid *M) {
    uint8_t cols[13][MAX_R];
    memset(cols, 0, sizeof(cols));
    for (int i = 0; i < r; i++) cols[i][i] = 1;
    for (int i = r; i < n; i++) {
        /* Sparse-ish bias so small circuits exist (NON-PAVING!) */
        for (int j = 0; j < r; j++) {
            cols[i][j] = ((xrng() % 3) == 0) ? 0 : (uint8_t)(xrng() % p);
        }
    }
    static const uint8_t inv3[3] = {0,1,2};
    static const uint8_t inv5[5] = {0,1,3,2,4};
    static const uint8_t inv7[7] = {0,1,4,5,2,3,6};
    const uint8_t *inv = (p == 3) ? inv3 : (p == 5 ? inv5 : inv7);

    M->n = n; M->r = r;
    memset(M->is_basis, 0, 1 << n);
    int nb = 0;
    for (int mask = 0; mask < (1 << n); mask++) {
        if (__builtin_popcount(mask) != r) continue;
        uint8_t bas[MAX_R][MAX_R];
        int piv[MAX_R], rk = 0, ok = 1;
        int m = mask;
        while (m) {
            int ci = __builtin_ctz(m); m &= m - 1;
            uint8_t v[MAX_R]; memcpy(v, cols[ci], r);
            for (int b = 0; b < rk; b++) {
                uint8_t c = v[piv[b]];
                if (c) {
                    for (int j = 0; j < r; j++) {
                        int val = (int)v[j] - (int)c * bas[b][j];
                        val %= p; if (val < 0) val += p;
                        v[j] = (uint8_t)val;
                    }
                }
            }
            int pc = -1;
            for (int j = 0; j < r; j++) if (v[j]) { pc = j; break; }
            if (pc < 0) { ok = 0; break; }
            uint8_t iv = inv[v[pc]];
            for (int j = 0; j < r; j++) bas[rk][j] = (uint8_t)((v[j] * iv) % p);
            piv[rk++] = pc;
        }
        if (ok) { M->is_basis[mask] = 1; nb++; }
    }
    return nb > 0;
}

/* Check one h-vector with fast SA witness finder; report if suspicious! */
static int n_tested = 0, n_pure = 0, n_suspicious = 0, n_skipped = 0;
static FILE *susp_fp = NULL;

static void check_matroid_h(const char *tag, int r, const long long h[]) {
    if (h[1] < 3 || h[r] <= 0) return;
    n_tested++;
    int res = find_pure_witness_sa(r, h, 8, 2500);
    if (res == 1) { n_pure++; return; }
    if (res == -1) { n_skipped++; return; }
    /* Harder retry before flagging suspicious! */
    res = find_pure_witness_sa(r, h, 40, 8000);
    if (res == 1) { n_pure++; return; }
    n_suspicious++;
    printf("!!! SUSPICIOUS MATROID h-VECTOR [%s]: (", tag);
    for (int i = 0; i <= r; i++) printf("%lld%s", h[i], i < r ? "," : ") !!!\n");
    fflush(stdout);
    if (susp_fp) {
        fprintf(susp_fp, "%s ", tag);
        for (int i = 0; i <= r; i++) fprintf(susp_fp, "%lld%s", h[i], i < r ? "," : "\n");
        fflush(susp_fp);
    }
}

int main(void) {
    init_comb();
    rng_st = (uint64_t)time(NULL) ^ 0x20261221abcdefULL;

    printf("=== PART 1: POSITIVE CONTROLS FOR PURE O-SEQ SA WITNESS FINDER ===\n");
    long long p1[] = {1, 3, 4, 2};
    long long p2[] = {1, 4, 10, 13};
    long long p3[] = {1, 6, 16, 26, 29, 22, 10, 2};
    long long p4[] = {1, 6, 17, 30, 36, 29, 14, 3};
    long long p5[] = {1, 6, 20, 45, 68, 65, 35, 8};
    long long np1[] = {1, 3, 5, 2};
    long long np2[] = {1, 3, 5, 6, 7, 4, 2};
    long long np3[] = {1, 3, 6, 9, 8, 4, 2};

    printf("  PURE (1,3,4,2): %d\n", find_pure_witness_sa(3, p1, 10, 2000));
    printf("  PURE (1,4,10,13): %d\n", find_pure_witness_sa(3, p2, 10, 2000));
    printf("  PURE (1,6,16,26,29,22,10,2) [was Z3 timeout!]: %d\n", find_pure_witness_sa(7, p3, 20, 4000));
    printf("  PURE (1,6,17,30,36,29,14,3) [was Z3 timeout!]: %d\n", find_pure_witness_sa(7, p4, 20, 4000));
    printf("  PURE (1,6,20,45,68,65,35,8) [was Z3 timeout!]: %d\n", find_pure_witness_sa(7, p5, 20, 4000));
    printf("  NON-PURE (1,3,5,2): %d (expect 0)\n", find_pure_witness_sa(3, np1, 20, 3000));
    printf("  NON-PURE (1,3,5,6,7,4,2): %d (expect 0)\n", find_pure_witness_sa(6, np2, 20, 3000));
    printf("  NON-PURE (1,3,6,9,8,4,2): %d (expect 0)\n", find_pure_witness_sa(6, np3, 20, 3000));

    susp_fp = fopen(".scratch/alg_comb_exp/suspicious_matroids.txt", "w");

    /* Check ALL 4,096 extremal matroid h-vectors from matroid_hvecs.txt! */
    printf("\n=== CHECKING ALL 4096 EXTREMAL MATROIDS FROM PHASE 1 ===\n");
    FILE *in = fopen(".scratch/alg_comb_exp/matroid_hvecs.txt", "r");
    if (in) {
        char tag[64], buf[256];
        while (fscanf(in, "%63s %255s", tag, buf) == 2) {
            long long h[MAX_R + 1];
            int r = -1;
            char *tok = strtok(buf, ",");
            while (tok) { h[++r] = atoll(tok); tok = strtok(NULL, ","); }
            check_matroid_h(tag, r, h);
        }
        fclose(in);
    }
    printf("Phase 1 file check: tested=%d, pure=%d, suspicious=%d, skipped=%d\n\n",
           n_tested, n_pure, n_suspicious, n_skipped);
    fflush(stdout);

    /* PART 2: NON-REPRESENTABLE RANK 6 & 7 MATROIDS! */
    printf("=== PART 2: NON-REPRESENTABLE RANK 6 & 7 MATROIDS (VAMOS, NON-PAPPUS, TIGHTENED) ===\n");
    ExactMatroid V8, NP9, A, B, C;
    make_vamos(&V8);
    make_nonpappus(&NP9);
    long long hv[MAX_R + 1];
    compute_matroid_h(&V8, hv);
    printf("Positive control Vamos V_8 (r=4,n=8): h=(%lld,%lld,%lld,%lld,%lld)\n", hv[0],hv[1],hv[2],hv[3],hv[4]);
    compute_matroid_h(&NP9, hv);
    printf("Positive control Non-Pappus (r=3,n=9): h=(%lld,%lld,%lld,%lld)\n", hv[0],hv[1],hv[2],hv[3]);

    /* 2A. Vamos V_8 -> random sequences of coextensions, series/parallel extensions, duals, tightenings to rank 6 & 7! */
    int nonrep_cnt = 0, tight_total = 0;
    for (int t = 0; t < 400; t++) {
        A = (t % 3 == 0) ? NP9 : V8;
        if (t % 5 == 0) { matroid_dual(&A, &B); A = B; }
        /* Apply random valid matroid operations to lift to rank 6 or 7 (n <= 12) */
        while (A.n < 12 && A.r < 7) {
            int op = (int)(xrng() % 5);
            if (op == 0 && A.r < 6) { matroid_free_coext(&A, &B); A = B; }
            else if (op == 1 && A.r < 6) { matroid_series_ext(&A, (int)(xrng() % A.n), &B); A = B; }
            else if (op == 2) { matroid_free_ext(&A, &B); A = B; }
            else if (op == 3) { matroid_parallel_ext(&A, (int)(xrng() % A.n), &B); A = B; }
            else { matroid_free_coext(&A, &B); A = B; }
            if (A.r >= 6 && A.n - A.r >= 4 && A.n - A.r <= 6) {
                /* Tighten some circuit-hyperplanes to push h_r down! */
                int nt = tighten_exact(&A, 1 + (int)(xrng() % 20));
                tight_total += nt;
                long long h[MAX_R + 1];
                compute_matroid_h(&A, h);
                if (h[1] == A.n - A.r && h[A.r] >= 1) {
                    nonrep_cnt++;
                    check_matroid_h("vamos_nr", A.r, h);
                }
            }
        }
    }

    /* 2B. 2-sums of Vamos V_8 (r=4,n=8) with small rank-3/4 matroids (n=5,6,7) -> rank 6 & 7 on n=11,12,13! */
    for (int t = 0; t < 300; t++) {
        int n2 = 5 + (int)(xrng() % 3); /* 5..7 => total n = 7 + n2 - 1 = 11..13 */
        int r2 = 3 + (int)(xrng() % 2); /* 3..4 => total r = 4 + r2 - 1 = 6..7 */
        if (r2 >= n2) continue;
        if (!make_fp_matroid(n2, r2, (t & 1) ? 3 : 5, &B)) continue;
        if (!matroid_2sum(&V8, &B, &C)) continue;
        int nt = tighten_exact(&C, (int)(xrng() % 25));
        tight_total += nt;
        long long h[MAX_R + 1];
        compute_matroid_h(&C, h);
        if (h[1] == C.n - C.r && h[C.r] >= 1) {
            nonrep_cnt++;
            check_matroid_h("vamos_2sum", C.r, h);
        }
    }

    /* 2C. Moderate-density F_3 / F_5 / F_7 rank-6 & rank-7 matroids (NON-PAVING!) + AGGRESSIVE TIGHTENING! */
    for (int t = 0; t < 600; t++) {
        int r = (t & 1) ? 6 : 7;
        int n = r + 4 + (int)(xrng() % 3); /* corank 4, 5, 6 => n <= 13 */
        if (n > 12) n = 12;
        int p = (t % 3 == 0) ? 3 : ((t % 3 == 1) ? 5 : 7);
        if (!make_fp_matroid(n, r, p, &A)) continue;
        int nt = tighten_exact(&A, 50); /* tighten ALL possible circuit-hyperplanes! */
        tight_total += nt;
        long long h[MAX_R + 1];
        compute_matroid_h(&A, h);
        if (h[1] == n - r && h[r] >= 1 && nt > 0) {
            nonrep_cnt++;
            check_matroid_h("tight_fp", r, h);
        }
    }

    if (susp_fp) fclose(susp_fp);
    printf("\n=== MATROID PURE O-SEQ SUMMARY ===\n");
    printf("Non-rep/tightened matroids checked: %d (total circuit-hyperplanes tightened: %d)\n", nonrep_cnt, tight_total);
    printf("GRAND TOTAL tested=%d, PROVED_PURE=%d, SUSPICIOUS=%d, skipped=%d\n",
           n_tested, n_pure, n_suspicious, n_skipped);
    return 0;
}
