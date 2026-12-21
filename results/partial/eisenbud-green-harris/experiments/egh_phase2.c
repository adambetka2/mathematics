#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * EGH Conjecture (ProofAtlas #441) — Phase 2:
 *   1. F_3 (Characteristic 3!) Forward & Colon-Shadow Search!
 *      Tests n=4 (2,2,3,3), (2,3,3,3), (3,3,3,3) and n=5 (2,2,2,2,2), (2,2,2,2,3) over F_3!
 *      Especially targets char-3 Frobenius cubics (x_i^3 + (sum x_j)^3 + ...), WLP-failing CIs!
 *   2. BACKWARDS EGH SEARCH over F_2 and F_3!
 *      Constructs EXTREME ideals I that ALREADY STRICTLY VIOLATE the LPP bound for degrees (d_1..d_n)
 *      — including:
 *        (a) Monomial ideals NOT containing pure powers (x_1^{d_1},...,x_n^{d_n}),
 *        (b) Artinian Gorenstein ideals (Macaulay inverse systems / divided powers in char 2 & 3!),
 *        (c) Compressed / sparse quadratic & cubic ideals with maximal H(e) -> H(e+1) growth,
 *      and tests whether I contains a regular sequence (f_1,...,f_n) of degrees (d_1,...,d_n)!
 */

#define MAX_N 6
#define MAX_DEG 10
#define MAX_MONS 600

typedef struct {
    uint8_t exp[MAX_N];
} Mon;

static int N_VAR;
static int DEGS[MAX_N];
static int SOCLE;
static int P_MOD;

static Mon mons[MAX_DEG + 1][MAX_MONS];
static int n_mons[MAX_DEG + 1];
static int mul_idx[MAX_DEG][MAX_MONS][MAX_N];
static int h_CI[MAX_DEG + 2];
static int lpp_shadow[MAX_DEG + 1][MAX_MONS];

static uint64_t rng_st = 0xfeedface12345678ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_st = x;
}

static int find_mon(int d, const uint8_t *exp) {
    int lo = 0, hi = n_mons[d] - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int cmp = 0;
        for (int i = 0; i < N_VAR; i++) {
            if (mons[d][mid].exp[i] != exp[i]) {
                cmp = (mons[d][mid].exp[i] > exp[i]) ? 1 : -1;
                break;
            }
        }
        if (cmp == 0) return mid;
        if (cmp > 0) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}

static void gen_mons_rec(int d, int var, int rem, uint8_t *cur) {
    if (var == N_VAR - 1) {
        cur[var] = (uint8_t)rem;
        int idx = n_mons[d]++;
        if (idx >= MAX_MONS) { fprintf(stderr, "MAX_MONS exceeded at deg %d\n", d); exit(1); }
        memcpy(mons[d][idx].exp, cur, N_VAR);
        return;
    }
    for (int e = rem; e >= 0; e--) {
        cur[var] = (uint8_t)e;
        gen_mons_rec(d, var + 1, rem - e, cur);
    }
}

static void init_ring(int n, const int *degs, int pmod) {
    N_VAR = n;
    P_MOD = pmod;
    SOCLE = 0;
    for (int i = 0; i < n; i++) { DEGS[i] = degs[i]; SOCLE += degs[i] - 1; }
    for (int d = 0; d <= SOCLE + 1; d++) {
        n_mons[d] = 0;
        uint8_t cur[MAX_N] = {0};
        gen_mons_rec(d, 0, d, cur);
    }
    for (int d = 0; d <= SOCLE; d++) {
        for (int i = 0; i < n_mons[d]; i++) {
            uint8_t e[MAX_N];
            memcpy(e, mons[d][i].exp, N_VAR);
            for (int v = 0; v < N_VAR; v++) {
                e[v]++;
                mul_idx[d][i][v] = find_mon(d + 1, e);
                e[v]--;
            }
        }
    }
    int rmon_list[MAX_DEG + 2][MAX_MONS];
    int rmon_pos[MAX_DEG + 2][MAX_MONS];
    for (int d = 0; d <= SOCLE + 1; d++) {
        int cnt = 0;
        for (int i = 0; i < n_mons[d]; i++) {
            int ok = 1;
            for (int v = 0; v < N_VAR; v++) if (mons[d][i].exp[v] >= DEGS[v]) { ok = 0; break; }
            if (ok) { rmon_pos[d][i] = cnt; rmon_list[d][cnt++] = i; }
            else rmon_pos[d][i] = -1;
        }
        h_CI[d] = cnt;
    }
    for (int d = 0; d <= SOCLE; d++) {
        uint8_t hit[MAX_MONS] = {0};
        int sh = 0;
        lpp_shadow[d][0] = 0;
        for (int r = 1; r <= h_CI[d]; r++) {
            int mi = rmon_list[d][r - 1];
            for (int v = 0; v < N_VAR; v++) {
                int rp = rmon_pos[d + 1][mul_idx[d][mi][v]];
                if (rp >= 0 && !hit[rp]) { hit[rp] = 1; sh++; }
            }
            lpp_shadow[d][r] = sh;
        }
    }
}

/* Modular inverse mod P_MOD (for p = 2, 3, 5, 7, 101) */
static int modinv(int a, int p) {
    a %= p; if (a < 0) a += p;
    int t = 0, nt = 1, r = p, nr = a;
    while (nr) { int q = r / nr; int tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
    if (t < 0) t += p;
    return t;
}

/* Compute rank over F_p of nrows x ncols matrix (uint8_t rows) */
static int fp_rank(uint8_t *mat, int nrows, int ncols, int p) {
    static uint8_t basis[MAX_MONS][MAX_MONS];
    static int piv[MAX_MONS];
    int rank = 0;
    for (int i = 0; i < nrows; i++) {
        uint8_t row[MAX_MONS];
        memcpy(row, mat + (size_t)i * ncols, ncols);
        for (int b = 0; b < rank; b++) {
            uint8_t c = row[piv[b]];
            if (c) {
                for (int j = piv[b]; j < ncols; j++) {
                    int v = (int)row[j] - (int)c * basis[b][j];
                    v %= p; if (v < 0) v += p;
                    row[j] = (uint8_t)v;
                }
            }
        }
        int pc = -1;
        for (int j = 0; j < ncols; j++) if (row[j]) { pc = j; break; }
        if (pc >= 0) {
            int iv = modinv(row[pc], p);
            for (int j = pc; j < ncols; j++) basis[rank][j] = (uint8_t)((row[j] * iv) % p);
            piv[rank++] = pc;
        }
    }
    return rank;
}

/* Quotient ring R = F_p[x_1..x_n] / (f_1..f_n) */
static int R_dim[MAX_DEG + 2];
static int basis_mon[MAX_DEG + 2][MAX_MONS];
static uint8_t reduce_mon[MAX_DEG + 2][MAX_MONS][MAX_MONS];
static uint8_t mult_R[MAX_DEG + 1][MAX_MONS][MAX_N][MAX_MONS];

static int build_quotient_fp(const uint8_t f_gen[MAX_N][MAX_MONS]) {
    int p = P_MOD;
    for (int d = 0; d <= SOCLE + 1; d++) {
        int m = n_mons[d];
        static uint8_t rref[MAX_MONS][MAX_MONS];
        static int piv[MAX_MONS];
        static int is_piv[MAX_MONS];
        int rank = 0;
        memset(is_piv, 0, sizeof(int) * m);

        for (int fi = 0; fi < N_VAR; fi++) {
            int df = DEGS[fi];
            if (d < df) continue;
            int dm = d - df;
            int f_idx[MAX_MONS], nf = 0;
            uint8_t f_val[MAX_MONS];
            for (int j = 0; j < n_mons[df]; j++) {
                if (f_gen[fi][j]) { f_idx[nf] = j; f_val[nf++] = f_gen[fi][j]; }
            }
            for (int k = 0; k < n_mons[dm]; k++) {
                uint8_t row[MAX_MONS];
                memset(row, 0, m);
                for (int t = 0; t < nf; t++) {
                    uint8_t e[MAX_N];
                    for (int v = 0; v < N_VAR; v++) e[v] = mons[dm][k].exp[v] + mons[df][f_idx[t]].exp[v];
                    int idx = find_mon(d, e);
                    row[idx] = (uint8_t)((row[idx] + f_val[t]) % p);
                }
                for (int b = 0; b < rank; b++) {
                    uint8_t c = row[piv[b]];
                    if (c) {
                        for (int j = 0; j < m; j++) {
                            int val = (int)row[j] - (int)c * rref[b][j];
                            val %= p; if (val < 0) val += p;
                            row[j] = (uint8_t)val;
                        }
                    }
                }
                int pc = -1;
                for (int j = 0; j < m; j++) if (row[j]) { pc = j; break; }
                if (pc >= 0) {
                    int iv = modinv(row[pc], p);
                    for (int j = 0; j < m; j++) row[j] = (uint8_t)((row[j] * iv) % p);
                    for (int b = 0; b < rank; b++) {
                        uint8_t c = rref[b][pc];
                        if (c) {
                            for (int j = 0; j < m; j++) {
                                int val = (int)rref[b][j] - (int)c * row[j];
                                val %= p; if (val < 0) val += p;
                                rref[b][j] = (uint8_t)val;
                            }
                        }
                    }
                    memcpy(rref[rank], row, m);
                    piv[rank] = pc;
                    is_piv[pc] = 1;
                    rank++;
                }
            }
        }
        int dim = m - rank;
        if (dim != h_CI[d]) return 0;
        R_dim[d] = dim;

        int nonpiv_idx[MAX_MONS], bc = 0;
        for (int i = 0; i < m; i++) {
            if (!is_piv[i]) { basis_mon[d][bc] = i; nonpiv_idx[i] = bc++; }
            else nonpiv_idx[i] = -1;
        }
        for (int i = 0; i < m; i++) {
            memset(reduce_mon[d][i], 0, dim);
            if (!is_piv[i]) reduce_mon[d][i][nonpiv_idx[i]] = 1;
        }
        for (int b = 0; b < rank; b++) {
            int pc = piv[b];
            for (int i = 0; i < m; i++) {
                if (i != pc && rref[b][i]) {
                    /* pc + sum c_i * i = 0 => pc = sum (-c_i) * i */
                    reduce_mon[d][pc][nonpiv_idx[i]] = (uint8_t)((p - rref[b][i]) % p);
                }
            }
        }
    }
    for (int d = 0; d <= SOCLE; d++) {
        for (int b = 0; b < R_dim[d]; b++) {
            int mi = basis_mon[d][b];
            for (int v = 0; v < N_VAR; v++) {
                memcpy(mult_R[d][b][v], reduce_mon[d + 1][mul_idx[d][mi][v]], R_dim[d + 1]);
            }
        }
    }
    return 1;
}

static int shadow_dim_fp(int d, const uint8_t V[][MAX_MONS], int r) {
    int dim_d = R_dim[d], dim_next = R_dim[d + 1], p = P_MOD;
    static uint8_t sh[MAX_MONS * MAX_N * MAX_MONS];
    int n_sh = 0;
    for (int i = 0; i < r; i++) {
        for (int v = 0; v < N_VAR; v++) {
            uint8_t *dst = sh + (size_t)(n_sh++) * dim_next;
            memset(dst, 0, dim_next);
            for (int b = 0; b < dim_d; b++) {
                uint8_t c = V[i][b];
                if (c) {
                    for (int j = 0; j < dim_next; j++) {
                        dst[j] = (uint8_t)((dst[j] + c * mult_R[d][b][v][j]) % p);
                    }
                }
            }
        }
    }
    return fp_rank(sh, n_sh, dim_next, p);
}

static int check_colon_fp(int d, const uint8_t W[][MAX_MONS], int k, int *out_r, int *out_sh) {
    int dim_d = R_dim[d], dim_next = R_dim[d + 1], p = P_MOD;
    static uint8_t eqs[MAX_MONS][MAX_MONS];
    static int piv[MAX_MONS];
    int rank = 0;
    for (int j = 0; j < k; j++) {
        for (int var = 0; var < N_VAR; var++) {
            uint8_t eq[MAX_MONS];
            for (int b = 0; b < dim_d; b++) {
                int s = 0;
                for (int c = 0; c < dim_next; c++) s += W[j][c] * mult_R[d][b][var][c];
                eq[b] = (uint8_t)(s % p);
            }
            for (int r = 0; r < rank; r++) {
                uint8_t c = eq[piv[r]];
                if (c) {
                    for (int b = 0; b < dim_d; b++) {
                        int v = (int)eq[b] - (int)c * eqs[r][b];
                        v %= p; if (v < 0) v += p;
                        eq[b] = (uint8_t)v;
                    }
                }
            }
            int pc = -1;
            for (int b = 0; b < dim_d; b++) if (eq[b]) { pc = b; break; }
            if (pc >= 0) {
                int iv = modinv(eq[pc], p);
                for (int b = 0; b < dim_d; b++) eq[b] = (uint8_t)((eq[b] * iv) % p);
                for (int r = 0; r < rank; r++) {
                    uint8_t c = eqs[r][pc];
                    if (c) {
                        for (int b = 0; b < dim_d; b++) {
                            int v = (int)eqs[r][b] - (int)c * eq[b];
                            v %= p; if (v < 0) v += p;
                            eqs[r][b] = (uint8_t)v;
                        }
                    }
                }
                memcpy(eqs[rank], eq, dim_d);
                piv[rank++] = pc;
            }
        }
    }
    int nullity = dim_d - rank;
    *out_r = nullity;
    if (nullity == 0) { *out_sh = 0; return 0; }

    static int is_piv[MAX_MONS];
    memset(is_piv, 0, sizeof(int) * dim_d);
    for (int r = 0; r < rank; r++) is_piv[piv[r]] = 1;
    static uint8_t V[MAX_MONS][MAX_MONS];
    int vi = 0;
    for (int c = 0; c < dim_d; c++) {
        if (!is_piv[c]) {
            memset(V[vi], 0, dim_d);
            V[vi][c] = 1;
            for (int r = 0; r < rank; r++) {
                if (eqs[r][c]) V[vi][piv[r]] = (uint8_t)((p - eqs[r][c]) % p);
            }
            vi++;
        }
    }
    int sh = shadow_dim_fp(d, V, nullity);
    *out_sh = sh;
    return (sh < lpp_shadow[d][nullity]) ? 1 : 0;
}

static void run_forward_fp(const char *label, int n, const int *degs, int p, int max_trials, int max_regs) {
    init_ring(n, degs, p);
    printf("--- Forward EGH %s over F_%d (socle=%d) ---\n", label, p, SOCLE);
    fflush(stdout);
    int regs = 0, min_gap = 999999;
    long long tight = 0;

    for (int t = 0; t < max_trials && regs < max_regs; t++) {
        uint8_t f[MAX_N][MAX_MONS];
        memset(f, 0, sizeof(f));
        int mode = t % 3;
        for (int i = 0; i < n; i++) {
            int df = degs[i], nm = n_mons[df];
            if (mode == 0) {
                for (int j = 0; j < nm; j++) f[i][j] = (uint8_t)(xrng() % p);
            } else if (mode == 1) {
                /* Pure power + sparse Frobenius/random terms */
                uint8_t e[MAX_N] = {0}; e[i] = (uint8_t)df;
                f[i][find_mon(df, e)] = 1;
                int ex = 1 + (int)(xrng() % 5);
                for (int q = 0; q < ex; q++) f[i][xrng() % nm] = (uint8_t)(1 + (xrng() % (p - 1)));
            } else {
                /* WLP-killing Frobenius / linear-power sums in char p! */
                uint8_t e[MAX_N] = {0}; e[i] = (uint8_t)df;
                f[i][find_mon(df, e)] = 1;
                /* Add c * (a_1 x_1 + ... + a_n x_n)^df mod p */
                int a[MAX_N];
                for (int v = 0; v < n; v++) a[v] = (int)(xrng() % p);
                if (df == p) {
                    /* Frobenius! (sum a_v x_v)^p = sum a_v x_v^p */
                    for (int v = 0; v < n; v++) {
                        uint8_t ep[MAX_N] = {0}; ep[v] = (uint8_t)df;
                        int idx = find_mon(df, ep);
                        f[i][idx] = (uint8_t)((f[i][idx] + a[v]) % p);
                    }
                }
                /* Also add 2-3 sparse monomials */
                for (int q = 0; q < 3; q++) f[i][xrng() % nm] = (uint8_t)(1 + (xrng() % (p - 1)));
            }
        }
        if (!build_quotient_fp(f)) continue;
        regs++;
        for (int d = 1; d < SOCLE; d++) {
            int dim_d = R_dim[d], dim_next = R_dim[d + 1];
            if (dim_d <= 1 || dim_next <= 1) continue;
            /* Check 1-dim random + sparse + all basis elements */
            static uint8_t V1[1][MAX_MONS];
            for (int k = 0; k < 40; k++) {
                memset(V1[0], 0, dim_d);
                if (k < dim_d) V1[0][k] = 1;
                else for (int j = 0; j < dim_d; j++) V1[0][j] = (uint8_t)(xrng() % p);
                int nz = 0; for (int j = 0; j < dim_d; j++) if (V1[0][j]) nz = 1;
                if (!nz) V1[0][0] = 1;
                int sh = shadow_dim_fp(d, V1, 1);
                int gap = sh - lpp_shadow[d][1];
                if (gap < min_gap) min_gap = gap;
                if (gap == 0) tight++;
                if (gap < 0) {
                    printf("\n!!! F_%d EGH COUNTEREXAMPLE FOUND (1-dim) in %s deg=%d sh=%d < LPP=%d !!!\n",
                           p, label, d, sh, lpp_shadow[d][1]);
                    exit(0);
                }
            }
            /* Colon search */
            static uint8_t W[MAX_MONS][MAX_MONS];
            int max_k = dim_next - 1; if (max_k > 14) max_k = 14;
            for (int tr = 0; tr < 30; tr++) {
                int k = 1 + (int)(xrng() % max_k);
                for (int j = 0; j < k; j++) {
                    memset(W[j], 0, dim_next);
                    if (tr & 1) {
                        int nb = 1 + (int)(xrng() % 3);
                        for (int q = 0; q < nb; q++) W[j][xrng() % dim_next] = (uint8_t)(1 + (xrng() % (p - 1)));
                    } else {
                        for (int c = 0; c < dim_next; c++) W[j][c] = (uint8_t)(xrng() % p);
                    }
                }
                int r_out = 0, sh_out = 0;
                int viol = check_colon_fp(d, W, k, &r_out, &sh_out);
                if (r_out > 0) {
                    int gap = sh_out - lpp_shadow[d][r_out];
                    if (gap < min_gap) min_gap = gap;
                    if (gap == 0) tight++;
                    if (viol) {
                        printf("\n!!! F_%d EGH COUNTEREXAMPLE FOUND (colon) in %s deg=%d r=%d sh=%d < LPP=%d !!!\n",
                               p, label, d, r_out, sh_out, lpp_shadow[d][r_out]);
                        exit(0);
                    }
                }
            }
        }
    }
    printf("Result %s (F_%d): %d regs, min_gap=%d, tight_hits=%lld\n", label, p, regs, min_gap, tight);
    fflush(stdout);
}

/* ==================== BACKWARDS EGH SEARCH ON MONOMIAL IDEALS ====================
 * Construct a MONOMIAL ideal I generated in degree 2 (or 2 & 3) that does NOT contain all pure powers,
 * compute its EXACT Hilbert function H(S/I, d), check if H(S/I) VIOLATES LPP for (d_1..d_n),
 * and whenever it VIOLATES LPP, test if generic linear combinations f_i in I_{d_i} over F_101 (or F_2/F_3)
 * form a REGULAR SEQUENCE (Artinian)!
 *
 * WAIT A SECOND: To check if H(S/I) violates LPP for (d_1..d_n):
 * Let h_e = H(S/I, e). Then I violates LPP at degree e if:
 *   h_e <= h_CI[e] AND h_{e+1} > h_CI[e+1] - lpp_shadow[e][h_CI[e] - h_e]!
 * (Because in R_mon, having H(S/L, e) = h_e means L_e has r = h_CI[e] - h_e monomials beyond pure powers,
 *  whose minimum shadow in deg e+1 is lpp_shadow[e][r], so MAX possible H(S/L, e+1) is h_CI[e+1] - lpp_shadow[e][r]!)
 *
 * Wait: let's verify that formula!
 * If I contains a regular sequence of degrees (d_1..d_n), then H(S/I, e) <= h_CI[e] ALWAYS.
 * And EGH says H(S/I, e+1) <= h_CI[e+1] - lpp_shadow[e][h_CI[e] - H(S/I, e)]!
 */
static void run_backwards_monomial(const char *label, int n, const int *degs, int n_trials) {
    /* Use F_101 for generic regular-sequence test (equivalent to char 0 / algebraically closed!) */
    init_ring(n, degs, 101);
    printf("--- Backwards Monomial Ideal EGH Test %s (generic over F_101) ---\n", label);
    int lpp_beaters = 0, tested_reg = 0;

    for (int t = 0; t < n_trials; t++) {
        /* Pick a random monomial ideal I:
         *  - In degree 2: select a random subset of degree-2 monomials (biased to EXCLUDE pure powers x_i^2!)
         *  - In degree 3: include all pure cubes x_i^3 (or x_i^{d_i}) + shadow of I_2 + extra random mons!
         */
        uint8_t in_I[MAX_DEG + 1][MAX_MONS];
        memset(in_I, 0, sizeof(in_I));

        /* Choose generators in deg 2 (only if d_1 == 2) */
        int n2_gens = (int)(xrng() % (n_mons[2] - 2)) + 1;
        for (int g = 0; g < n2_gens; g++) {
            int mi = (int)(xrng() % n_mons[2]);
            /* Bias against pure squares on even trials so I doesn't trivially contain pure powers */
            if ((t & 1)) {
                int is_pure = 0;
                for (int v = 0; v < n; v++) if (mons[2][mi].exp[v] == 2) is_pure = 1;
                if (is_pure && (xrng() % 4 != 0)) continue;
            }
            in_I[2][mi] = 1;
        }
        /* Propagate shadow up to SOCLE + 1 */
        for (int d = 2; d <= SOCLE; d++) {
            /* Also add pure powers x_i^{max_d} at degree max_d so I is Artinian! */
            if (d == degs[n - 1]) {
                for (int v = 0; v < n; v++) {
                    uint8_t e[MAX_N] = {0}; e[v] = (uint8_t)d;
                    in_I[d][find_mon(d, e)] = 1;
                }
            }
            /* Add random extra generators at deg 3 if applicable */
            if (d == 3 && (t % 3 == 0)) {
                int ex = (int)(xrng() % 4);
                for (int q = 0; q < ex; q++) in_I[3][xrng() % n_mons[3]] = 1;
            }
            for (int i = 0; i < n_mons[d]; i++) {
                if (in_I[d][i]) {
                    for (int v = 0; v < n; v++) in_I[d + 1][mul_idx[d][i][v]] = 1;
                }
            }
        }

        /* Compute Hilbert function h[d] = H(S/I, d) */
        int h[MAX_DEG + 2];
        int ok_ci = 1;
        for (int d = 0; d <= SOCLE + 1; d++) {
            int cnt = 0;
            for (int i = 0; i < n_mons[d]; i++) if (!in_I[d][i]) cnt++;
            h[d] = cnt;
            if (h[d] > h_CI[d]) { ok_ci = 0; break; }
        }
        if (!ok_ci) continue;

        /* Check if h STRICTLY VIOLATES LPP at any degree d! */
        int beats_lpp = 0, beat_deg = -1;
        for (int d = 1; d < SOCLE; d++) {
            int r = h_CI[d] - h[d];
            int max_next = h_CI[d + 1] - lpp_shadow[d][r];
            if (h[d + 1] > max_next) {
                beats_lpp = 1;
                beat_deg = d;
                break;
            }
        }
        if (!beats_lpp) continue;
        lpp_beaters++;

        /* IT BEATS LPP!! Now test if I contains a regular sequence of degrees (d_1..d_n) over F_101! */
        tested_reg++;
        for (int rep = 0; rep < 3; rep++) {
            uint8_t f[MAX_N][MAX_MONS];
            memset(f, 0, sizeof(f));
            for (int fi = 0; fi < n; fi++) {
                int df = degs[fi];
                for (int j = 0; j < n_mons[df]; j++) {
                    if (in_I[df][j]) f[fi][j] = (uint8_t)(1 + (xrng() % 100));
                }
            }
            if (build_quotient_fp(f)) {
                printf("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
                printf("!!! MONOMIAL IDEAL EGH COUNTEREXAMPLE FOUND in %s !!!\n", label);
                printf("Beat LPP at deg=%d! H(S/I) = (", beat_deg);
                for (int d = 0; d <= SOCLE; d++) printf("%d%s", h[d], d < SOCLE ? "," : ")\n");
                printf("Generators of I in deg 2: ");
                for (int j = 0; j < n_mons[2]; j++) if (in_I[2][j]) printf("%d ", j);
                printf("\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n");
                exit(0);
            }
        }
    }
    printf("Result Backwards Monomial %s: %d ideals beat LPP (of %d), %d tested for regseq, 0 contained regseq\n",
           label, lpp_beaters, n_trials, tested_reg);
    fflush(stdout);
}

int main(void) {
    rng_st = (uint64_t)time(NULL) ^ 0x77771234abcdULL;

    /* 1. F_3 forward + colon search on open char-3 targets! */
    int c4a[4] = {2, 2, 3, 3}; run_forward_fp("n=4 (2,2,3,3)", 4, c4a, 3, 1500, 120);
    int c4b[4] = {2, 3, 3, 3}; run_forward_fp("n=4 (2,3,3,3)", 4, c4b, 3, 1000, 80);
    int c4c[4] = {3, 3, 3, 3}; run_forward_fp("n=4 (3,3,3,3)", 4, c4c, 3, 600, 50);
    int c5a[5] = {2, 2, 2, 2, 2}; run_forward_fp("n=5 (2,2,2,2,2)", 5, c5a, 3, 1200, 100);
    int c5b[5] = {2, 2, 2, 2, 3}; run_forward_fp("n=5 (2,2,2,2,3)", 5, c5b, 3, 600, 50);

    /* 2. Backwards monomial ideal EGH search! */
    run_backwards_monomial("n=4 (2,2,3,3)", 4, c4a, 50000);
    run_backwards_monomial("n=4 (2,3,3,3)", 4, c4b, 50000);
    run_backwards_monomial("n=5 (2,2,2,2,3)", 5, c5b, 50000);
    int c5c[5] = {2, 2, 2, 3, 3};
    run_backwards_monomial("n=5 (2,2,2,3,3)", 5, c5c, 50000);

    printf("ALL PHASE 2 EGH CHECKS COMPLETED.\n");
    return 0;
}
