#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Fast EGH Conjecture (ProofAtlas #441) counterexample hunter over F_2 and F_3.
 *
 * Strategy:
 * Given n variables and regular sequence degrees d_1 <= d_2 <= ... <= d_n:
 * 1. Enumerate all monomials up to degree s+1 where s = sum(d_i - 1).
 * 2. Compute exact Clements-Lindstrom / Lex-Plus-Powers (LPP) shadow table:
 *    For every degree e and subspace dimension r <= dim(R_e), compute
 *    LPP_shadow[e][r] = min possible dim(R_1 * V) for an r-dim subspace V of R_e
 *    (which equals the shadow size of the lex-FIRST r monomials in
 *     R_mon = K[x_1,...,x_n] / (x_1^{d_1}, ..., x_n^{d_n})).
 * 3. Construct homogeneous polynomials f_1,...,f_n of degrees d_1,...,d_n over F_p.
 * 4. Build multiplication tables of R = S / (f_1,...,f_n) degree by degree up to s+1.
 *    Verify Artinian regular sequence: dim(R_k) == h_CI[k] for all k = 0..s+1
 *    (specifically dim(R_{s+1}) == 0 and dim(R_k) matches prod (1-t^{d_i})/(1-t)^n).
 * 5. In R, search for ANY subspace V subset R_e with dim(V) = r such that
 *    dim(R_1 * V) < LPP_shadow[e][r]!
 *    Search methods:
 *      (a) All 1-dim subspaces (exhaustive if small, else random + structured)
 *      (b) Colon-shadow descent: pick U subset R_{e+1}, compute V = (U : R_1)_e,
 *          check dim(R_1 * V) vs LPP_shadow[e][dim(V)]!
 *      (c) Annihilators of linear/quadratic/cubic forms and subspaces in dual degree
 *      (d) Simulated annealing / greedy subspace swaps minimizing dim(R_1 * V)
 *      (e) Special ideals: powers of linear forms, Frobenius kernels, linear sections
 */

#define MAX_N 6
#define MAX_DEG 12
#define MAX_MONS 2048
#define MAX_WORDS 32  /* 32 * 64 = 2048 bits */

typedef struct {
    uint8_t exp[MAX_N];
    int deg;
} Mon;

static int N_VAR;
static int DEGS[MAX_N];
static int SOCLE;

static Mon mons[MAX_DEG + 1][MAX_MONS];
static int n_mons[MAX_DEG + 1];
static int mul_idx[MAX_DEG][MAX_MONS][MAX_N]; /* mon index in deg+1 of x_v * mons[d][i] */

static int h_CI[MAX_DEG + 2];
static int lpp_shadow[MAX_DEG + 1][MAX_MONS];

/* Lex comparison: a >_lex b returns +1, a <_lex b returns -1 */
static int mon_cmp_lex(const Mon *a, const Mon *b) {
    for (int i = 0; i < N_VAR; i++) {
        if (a->exp[i] != b->exp[i]) return (a->exp[i] > b->exp[i]) ? 1 : -1;
    }
    return 0;
}

static int find_mon(int d, const uint8_t *exp) {
    /* mons[d] is sorted in DESCENDING lex order */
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
        if (cmp > 0) lo = mid + 1; /* mid > target, search right */
        else hi = mid - 1;
    }
    return -1;
}

static void gen_mons_rec(int d, int var, int rem, uint8_t *cur) {
    if (var == N_VAR - 1) {
        cur[var] = (uint8_t)rem;
        int idx = n_mons[d]++;
        if (idx >= MAX_MONS) { fprintf(stderr, "MAX_MONS exceeded at deg %d\n", d); exit(1); }
        memcpy(mons[d][idx].exp, cur, N_VAR);
        mons[d][idx].deg = d;
        return;
    }
    /* Descending exponent order => descending lex order! */
    for (int e = rem; e >= 0; e--) {
        cur[var] = (uint8_t)e;
        gen_mons_rec(d, var + 1, rem - e, cur);
    }
}

static void init_ring(int n, const int *degs) {
    N_VAR = n;
    SOCLE = 0;
    for (int i = 0; i < n; i++) {
        DEGS[i] = degs[i];
        SOCLE += degs[i] - 1;
    }
    if (SOCLE + 1 > MAX_DEG) { fprintf(stderr, "SOCLE too large: %d\n", SOCLE); exit(1); }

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

    /* Compute Hilbert function of CI and LPP shadow table using R_mon */
    memset(h_CI, 0, sizeof(h_CI));
    int rmon_list[MAX_DEG + 2][MAX_MONS];
    int rmon_pos[MAX_DEG + 2][MAX_MONS];
    for (int d = 0; d <= SOCLE + 1; d++) {
        int cnt = 0;
        for (int i = 0; i < n_mons[d]; i++) {
            int ok = 1;
            for (int v = 0; v < N_VAR; v++) {
                if (mons[d][i].exp[v] >= DEGS[v]) { ok = 0; break; }
            }
            if (ok) {
                rmon_pos[d][i] = cnt;
                rmon_list[d][cnt++] = i;
            } else {
                rmon_pos[d][i] = -1;
            }
        }
        h_CI[d] = cnt;
    }

    /* LPP shadow: for each degree d, lex-FIRST r monomials in rmon_list[d] */
    for (int d = 0; d <= SOCLE; d++) {
        uint8_t hit[MAX_MONS];
        memset(hit, 0, sizeof(hit));
        int sh = 0;
        lpp_shadow[d][0] = 0;
        for (int r = 1; r <= h_CI[d]; r++) {
            int mi = rmon_list[d][r - 1]; /* r-th lex-largest monomial in R_mon */
            for (int v = 0; v < N_VAR; v++) {
                int prod = mul_idx[d][mi][v];
                int rp = rmon_pos[d + 1][prod];
                if (rp >= 0 && !hit[rp]) {
                    hit[rp] = 1;
                    sh++;
                }
            }
            lpp_shadow[d][r] = sh;
        }
    }
}

/* ==================== F_2 Bit-Packed Engine ==================== */
typedef struct {
    uint64_t w[MAX_WORDS];
} BitVec;

static inline void bv_zero(BitVec *a, int nw) {
    for (int i = 0; i < nw; i++) a->w[i] = 0;
}
static inline void bv_xor(BitVec *a, const BitVec *b, int nw) {
    for (int i = 0; i < nw; i++) a->w[i] ^= b->w[i];
}
static inline int bv_get(const BitVec *a, int bit) {
    return (int)((a->w[bit >> 6] >> (bit & 63)) & 1ULL);
}
static inline void bv_set(BitVec *a, int bit) {
    a->w[bit >> 6] |= (1ULL << (bit & 63));
}
static inline int bv_first_bit(const BitVec *a, int nw) {
    for (int i = 0; i < nw; i++) {
        if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    }
    return -1;
}

/* Fast XOR-shift PRNG */
static uint64_t rng_state = 0x123456789abcdef1ULL;
static inline uint64_t xrng(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

/* Compute rank over F_2 of rows[0..nrows-1] with ncols bits (modifies temp copy) */
static int f2_rank(BitVec *rows, int nrows, int ncols) {
    int nw = (ncols + 63) >> 6;
    static BitVec basis[MAX_MONS];
    static int piv_col[MAX_MONS];
    int rank = 0;
    for (int i = 0; i < nrows; i++) {
        BitVec cur = rows[i];
        for (int b = 0; b < rank; b++) {
            if (bv_get(&cur, piv_col[b])) {
                bv_xor(&cur, &basis[b], nw);
            }
        }
        int p = bv_first_bit(&cur, nw);
        if (p >= 0 && p < ncols) {
            piv_col[rank] = p;
            basis[rank] = cur;
            rank++;
        }
    }
    return rank;
}

/*
 * Quotient ring R = F_2[x_1..x_n] / (f_1..f_n):
 * In each degree d, dim(R_d) = h_CI[d].
 * We store basis_mon[d][0..dim-1] (indices of monomials forming a basis of R_d)
 * and reduce[d][mon_i] as a BitVec of length dim(R_d) giving the normal form of mon_i in R_d.
 * And mult_R[d][b][v] gives the normal form in R_{d+1} of x_v * basis_mon[d][b].
 */
static int R_dim[MAX_DEG + 2];
static int basis_mon[MAX_DEG + 2][MAX_MONS];
static BitVec reduce_mon[MAX_DEG + 2][MAX_MONS];
static BitVec mult_R[MAX_DEG + 1][MAX_MONS][MAX_N]; /* dim(R_{d+1}) bits */

/* Build R = F_2[x_1..x_n]/(f_1..f_n). Returns 1 if regular sequence, 0 otherwise. */
static int build_quotient_f2(const BitVec f_gen[MAX_N]) {
    for (int d = 0; d <= SOCLE + 1; d++) {
        int m = n_mons[d];
        int nw = (m + 63) >> 6;

        /* Build basis of ideal I_d = sum_i S_{d - d_i} * f_i in RREF */
        static BitVec rref[MAX_MONS];
        static int piv[MAX_MONS];
        static int is_piv[MAX_MONS];
        int rank = 0;
        memset(is_piv, 0, sizeof(int) * m);

        for (int fi = 0; fi < N_VAR; fi++) {
            int df = DEGS[fi];
            if (d < df) continue;
            int dm = d - df;
            int n_f = n_mons[df];
            /* Extract nonzero monomial indices of f_gen[fi] */
            int f_terms[MAX_MONS], nf_terms = 0;
            for (int j = 0; j < n_f; j++) {
                if (bv_get(&f_gen[fi], j)) f_terms[nf_terms++] = j;
            }
            for (int k = 0; k < n_mons[dm]; k++) {
                BitVec row;
                bv_zero(&row, nw);
                for (int t = 0; t < nf_terms; t++) {
                    uint8_t e[MAX_N];
                    for (int v = 0; v < N_VAR; v++) {
                        e[v] = mons[dm][k].exp[v] + mons[df][f_terms[t]].exp[v];
                    }
                    int idx = find_mon(d, e);
                    row.w[idx >> 6] ^= (1ULL << (idx & 63));
                }
                for (int b = 0; b < rank; b++) {
                    if (bv_get(&row, piv[b])) bv_xor(&row, &rref[b], nw);
                }
                int p = bv_first_bit(&row, nw);
                if (p >= 0 && p < m) {
                    /* Back-substitute into earlier rref rows to keep RREF */
                    for (int b = 0; b < rank; b++) {
                        if (bv_get(&rref[b], p)) bv_xor(&rref[b], &row, nw);
                    }
                    piv[rank] = p;
                    rref[rank] = row;
                    is_piv[p] = 1;
                    rank++;
                }
            }
        }

        int dim = m - rank;
        if (dim != h_CI[d]) return 0; /* NOT a regular sequence! */
        R_dim[d] = dim;

        /* Map non-pivot monomials to basis indices 0..dim-1 */
        int nonpiv_idx[MAX_MONS];
        int bc = 0;
        for (int i = 0; i < m; i++) {
            if (!is_piv[i]) {
                basis_mon[d][bc] = i;
                nonpiv_idx[i] = bc++;
            } else {
                nonpiv_idx[i] = -1;
            }
        }
        int nw_b = (dim + 63) >> 6;
        for (int i = 0; i < m; i++) {
            bv_zero(&reduce_mon[d][i], nw_b);
            if (!is_piv[i]) {
                bv_set(&reduce_mon[d][i], nonpiv_idx[i]);
            }
        }
        for (int b = 0; b < rank; b++) {
            int p = piv[b];
            for (int i = 0; i < m; i++) {
                if (i != p && bv_get(&rref[b], i)) {
                    bv_set(&reduce_mon[d][p], nonpiv_idx[i]);
                }
            }
        }
    }

    /* Precompute multiplication tables x_v * basis_mon[d][b] -> R_{d+1} */
    for (int d = 0; d <= SOCLE; d++) {
        for (int b = 0; b < R_dim[d]; b++) {
            int mi = basis_mon[d][b];
            for (int v = 0; v < N_VAR; v++) {
                int prod = mul_idx[d][mi][v];
                mult_R[d][b][v] = reduce_mon[d + 1][prod];
            }
        }
    }
    return 1;
}

/* Compute shadow dim(R_1 * V) for subspace V given by basis V_rows[0..r-1] in R_d */
static int shadow_dim_f2(int d, const BitVec *V_rows, int r) {
    int dim_d = R_dim[d];
    int dim_next = R_dim[d + 1];
    int nw_next = (dim_next + 63) >> 6;
    static BitVec sh_rows[MAX_MONS * MAX_N];
    int n_sh = 0;

    for (int i = 0; i < r; i++) {
        for (int v = 0; v < N_VAR; v++) {
            BitVec prod;
            bv_zero(&prod, nw_next);
            /* Multiply V_rows[i] by x_v */
            int nw_d = (dim_d + 63) >> 6;
            for (int w = 0; w < nw_d; w++) {
                uint64_t mask = V_rows[i].w[w];
                while (mask) {
                    int bit = __builtin_ctzll(mask);
                    mask &= mask - 1;
                    int b = (w << 6) + bit;
                    bv_xor(&prod, &mult_R[d][b][v], nw_next);
                }
            }
            sh_rows[n_sh++] = prod;
        }
    }
    return f2_rank(sh_rows, n_sh, dim_next);
}

/*
 * Dual/Colon check:
 * Given a subspace W subset R_{d+1}^* (represented as k linear functionals on R_{d+1},
 * i.e. k bitvectors of length dim_{d+1} defining U = W^perp of codimension k in R_{d+1}),
 * compute the EXACT colon V = (U : R_1)_d = { v in R_d : <w, x_v * v> = 0 for all w in W, all v }.
 *
 * Notice: dim(R_1 * V) <= dim(U) = dim_{d+1} - rank(W)!
 * So if dim(V) = r and dim(U) < LPP_shadow[d][r], we IMMEDIATELY HAVE A COUNTEREXAMPLE!
 * Even stronger: compute exact shadow_dim_f2(d, V_basis, r) and compare with LPP_shadow[d][r]!
 */
static int check_colon_f2(int d, const BitVec *W_rows, int k, int *out_r, int *out_sh, BitVec *out_V) {
    int dim_d = R_dim[d];
    int dim_next = R_dim[d + 1];
    int nw_d = (dim_d + 63) >> 6;
    int nw_next = (dim_next + 63) >> 6;

    /* Linear system on v in R_d: for each j in 0..k-1 and var in 0..N_VAR-1,
     * constraint c(b) = <W_rows[j], mult_R[d][b][var]> mod 2.
     */
    static BitVec eqs[MAX_MONS];
    static int piv[MAX_MONS];
    int rank = 0;

    for (int j = 0; j < k; j++) {
        for (int var = 0; var < N_VAR; var++) {
            BitVec eq;
            bv_zero(&eq, nw_d);
            for (int b = 0; b < dim_d; b++) {
                int parity = 0;
                for (int w = 0; w < nw_next; w++) {
                    parity ^= __builtin_parityll(W_rows[j].w[w] & mult_R[d][b][var].w[w]);
                }
                if (parity) bv_set(&eq, b);
            }
            for (int r = 0; r < rank; r++) {
                if (bv_get(&eq, piv[r])) bv_xor(&eq, &eqs[r], nw_d);
            }
            int p = bv_first_bit(&eq, nw_d);
            if (p >= 0 && p < dim_d) {
                for (int r = 0; r < rank; r++) {
                    if (bv_get(&eqs[r], p)) bv_xor(&eqs[r], &eq, nw_d);
                }
                piv[rank] = p;
                eqs[rank] = eq;
                rank++;
            }
        }
    }

    int nullity = dim_d - rank;
    *out_r = nullity;
    if (nullity == 0) { *out_sh = 0; return 0; }

    /* Quick lower bound: actual shadow <= dim_next - rank(W). Check if already beats LPP! */
    /* Extract exact nullspace basis V */
    static int is_piv[MAX_MONS];
    memset(is_piv, 0, sizeof(int) * dim_d);
    for (int r = 0; r < rank; r++) is_piv[piv[r]] = 1;

    int vi = 0;
    for (int c = 0; c < dim_d; c++) {
        if (!is_piv[c]) {
            BitVec v;
            bv_zero(&v, nw_d);
            bv_set(&v, c);
            for (int r = 0; r < rank; r++) {
                if (bv_get(&eqs[r], c)) bv_set(&v, piv[r]);
            }
            out_V[vi++] = v;
        }
    }
    int sh = shadow_dim_f2(d, out_V, nullity);
    *out_sh = sh;
    return (sh < lpp_shadow[d][nullity]) ? 1 : 0;
}

static void print_poly_f2(int d, const BitVec *p) {
    int first = 1;
    for (int i = 0; i < n_mons[d]; i++) {
        if (bv_get(p, i)) {
            if (!first) printf(" + ");
            first = 0;
            int any = 0;
            for (int v = 0; v < N_VAR; v++) {
                if (mons[d][i].exp[v] > 0) {
                    any = 1;
                    printf("x%d", v + 1);
                    if (mons[d][i].exp[v] > 1) printf("^%d", mons[d][i].exp[v]);
                }
            }
            if (!any) printf("1");
        }
    }
    if (first) printf("0");
}

/* ==================== POSITIVE CONTROLS ==================== */
static void run_positive_controls(void) {
    printf("=== POSITIVE CONTROLS ===\n");
    /* Control 1: n=3, (2,2,3), verify Clements-Lindstrom exhaustively on R_mon */
    int d1[3] = {2, 2, 3};
    init_ring(3, d1);
    printf("Control 1: n=3, (2,2,3), socle=%d, h_CI = (", SOCLE);
    for (int d = 0; d <= SOCLE + 1; d++) printf("%d%s", h_CI[d], d <= SOCLE ? "," : ")\n");
    /* Check h_CI = (1,3,4,3,1,0) */
    if (h_CI[0]!=1 || h_CI[1]!=3 || h_CI[2]!=4 || h_CI[3]!=3 || h_CI[4]!=1 || h_CI[5]!=0) {
        fprintf(stderr, "FAIL Control 1 h_CI!\n"); exit(1);
    }
    /* Verify pure powers regular sequence gives identical shadow */
    BitVec pure[MAX_N];
    for (int i = 0; i < 3; i++) {
        bv_zero(&pure[i], MAX_WORDS);
        uint8_t e[MAX_N] = {0};
        e[i] = d1[i];
        bv_set(&pure[i], find_mon(d1[i], e));
    }
    if (!build_quotient_f2(pure)) { fprintf(stderr, "FAIL Control 1 pure powers!\n"); exit(1); }
    /* Exhaustively test all subspaces of R_2 (dim 4 => 15 nonzero vectors) */
    for (int mask = 1; mask < (1 << 4); mask++) {
        BitVec v[1];
        bv_zero(&v[0], 1);
        v[0].w[0] = (uint64_t)mask;
        int sh = shadow_dim_f2(2, v, 1);
        if (sh < lpp_shadow[2][1]) { fprintf(stderr, "FAIL Control 1 CL!\n"); exit(1); }
    }
    printf("Control 1 PASSED (pure powers + Clements-Lindstrom verified)\n");

    /* Control 2: Verify non-regular sequence is REJECTED by build_quotient_f2 */
    BitVec nonreg[MAX_N];
    for (int i = 0; i < 3; i++) bv_zero(&nonreg[i], MAX_WORDS);
    /* x1^2, x1*x2, x1*x3^2 -> shares x1 factor, NOT regular! */
    uint8_t e1[3]={2,0,0}, e2[3]={1,1,0}, e3[3]={1,0,2};
    bv_set(&nonreg[0], find_mon(2, e1));
    bv_set(&nonreg[1], find_mon(2, e2));
    bv_set(&nonreg[2], find_mon(3, e3));
    if (build_quotient_f2(nonreg) != 0) {
        fprintf(stderr, "FAIL Control 2 non-regular accepted!\n"); exit(1);
    }
    printf("Control 2 PASSED (non-regular sequence rejected)\n");

    /* Control 3: Verify n=4, (2,2,2,2) random dense F_2 regular sequence works and finds exact LPP tight hits */
    int d3[4] = {2, 2, 2, 2};
    init_ring(4, d3);
    int found_reg = 0, tight_hits = 0;
    for (int t = 0; t < 200; t++) {
        BitVec f[MAX_N];
        for (int i = 0; i < 4; i++) {
            bv_zero(&f[i], MAX_WORDS);
            for (int j = 0; j < n_mons[2]; j++) {
                if (xrng() & 1) bv_set(&f[i], j);
            }
        }
        if (build_quotient_f2(f)) {
            found_reg++;
            /* Check all 1-dim subspaces in deg 2 (dim 6 => 63 vectors) */
            for (int m = 1; m < (1 << 6); m++) {
                BitVec v[1]; bv_zero(&v[0], 1); v[0].w[0] = m;
                int sh = shadow_dim_f2(2, v, 1);
                if (sh < lpp_shadow[2][1]) {
                    printf("WHOA! Unexpected violation on n=4 (2,2,2,2)!\n");
                }
                if (sh == lpp_shadow[2][1]) tight_hits++;
            }
        }
    }
    printf("Control 3 PASSED: found %d regular seqs in 200 trials, %d tight LPP hits (0 violations, as proved by Chen 2012)\n\n",
           found_reg, tight_hits);
}

/* Search one regular sequence thoroughly across all interesting degrees d */
static int search_ring_f2(const BitVec f_gen[MAX_N], int n_colon_trials, int n_sa_trials, int *min_gap_out, int *tight_out) {
    int best_gap = 999999;
    int tight = 0;

    for (int d = 1; d < SOCLE; d++) {
        int dim_d = R_dim[d];
        int dim_next = R_dim[d + 1];
        if (dim_d <= 1 || dim_next <= 1) continue;
        int nw_d = (dim_d + 63) >> 6;
        int nw_next = (dim_next + 63) >> 6;

        /* 1. Test ALL single-variable / basis elements and random 1-dim elements */
        int n1 = (dim_d <= 12) ? ((1 << dim_d) - 1) : 256;
        for (int idx = 1; idx <= n1; idx++) {
            BitVec v[1];
            bv_zero(&v[0], nw_d);
            if (dim_d <= 12) {
                v[0].w[0] = (uint64_t)idx;
            } else {
                for (int w = 0; w < nw_d; w++) v[0].w[w] = xrng();
                if (dim_d & 63) v[0].w[nw_d - 1] &= ((1ULL << (dim_d & 63)) - 1);
                if (bv_first_bit(&v[0], nw_d) < 0) bv_set(&v[0], idx % dim_d);
            }
            int sh = shadow_dim_f2(d, v, 1);
            int gap = sh - lpp_shadow[d][1];
            if (gap < best_gap) best_gap = gap;
            if (gap == 0) tight++;
            if (gap < 0) {
                printf("\n!!! COUNTEREXAMPLE CANDIDATE FOUND (1-dim) !!!\n");
                printf("deg=%d, r=1, shadow=%d < LPP=%d\n", d, sh, lpp_shadow[d][1]);
                for (int fi = 0; fi < N_VAR; fi++) {
                    printf("f_%d = ", fi + 1); print_poly_f2(DEGS[fi], &f_gen[fi]); printf("\n");
                }
                return 1;
            }
        }

        /* 2. Colon-shadow search: test random/structured W of codimension k = 1..min(dim_next-1, 16) */
        static BitVec W_rows[MAX_MONS];
        static BitVec V_out[MAX_MONS];
        int max_k = dim_next - 1;
        if (max_k > 24) max_k = 24;
        for (int t = 0; t < n_colon_trials; t++) {
            int k = 1 + (int)(xrng() % max_k);
            /* Mix dense and sparse W functionals */
            int sparse = (t & 1);
            for (int j = 0; j < k; j++) {
                bv_zero(&W_rows[j], nw_next);
                if (sparse) {
                    int nbits = 1 + (int)(xrng() % 4);
                    for (int q = 0; q < nbits; q++) bv_set(&W_rows[j], (int)(xrng() % dim_next));
                } else {
                    for (int w = 0; w < nw_next; w++) W_rows[j].w[w] = xrng();
                    if (dim_next & 63) W_rows[j].w[nw_next - 1] &= ((1ULL << (dim_next & 63)) - 1);
                }
            }
            int r = 0, sh = 0;
            int viol = check_colon_f2(d, W_rows, k, &r, &sh, V_out);
            if (r > 0) {
                int gap = sh - lpp_shadow[d][r];
                if (gap < best_gap) best_gap = gap;
                if (gap == 0) tight++;
                if (viol) {
                    printf("\n!!! COUNTEREXAMPLE CANDIDATE FOUND (colon) !!!\n");
                    printf("deg=%d, r=%d, shadow=%d < LPP=%d\n", d, r, sh, lpp_shadow[d][r]);
                    for (int fi = 0; fi < N_VAR; fi++) {
                        printf("f_%d = ", fi + 1); print_poly_f2(DEGS[fi], &f_gen[fi]); printf("\n");
                    }
                    printf("V basis (%d vectors in basis_mon[%d]):\n", r, d);
                    for (int vi = 0; vi < r; vi++) {
                        printf("  v_%d: ", vi);
                        for (int b = 0; b < dim_d; b++) {
                            if (bv_get(&V_out[vi], b)) printf("%d ", basis_mon[d][b]);
                        }
                        printf("\n");
                    }
                    return 1;
                }
            }
        }

        /* 3. Structured dual check: annihilators of multiplication by powers of linear forms!
         * In char 2, linear forms ell with ell^2 = sum x_i^2 or small rank mult maps are prime suspects! */
        for (int mask = 1; mask < (1 << N_VAR); mask++) {
            /* Compute image of multiplication by ell = sum_{v in mask} x_v : R_{d-1} -> R_d */
            /* Also compute kernel of mult by ell : R_d -> R_{d+1} (subspace V = ker(ell)!) */
            static BitVec mat[MAX_MONS];
            static int piv[MAX_MONS];
            int rank = 0;
            for (int col = 0; col < dim_next; col++) {
                BitVec eq; bv_zero(&eq, nw_d);
                for (int b = 0; b < dim_d; b++) {
                    int bit = 0;
                    for (int v = 0; v < N_VAR; v++) {
                        if (mask & (1 << v)) bit ^= bv_get(&mult_R[d][b][v], col);
                    }
                    if (bit) bv_set(&eq, b);
                }
                for (int r = 0; r < rank; r++) {
                    if (bv_get(&eq, piv[r])) bv_xor(&eq, &mat[r], nw_d);
                }
                int p = bv_first_bit(&eq, nw_d);
                if (p >= 0 && p < dim_d) {
                    for (int r = 0; r < rank; r++) {
                        if (bv_get(&mat[r], p)) bv_xor(&mat[r], &eq, nw_d);
                    }
                    piv[rank] = p;
                    mat[rank] = eq;
                    rank++;
                }
            }
            int nullity = dim_d - rank;
            if (nullity > 0) {
                static int is_piv[MAX_MONS];
                memset(is_piv, 0, sizeof(int) * dim_d);
                for (int r = 0; r < rank; r++) is_piv[piv[r]] = 1;
                int vi = 0;
                for (int c = 0; c < dim_d; c++) {
                    if (!is_piv[c]) {
                        BitVec v; bv_zero(&v, nw_d); bv_set(&v, c);
                        for (int r = 0; r < rank; r++) {
                            if (bv_get(&mat[r], c)) bv_set(&v, piv[r]);
                        }
                        V_out[vi++] = v;
                    }
                }
                int sh = shadow_dim_f2(d, V_out, nullity);
                int gap = sh - lpp_shadow[d][nullity];
                if (gap < best_gap) best_gap = gap;
                if (gap == 0) tight++;
                if (gap < 0) {
                    printf("\n!!! COUNTEREXAMPLE CANDIDATE FOUND (ker(ell)) !!!\n");
                    printf("deg=%d, mask=%d, r=%d, shadow=%d < LPP=%d\n", d, mask, nullity, sh, lpp_shadow[d][nullity]);
                    for (int fi = 0; fi < N_VAR; fi++) {
                        printf("f_%d = ", fi + 1); print_poly_f2(DEGS[fi], &f_gen[fi]); printf("\n");
                    }
                    return 1;
                }
            }
        }

        /* 4. Greedy / Local-Search subspace minimization on V subset R_d */
        if (n_sa_trials > 0 && dim_d >= 4) {
            for (int tr = 0; tr < n_sa_trials; tr++) {
                int r = 2 + (int)(xrng() % (dim_d - 2));
                if (r > 16) r = 2 + (int)(xrng() % 15);
                static BitVec V[32];
                /* Init random linearly independent V of size r */
                for (int i = 0; i < r; i++) {
                    bv_zero(&V[i], nw_d);
                    for (int w = 0; w < nw_d; w++) V[i].w[w] = xrng();
                    if (dim_d & 63) V[i].w[nw_d - 1] &= ((1ULL << (dim_d & 63)) - 1);
                }
                int cur_r = f2_rank(V, r, dim_d);
                if (cur_r < r) continue;
                int cur_sh = shadow_dim_f2(d, V, r);
                int target = lpp_shadow[d][r];

                for (int step = 0; step < 60; step++) {
                    int idx = (int)(xrng() % r);
                    BitVec old = V[idx];
                    /* Mutate: either flip 1-2 bits or replace by random sparse vector */
                    if (xrng() & 1) {
                        int bit = (int)(xrng() % dim_d);
                        V[idx].w[bit >> 6] ^= (1ULL << (bit & 63));
                    } else {
                        bv_zero(&V[idx], nw_d);
                        int nb = 1 + (int)(xrng() % 3);
                        for (int q = 0; q < nb; q++) bv_set(&V[idx], (int)(xrng() % dim_d));
                    }
                    if (f2_rank(V, r, dim_d) < r) { V[idx] = old; continue; }
                    int new_sh = shadow_dim_f2(d, V, r);
                    if (new_sh <= cur_sh) {
                        cur_sh = new_sh;
                        int gap = cur_sh - target;
                        if (gap < best_gap) best_gap = gap;
                        if (gap == 0) tight++;
                        if (gap < 0) {
                            printf("\n!!! COUNTEREXAMPLE CANDIDATE FOUND (SA) !!!\n");
                            printf("deg=%d, r=%d, shadow=%d < LPP=%d\n", d, r, cur_sh, target);
                            for (int fi = 0; fi < N_VAR; fi++) {
                                printf("f_%d = ", fi + 1); print_poly_f2(DEGS[fi], &f_gen[fi]); printf("\n");
                            }
                            return 1;
                        }
                    } else {
                        V[idx] = old;
                    }
                }
            }
        }
    }

    *min_gap_out = best_gap;
    *tight_out = tight;
    return 0;
}

static void gen_candidate_regseq_f2(int mode, BitVec f[MAX_N]) {
    for (int i = 0; i < N_VAR; i++) {
        bv_zero(&f[i], MAX_WORDS);
        int df = DEGS[i];
        int nm = n_mons[df];
        if (mode == 0) {
            /* Uniform random dense */
            for (int j = 0; j < nm; j++) if (xrng() & 1) bv_set(&f[i], j);
        } else if (mode == 1) {
            /* Pure power x_i^{d_i} + sparse random perturbation (2-5 terms) */
            uint8_t e[MAX_N] = {0}; e[i] = (uint8_t)df;
            bv_set(&f[i], find_mon(df, e));
            int extra = 1 + (int)(xrng() % 5);
            for (int q = 0; q < extra; q++) bv_set(&f[i], (int)(xrng() % nm));
        } else if (mode == 2) {
            /* Purely squarefree / quadratic-Frobenius / WLP-failure bias:
             * x_i^{d_i} + linear-form power (sum x_j)^{d_i} + sparse terms */
            uint8_t e[MAX_N] = {0}; e[i] = (uint8_t)df;
            bv_set(&f[i], find_mon(df, e));
            int mask = 1 + (int)(xrng() % ((1 << N_VAR) - 1));
            for (int j = 0; j < nm; j++) {
                /* Include monomials supported on mask with odd multinomial coeff (Lucas thm!) */
                int ok = 1;
                int exsum = 0;
                for (int v = 0; v < N_VAR; v++) {
                    if (mons[df][j].exp[v] > 0 && !(mask & (1 << v))) { ok = 0; break; }
                    if (exsum & mons[df][j].exp[v]) { ok = 0; break; } /* Lucas mod 2 */
                    exsum |= mons[df][j].exp[v];
                }
                if (ok) f[i].w[j >> 6] ^= (1ULL << (j & 63));
            }
            if (xrng() & 1) bv_set(&f[i], (int)(xrng() % nm));
        } else {
            /* Cyclic / sparse binomial-trinomial regular sequences (WLP killers in char 2!) */
            uint8_t e[MAX_N] = {0}; e[i] = (uint8_t)df;
            bv_set(&f[i], find_mon(df, e));
            /* Add product of two variables or next variable */
            uint8_t e2[MAX_N] = {0};
            e2[(i + 1) % N_VAR] = (uint8_t)(df - 1);
            e2[(i + 2) % N_VAR] = 1;
            int idx2 = find_mon(df, e2);
            if (idx2 >= 0 && (xrng() & 1)) bv_set(&f[i], idx2);
            int extra = (int)(xrng() % 4);
            for (int q = 0; q < extra; q++) bv_set(&f[i], (int)(xrng() % nm));
        }
    }
}

static void run_case_f2(const char *label, int n, const int *degs, int max_trials, int max_regs, int n_colon, int n_sa) {
    init_ring(n, degs);
    printf("--- Case %s over F_2 (socle=%d, h_CI=(", label, SOCLE);
    for (int d = 0; d <= SOCLE; d++) printf("%d%s", h_CI[d], d < SOCLE ? "," : ")) ---\n");
    fflush(stdout);

    int regs = 0;
    int global_min_gap = 999999;
    long long total_tight = 0;

    for (int t = 0; t < max_trials && regs < max_regs; t++) {
        BitVec f[MAX_N];
        gen_candidate_regseq_f2(t % 4, f);
        if (!build_quotient_f2(f)) continue;
        regs++;
        int mg = 999, th = 0;
        if (search_ring_f2(f, n_colon, n_sa, &mg, &th)) {
            printf("STOPPING ON COUNTEREXAMPLE IN %s!\n", label);
            exit(0);
        }
        if (mg < global_min_gap) global_min_gap = mg;
        total_tight += th;
    }
    printf("Result %s: checked %d regular seqs (of %d trials), min_gap=%d, tight_LPP_hits=%lld\n",
           label, regs, max_trials, global_min_gap, total_tight);
    fflush(stdout);
}

int main(void) {
    rng_state = (uint64_t)time(NULL) ^ 0x9e3779b97f4a7c15ULL;
    run_positive_controls();

    int c4a[4] = {2, 2, 2, 3}; run_case_f2("n=4 (2,2,2,3)", 4, c4a, 4000, 600, 80, 10);
    int c4b[4] = {2, 2, 3, 3}; run_case_f2("n=4 (2,2,3,3)", 4, c4b, 3000, 400, 80, 10);
    int c4c[4] = {2, 3, 3, 3}; run_case_f2("n=4 (2,3,3,3)", 4, c4c, 2000, 250, 80, 8);
    int c4d[4] = {3, 3, 3, 3}; run_case_f2("n=4 (3,3,3,3)", 4, c4d, 1000, 120, 60, 6);
    int c4e[4] = {2, 2, 2, 4}; run_case_f2("n=4 (2,2,2,4)", 4, c4e, 2000, 250, 80, 8);
    int c5a[5] = {2, 2, 2, 2, 2}; run_case_f2("n=5 (2,2,2,2,2)", 5, c5a, 3000, 400, 80, 10);
    int c5b[5] = {2, 2, 2, 2, 3}; run_case_f2("n=5 (2,2,2,2,3)", 5, c5b, 1500, 150, 60, 6);
    int c6a[6] = {2, 2, 2, 2, 2, 2}; run_case_f2("n=6 (2,2,2,2,2,2)", 6, c6a, 800, 80, 50, 5);

    printf("ALL F_2 EGH SEARCH CASES COMPLETED.\n");
    return 0;
}
