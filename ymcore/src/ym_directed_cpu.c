/*
 * ym_directed_cpu.c — Strict IEEE-754 Hardware Directed-Rounding CPU Kernels
 * ==========================================================================
 * Compiled as an isolated C11 translation unit with:
 *   -ffp-contract=off -frounding-math -fno-fast-math -fno-associative-math
 *
 * Uses ARM64 NEON intrinsics (float32x4_t / float64x2_t) which natively obey
 * FPCR.RMode (FE_UPWARD / FE_DOWNWARD) on Apple Silicon, verified on every
 * worker thread by ym_directed_cpu_self_test_worker().
 */

#include <fenv.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "ymcore/ym_directed_dfs.h"

#if defined(__aarch64__) || defined(__arm64__)
#include <arm_neon.h>
#define YM_HAS_NEON 1
#else
#define YM_HAS_NEON 0
#endif

#pragma STDC FENV_ACCESS ON

static inline int ym_set_rmode(int rmode) {
    return fesetround(rmode > 0 ? FE_UPWARD : (rmode < 0 ? FE_DOWNWARD : FE_TONEAREST));
}

int ym_directed_cpu_self_test_worker(
    double *lo64, double *hi64,
    float *lo32, float *hi32,
    int *neon_ok) {

    volatile double a = 1.0;
    volatile double b = 1e-17;
    volatile float af = 1.0f;
    volatile float bf = 1e-9f;

    if (fesetround(FE_DOWNWARD) != 0) return -1;
    double d_lo = a + b;
    float  f_lo = af + bf;

    int n_ok = 1;
#if YM_HAS_NEON
    {
        float32x4_t va = vdupq_n_f32(af);
        float32x4_t vb = vdupq_n_f32(bf);
        __asm__ volatile("" : "+w"(va), "+w"(vb));
        float32x4_t vr_lo = vaddq_f32(va, vb);
        float lanes[4];
        vst1q_f32(lanes, vr_lo);
        for (int i = 0; i < 4; ++i) {
            if (lanes[i] != 1.0f) n_ok = 0;
        }
        float64x2_t da = vdupq_n_f64(a);
        float64x2_t db = vdupq_n_f64(b);
        __asm__ volatile("" : "+w"(da), "+w"(db));
        float64x2_t dr_lo = vaddq_f64(da, db);
        double dlanes[2];
        vst1q_f64(dlanes, dr_lo);
        if (dlanes[0] != 1.0 || dlanes[1] != 1.0) n_ok = 0;
    }
#endif

    if (fesetround(FE_UPWARD) != 0) { fesetround(FE_TONEAREST); return -2; }
    double d_hi = a + b;
    float  f_hi = af + bf;

#if YM_HAS_NEON
    {
        float32x4_t va = vdupq_n_f32(af);
        float32x4_t vb = vdupq_n_f32(bf);
        __asm__ volatile("" : "+w"(va), "+w"(vb));
        float32x4_t vr_hi = vaddq_f32(va, vb);
        float lanes[4];
        vst1q_f32(lanes, vr_hi);
        float exp_hi = nextafterf(1.0f, INFINITY);
        for (int i = 0; i < 4; ++i) {
            if (lanes[i] != exp_hi) n_ok = 0;
        }
        float64x2_t da = vdupq_n_f64(a);
        float64x2_t db = vdupq_n_f64(b);
        __asm__ volatile("" : "+w"(da), "+w"(db));
        float64x2_t dr_hi = vaddq_f64(da, db);
        double dlanes[2];
        vst1q_f64(dlanes, dr_hi);
        double exp_dhi = nextafter(1.0, INFINITY);
        if (dlanes[0] != exp_dhi || dlanes[1] != exp_dhi) n_ok = 0;
    }
#endif

    fesetround(FE_TONEAREST);

    if (lo64) *lo64 = d_lo;
    if (hi64) *hi64 = d_hi;
    if (lo32) *lo32 = f_lo;
    if (hi32) *hi32 = f_hi;
    if (neon_ok) *neon_ok = n_ok;

    if (d_lo != 1.0 || d_hi != nextafter(1.0, INFINITY) ||
        f_lo != 1.0f || f_hi != nextafterf(1.0f, INFINITY) || !n_ok) {
        return -3;
    }
    return 0;
}

void ym_cast_f64_to_f32_directed_range(
    size_t begin, size_t end, int rmode,
    const double *src, float *dst) {
    ym_set_rmode(rmode);
    for (size_t i = begin; i < end; ++i) {
        dst[i] = (float)src[i];
    }
    fesetround(FE_TONEAREST);
}

/* ============================================================================
 * Fast ARM64 NEON 8-wide N_0-coset block SpMM (K = 192, hardware FPCR rounding)
 * ============================================================================ */
void ym_spmm_192_coset_range_f32(
    int32_t row_start, int32_t row_end,
    int32_t st_p, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const float *data,
    const int16_t *ep_base,
    const uint8_t *blk_src, const uint8_t *blk_tbl_lo, const uint8_t *blk_tbl_hi,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn) {

    ym_set_rmode(rmode);

    float acc[192] __attribute__((aligned(64)));

    for (int32_t row = row_start; row < row_end; ++row) {
        int32_t p0 = indptr[row];
        int32_t p1 = indptr[row + 1];
        int touched = 0;

        for (int32_t p = p0; p < p1; ++p) {
            int32_t src_row = indices[p];
            if (active_in && !((active_in[src_row >> 5] >> (src_row & 31)) & 1u)) {
                continue;
            }
            float w = data[p];
            if (w == 0.0f) continue;

            if (!touched) {
                memset(acc, 0, sizeof(acc));
                touched = 1;
            }

            const float *src = V + ((size_t)src_row) * 192u;
            int pid = ep_base[p] ^ st_p;

#if YM_HAS_NEON
            float32x4_t vw = vdupq_n_f32(w);
            if (pid < 2) {
                for (int c = 0; c < 192; c += 8) {
                    float32x4_t a0 = vld1q_f32(acc + c);
                    float32x4_t a1 = vld1q_f32(acc + c + 4);
                    float32x4_t s0 = vld1q_f32(src + c);
                    float32x4_t s1 = vld1q_f32(src + c + 4);
                    a0 = vaddq_f32(a0, vmulq_f32(vw, s0));
                    a1 = vaddq_f32(a1, vmulq_f32(vw, s1));
                    vst1q_f32(acc + c, a0);
                    vst1q_f32(acc + c + 4, a1);
                }
            } else {
                const uint8_t *bs = blk_src + ((size_t)pid) * 24u;
                const uint8_t *tlo = blk_tbl_lo + ((size_t)pid) * (24u * 16u);
                const uint8_t *thi = blk_tbl_hi + ((size_t)pid) * (24u * 16u);
                for (int b = 0; b < 24; ++b) {
                    const uint8_t *sptr = (const uint8_t *)(src + ((size_t)bs[b] << 3));
                    uint8x16x2_t pair;
                    pair.val[0] = vld1q_u8(sptr);
                    pair.val[1] = vld1q_u8(sptr + 16);
                    uint8x16_t m0 = vld1q_u8(tlo + ((size_t)b << 4));
                    uint8x16_t m1 = vld1q_u8(thi + ((size_t)b << 4));
                    float32x4_t x0 = vreinterpretq_f32_u8(vqtbl2q_u8(pair, m0));
                    float32x4_t x1 = vreinterpretq_f32_u8(vqtbl2q_u8(pair, m1));
                    float *ap = acc + (b << 3);
                    float32x4_t a0 = vld1q_f32(ap);
                    float32x4_t a1 = vld1q_f32(ap + 4);
                    a0 = vaddq_f32(a0, vmulq_f32(vw, x0));
                    a1 = vaddq_f32(a1, vmulq_f32(vw, x1));
                    vst1q_f32(ap, a0);
                    vst1q_f32(ap + 4, a1);
                }
            }
#else
            if (pid < 2) {
                for (int c = 0; c < 192; ++c) acc[c] = acc[c] + w * src[c];
            } else {
                const uint8_t *bs = blk_src + ((size_t)pid) * 24u;
                const uint8_t *tlo = blk_tbl_lo + ((size_t)pid) * (24u * 16u);
                const uint8_t *thi = blk_tbl_hi + ((size_t)pid) * (24u * 16u);
                for (int b = 0; b < 24; ++b) {
                    const float *sp = src + ((size_t)bs[b] << 3);
                    for (int l = 0; l < 4; ++l) {
                        int s0 = tlo[(b << 4) + l * 4] >> 2;
                        int s1 = thi[(b << 4) + l * 4] >> 2;
                        acc[(b << 3) + l]     = acc[(b << 3) + l]     + w * sp[s0];
                        acc[(b << 3) + l + 4] = acc[(b << 3) + l + 4] + w * sp[s1];
                    }
                }
            }
#endif
        }

        float *dst = Vn + ((size_t)row) * 192u;
        if (touched) {
            memcpy(dst, acc, sizeof(acc));
            if (active_out) {
                int any_nz = 0;
#if YM_HAS_NEON
                uint32x4_t orv = vdupq_n_u32(0);
                for (int c = 0; c < 192; c += 4) {
                    orv = vorrq_u32(orv, vtstq_u32(vreinterpretq_u32_f32(vld1q_f32(acc + c)),
                                                   vdupq_n_u32(0x7FFFFFFFu)));
                }
                any_nz = (vmaxvq_u32(orv) != 0);
#else
                for (int c = 0; c < 192; ++c) if (acc[c] != 0.0f) { any_nz = 1; break; }
#endif
                if (any_nz) {
                    __atomic_fetch_or(&active_out[row >> 5], 1u << (row & 31), __ATOMIC_RELAXED);
                }
            }
        } else {
            memset(dst, 0, sizeof(acc));
        }
    }

    fesetround(FE_TONEAREST);
}

/* ============================================================================
 * General arbitrary-K directed SpMM fallback
 * ============================================================================ */
void ym_spmm_perm_generic_range_f32(
    int32_t row_start, int32_t row_end,
    int32_t K, int32_t st_p, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const float *data,
    const int16_t *ep_base, const int16_t *perms_flat,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn) {

    ym_set_rmode(rmode);

    for (int32_t row = row_start; row < row_end; ++row) {
        float *dst = Vn + ((size_t)row) * (size_t)K;
        memset(dst, 0, (size_t)K * sizeof(float));
        int32_t p0 = indptr[row], p1 = indptr[row + 1];
        int any_nz = 0;
        for (int32_t p = p0; p < p1; ++p) {
            int32_t src_row = indices[p];
            if (active_in && !((active_in[src_row >> 5] >> (src_row & 31)) & 1u)) continue;
            float w = data[p];
            if (w == 0.0f) continue;
            const float *src = V + ((size_t)src_row) * (size_t)K;
            int pid = ep_base[p] ^ st_p;
            if (pid < 2) {
                for (int32_t c = 0; c < K; ++c) dst[c] = dst[c] + w * src[c];
            } else {
                const int16_t *pm = perms_flat + ((size_t)pid) * (size_t)K;
                for (int32_t c = 0; c < K; ++c) dst[c] = dst[c] + w * src[pm[c]];
            }
            any_nz = 1;
        }
        if (any_nz && active_out) {
            for (int32_t c = 0; c < K; ++c) {
                if (dst[c] != 0.0f) {
                    __atomic_fetch_or(&active_out[row >> 5], 1u << (row & 31), __ATOMIC_RELAXED);
                    break;
                }
            }
        }
    }

    fesetround(FE_TONEAREST);
}

/* ============================================================================
 * Hardware-directed float64 NEON readout over [row_start, row_end)
 * ============================================================================ */
void ym_readout_9x192_range_f32(
    int32_t row_start, int32_t row_end, int32_t rmode,
    const int32_t *ec_of_row, const float *V, double *sums_9_local) {

    ym_set_rmode(rmode);
    memset(sums_9_local, 0, 9u * 192u * sizeof(double));

    for (int32_t row = row_start; row < row_end; ++row) {
        double *dst = sums_9_local + ((size_t)ec_of_row[row]) * 192u;
        const float *src = V + ((size_t)row) * 192u;
#if YM_HAS_NEON
        for (int c = 0; c < 192; c += 4) {
            float32x4_t f4 = vld1q_f32(src + c);
            float64x2_t d0 = vcvt_f64_f32(vget_low_f32(f4));
            float64x2_t d1 = vcvt_high_f64_f32(f4);
            vst1q_f64(dst + c,     vaddq_f64(vld1q_f64(dst + c),     d0));
            vst1q_f64(dst + c + 2, vaddq_f64(vld1q_f64(dst + c + 2), d1));
        }
#else
        for (int c = 0; c < 192; ++c) dst[c] = dst[c] + (double)src[c];
#endif
    }

    fesetround(FE_TONEAREST);
}

void ym_reduce_add_f64_directed(size_t n, int32_t rmode, const double *src, double *dst) {
    ym_set_rmode(rmode);
    for (size_t i = 0; i < n; ++i) dst[i] = dst[i] + src[i];
    fesetround(FE_TONEAREST);
}

/* ============================================================================
 * Hardware-directed float64 NEON tail step
 * ============================================================================ */
void ym_tail_step_range_f64(
    int32_t row_start, int32_t row_end, int32_t n_cols, int32_t rmode,
    const int32_t *indptr, const int32_t *indices, const int8_t *hp,
    const double *d, const double *X0, const double *X1,
    double *nX0, double *nX1) {

    ym_set_rmode(rmode);

    if (n_cols == 9) {
#if YM_HAS_NEON
        for (int32_t row = row_start; row < row_end; ++row) {
            float64x2_t a0 = vdupq_n_f64(0.0), a1 = vdupq_n_f64(0.0),
                        a2 = vdupq_n_f64(0.0), a3 = vdupq_n_f64(0.0);
            double a8 = 0.0;
            float64x2_t b0 = vdupq_n_f64(0.0), b1 = vdupq_n_f64(0.0),
                        b2 = vdupq_n_f64(0.0), b3 = vdupq_n_f64(0.0);
            double b8 = 0.0;
            int32_t p0 = indptr[row], p1 = indptr[row + 1];
            for (int32_t p = p0; p < p1; ++p) {
                if (p + 2 < p1) {
                    size_t poff = ((size_t)indices[p + 2]) * 9u;
                    __builtin_prefetch(X0 + poff, 0, 1);
                    __builtin_prefetch(X1 + poff, 0, 1);
                }
                size_t off = ((size_t)indices[p]) * 9u;
                double w = d[p];
                float64x2_t vw = vdupq_n_f64(w);
                const double *s0 = (hp[p] == 0) ? (X0 + off) : (X1 + off);
                const double *s1 = (hp[p] == 0) ? (X1 + off) : (X0 + off);
                a0 = vaddq_f64(a0, vmulq_f64(vw, vld1q_f64(s0 + 0)));
                a1 = vaddq_f64(a1, vmulq_f64(vw, vld1q_f64(s0 + 2)));
                a2 = vaddq_f64(a2, vmulq_f64(vw, vld1q_f64(s0 + 4)));
                a3 = vaddq_f64(a3, vmulq_f64(vw, vld1q_f64(s0 + 6)));
                a8 = a8 + w * s0[8];
                b0 = vaddq_f64(b0, vmulq_f64(vw, vld1q_f64(s1 + 0)));
                b1 = vaddq_f64(b1, vmulq_f64(vw, vld1q_f64(s1 + 2)));
                b2 = vaddq_f64(b2, vmulq_f64(vw, vld1q_f64(s1 + 4)));
                b3 = vaddq_f64(b3, vmulq_f64(vw, vld1q_f64(s1 + 6)));
                b8 = b8 + w * s1[8];
            }
            size_t roff = ((size_t)row) * 9u;
            vst1q_f64(nX0 + roff + 0, a0); vst1q_f64(nX0 + roff + 2, a1);
            vst1q_f64(nX0 + roff + 4, a2); vst1q_f64(nX0 + roff + 6, a3);
            nX0[roff + 8] = a8;
            vst1q_f64(nX1 + roff + 0, b0); vst1q_f64(nX1 + roff + 2, b1);
            vst1q_f64(nX1 + roff + 4, b2); vst1q_f64(nX1 + roff + 6, b3);
            nX1[roff + 8] = b8;
        }
#else
        for (int32_t row = row_start; row < row_end; ++row) {
            double x0[9] = {0}, x1[9] = {0};
            int32_t p0 = indptr[row], p1 = indptr[row + 1];
            for (int32_t p = p0; p < p1; ++p) {
                if (p + 2 < p1) {
                    size_t poff = ((size_t)indices[p + 2]) * 9u;
                    __builtin_prefetch(X0 + poff, 0, 1);
                    __builtin_prefetch(X1 + poff, 0, 1);
                }
                size_t off = ((size_t)indices[p]) * 9u;
                double w = d[p];
                const double *s0 = (hp[p] == 0) ? (X0 + off) : (X1 + off);
                const double *s1 = (hp[p] == 0) ? (X1 + off) : (X0 + off);
                for (int k = 0; k < 9; ++k) {
                    x0[k] = x0[k] + w * s0[k];
                    x1[k] = x1[k] + w * s1[k];
                }
            }
            size_t roff = ((size_t)row) * 9u;
            memcpy(nX0 + roff, x0, sizeof(x0));
            memcpy(nX1 + roff, x1, sizeof(x1));
        }
#endif
    } else {
        for (int32_t row = row_start; row < row_end; ++row) {
            size_t roff = ((size_t)row) * (size_t)n_cols;
            double *d0 = nX0 + roff, *d1 = nX1 + roff;
            memset(d0, 0, (size_t)n_cols * sizeof(double));
            memset(d1, 0, (size_t)n_cols * sizeof(double));
            int32_t p0 = indptr[row], p1 = indptr[row + 1];
            for (int32_t p = p0; p < p1; ++p) {
                size_t off = ((size_t)indices[p]) * (size_t)n_cols;
                double w = d[p];
                const double *s0 = (hp[p] == 0) ? (X0 + off) : (X1 + off);
                const double *s1 = (hp[p] == 0) ? (X1 + off) : (X0 + off);
                for (int32_t k = 0; k < n_cols; ++k) {
                    d0[k] = d0[k] + w * s0[k];
                    d1[k] = d1[k] + w * s1[k];
                }
            }
        }
    }

    fesetround(FE_TONEAREST);
}

/* ============================================================================
 * Hardware FE_UPWARD Collatz-Wielandt SpMV & Ratio Upper Bound
 * ============================================================================ */
double ym_spmv_cw_ratio_upward_range_f64(
    int32_t row_start, int32_t row_end,
    const int32_t *indptr, const int32_t *indices, const double *data,
    const double *u, double *Mu_out) {

    fesetround(FE_UPWARD);
    double rmax = 0.0;
    for (int32_t row = row_start; row < row_end; ++row) {
        double s = 0.0;
        int32_t p0 = indptr[row], p1 = indptr[row + 1];
        for (int32_t p = p0; p < p1; ++p) {
            s = s + data[p] * u[indices[p]];
        }
        if (Mu_out) Mu_out[row] = s;
        if (u[row] > 0.0) {
            double r = s / u[row];
            if (r > rmax) rmax = r;
        }
    }
    fesetround(FE_TONEAREST);
    return rmax;
}

void ym_spmv_rn_range_f64(
    int32_t row_start, int32_t row_end,
    const int32_t *indptr, const int32_t *indices, const double *data,
    const double *u, double *Mu_out) {

    for (int32_t row = row_start; row < row_end; ++row) {
        double s = 0.0;
        int32_t p0 = indptr[row], p1 = indptr[row + 1];
        for (int32_t p = p0; p < p1; ++p) {
            s += data[p] * u[indices[p]];
        }
        Mu_out[row] = s;
    }
}

/* ============================================================================
 * Hardware FE_UPWARD Directed-Rounding bn_id-Simple-Cycle DFS (m = 4..16)
 * ============================================================================ */

static inline int ym_dfs_get_bit(const uint64_t *bm, int idx) {
    return (int)((bm[idx >> 6] >> (idx & 63)) & 1ULL);
}
static inline void ym_dfs_set_bit(uint64_t *bm, int idx) {
    bm[idx >> 6] |= (1ULL << (idx & 63));
}
static inline void ym_dfs_clr_bit(uint64_t *bm, int idx) {
    bm[idx >> 6] &= ~(1ULL << (idx & 63));
}

static inline int ym_dfs_is_adj_u(const ym_dfs_graph_c_t *G, int a, int b) {
    return (int)((G->adj_u_bits[(size_t)a * (size_t)G->u_words + (size_t)(b >> 6)] >> (b & 63)) & 1ULL);
}

static inline int ym_dfs_sq4_idx(int a, int b, int c, int d) {
    int v[4] = {a, b, c, d};
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j)
            if (v[j] < v[i]) { int t = v[i]; v[i] = v[j]; v[j] = t; }
    int idx = 0;
    for (int s1 = 3; s1 <= 5; ++s1)
        for (int s2 = s1; s2 <= 5; ++s2)
            for (int s3 = s2; s3 <= 5; ++s3)
                for (int s4 = s3; s4 <= 5; ++s4) {
                    if (s1 == v[0] && s2 == v[1] && s3 == v[2] && s4 == v[3]) return idx;
                    ++idx;
                }
    return 0;
}

static double ym_dfs_ind_c(int idx, int m, int forb, double cur,
                           const int *nbr, const double *lraw_m, double best_sq) {
    double c2 = cur * cur;
    if (c2 < best_sq) best_sq = c2;
    for (int i = idx; i < m; ++i) {
        if (!(forb & (1 << i))) {
            double r = ym_dfs_ind_c(i + 1, m, forb | nbr[i] | (1 << i),
                                    cur * lraw_m[i], nbr, lraw_m, best_sq);
            if (r < best_sq) best_sq = r;
        }
    }
    return best_sq;
}

static inline double ym_dfs_best_indep_c(const ym_dfs_graph_c_t *G, int m,
                                         const int32_t *lids, const int8_t *ss,
                                         int use_exact_indep) {
    if (m == 4) {
        return G->sq4_hi[ym_dfs_sq4_idx(ss[0], ss[1], ss[2], ss[3])];
    }
    double p = 1.0;
    for (int i = 0; i < m; ++i) p = p * G->lam12_s_hi[ss[i]];
    double best_sq = sqrt(p);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (lids[i] == lids[j]) return best_sq;
    int nbr[16];
    double lraw_m[16];
    for (int i = 0; i < m; ++i) {
        nbr[i] = 0;
        lraw_m[i] = G->lam_raw_hi[ss[i]];
    }
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (ym_dfs_is_adj_u(G, lids[i], lids[j])) {
                nbr[i] |= (1 << j);
                nbr[j] |= (1 << i);
            }
        }
    }
    if (!use_exact_indep) {
        for (int start = 0; start < 4 && start < m; ++start) {
            int forb = 0;
            double cur = 1.0;
            for (int t = 0; t < m; ++t) {
                int i = (start + t) % m;
                if (!(forb & (1 << i))) {
                    cur = cur * lraw_m[i];
                    forb |= nbr[i] | (1 << i);
                }
            }
            double c2 = cur * cur;
            if (c2 < best_sq) best_sq = c2;
        }
        return best_sq;
    }
    best_sq = ym_dfs_ind_c(0, m, 0, 1.0, nbr, lraw_m, best_sq);
    int u3_m[16], u3_f[16];
    double u3_v[16];
    int nu3 = 0;
    for (int k = 0; k < m; ++k) {
        int a = k, b = (k + 1) % m, c = (k + 2) % m;
        if ((nbr[a] & (1 << b)) && (nbr[b] & (1 << c)) && (nbr[a] & (1 << c))) {
            int mask = (1 << a) | (1 << b) | (1 << c);
            int forb = mask | nbr[a] | nbr[b] | nbr[c];
            int s0 = ss[a], s1 = ss[b], s2 = ss[c];
            if (s0 > s1) { int t = s0; s0 = s1; s1 = t; }
            if (s1 > s2) { int t = s1; s1 = s2; s2 = t; }
            if (s0 > s1) { int t = s0; s0 = s1; s1 = t; }
            u3_m[nu3] = mask;
            u3_f[nu3] = forb;
            u3_v[nu3] = G->u3_hi[s0][s1][s2];
            nu3++;
        }
    }
    for (int i = 0; i < nu3; ++i) {
        best_sq = ym_dfs_ind_c(0, m, u3_f[i], u3_v[i], nbr, lraw_m, best_sq);
        for (int j = i + 1; j < nu3; ++j) {
            if (!(u3_f[i] & u3_m[j])) {
                best_sq = ym_dfs_ind_c(0, m, u3_f[i] | u3_f[j], u3_v[i] * u3_v[j], nbr, lraw_m, best_sq);
            }
        }
    }
    return best_sq;
}

static inline void ym_dfs_exact_ch_c(const ym_dfs_graph_c_t *G, int m,
                                     const int16_t *verts, const int8_t *bds, const int8_t *kvs,
                                     double *ca, double *neg_ca_lo, double *cn, double *cs) {
    uint64_t vmask[64] = {0};
    int dup = 0;
    for (int i = 0; i < m; ++i) {
        int v = verts[i];
        uint64_t bit = 1ULL << (v & 63);
        if (vmask[v >> 6] & bit) { dup = 1; break; }
        vmask[v >> 6] |= bit;
    }
    if (dup) {
        double pa = 1.0, npa_lo = -1.0, pnr = 1.0, ps = 1.0;
        for (int idx = 0; idx < m; ++idx) {
            int is_sw = (bds[(idx - 1 + m) % m] != bds[idx]);
            int kv = kvs[idx];
            double vm = (is_sw && kv >= 2) ? G->sw_m_hi[kv] : G->Fch_m_hi[kv][4];
            double vm_lo = (is_sw && kv >= 2) ? G->sw_m_lo[kv] : G->Fch_m_lo[kv][4];
            double vs = (is_sw && kv >= 2) ? G->sw_s_hi[kv] : G->Fch_s_hi[kv][4];
            pa = pa * vm;
            npa_lo = npa_lo * vm_lo;
            ps = ps * vs;
            if (idx > 0) pnr = pnr * vm;
        }
        *ca = pa;
        *neg_ca_lo = npa_lo;
        *cn = pnr;
        *cs = ps;
        return;
    }
    uint8_t vb[16];
    int dc[16];
    for (int i = 0; i < m; ++i) {
        vb[i] = (uint8_t)((1u << bds[i]) | (1u << bds[(i - 1 + m) % m]));
        dc[i] = 0;
    }
    const int nV = G->nV;
    for (int i = 0; i < m; ++i) {
        const uint8_t *drow = G->dist_tab + (size_t)verts[i] * (size_t)nV;
        uint8_t vbi = vb[i];
        int j_end = (i == 0) ? (m - 1) : m;
        for (int j = i + 2; j < j_end; ++j) {
            if ((vbi & vb[j]) && drow[verts[j]] == 1) {
                dc[i]++;
                dc[j]++;
            }
        }
    }
    double pa = 1.0, npa_lo = -1.0, pnr = 1.0, ps = 1.0;
    for (int idx = 0; idx < m; ++idx) {
        int is_sw = (bds[(idx - 1 + m) % m] != bds[idx]);
        int kv = kvs[idx];
        int d_c = dc[idx] < 4 ? dc[idx] : 4;
        double vm = (is_sw && kv >= 2) ? G->sw_m_hi[kv] : G->Fch_m_hi[kv][d_c];
        double vm_lo = (is_sw && kv >= 2) ? G->sw_m_lo[kv] : G->Fch_m_lo[kv][d_c];
        double vs = (is_sw && kv >= 2) ? G->sw_s_hi[kv] : G->Fch_s_hi[kv][d_c];
        pa = pa * vm;
        npa_lo = npa_lo * vm_lo;
        ps = ps * vs;
        if (idx > 0) pnr = pnr * vm;
    }
    *ca = pa;
    *neg_ca_lo = npa_lo;
    *cn = pnr;
    *cs = ps;
}

typedef struct {
    const ym_dfs_graph_c_t *G;
    int vpt, kv0, bA, bB, degA, target_m, use_exact_indep, v1;
    int16_t n2i_v[6];
    int16_t verts[16];
    int8_t  bds[16];
    int8_t  kvs[16];
    int32_t lids[16];
    int8_t  ss[16];
    uint64_t vis_bn[64];
    double Sf_row[6], Snr_row[6];
    double cle_i0, clnre_i0;
    int64_t count_hit;
} ym_dfs_ctx_c_t;

static void ym_dfs_recurse_c(ym_dfs_ctx_c_t *C, int depth, int s_prev, double w, double neg_w0) {
    const ym_dfs_graph_c_t *G = C->G;
    int rem = C->target_m - depth;
    int p0 = G->tr_off[s_prev], p1 = G->tr_off[s_prev + 1];
    int bd_prev = G->bd[s_prev];
    if (rem == 1) {
        int vpt = C->vpt, v1 = C->v1, bA = C->bA, bB = C->bB, degA = C->degA;
        for (int p = p0; p < p1; ++p) {
            int sn = G->tr_dst[p];
            if (G->v_vi[sn] != vpt) continue;
            if (G->u_vi[sn] == v1) continue;
            int bdn = G->bd[sn];
            if (bdn != bA && !(bB >= 0 && bdn == bB)) continue;
            int is_sw = (bdn != bd_prev);
            if (is_sw && ym_dfs_get_bit(C->vis_bn, G->bn_u[sn])) continue;
            if (bdn != bA && ym_dfs_get_bit(C->vis_bn, G->bn_v[sn])) continue;
            double wf = w * G->tr_step_hi[p];
            double wf0_lo = -(neg_w0 * G->tr_step0_lo[p]);
            C->bds[depth] = (int8_t)bdn;
            C->lids[depth] = G->lid[sn];
            C->ss[depth] = G->sp[sn];
            double ex = ym_dfs_best_indep_c(G, C->target_m, C->lids, C->ss, C->use_exact_indep);
            double ca, neg_ca_lo, cn, cs;
            ym_dfs_exact_ch_c(G, C->target_m, C->verts, C->bds, C->kvs, &ca, &neg_ca_lo, &cn, &cs);
            double neg_diff = neg_ca_lo + cs;
            if (neg_diff > 0.0) neg_diff = 0.0;
            double ta = (wf * ca + wf0_lo * neg_diff) * ex;
            double tn = wf * cn * ex;
            if (bdn == bA) {
                int16_t u_end = G->u_vi[sn];
                for (int j = 0; j < degA; ++j) {
                    if (C->n2i_v[j] == u_end) {
                        C->Sf_row[j] = C->Sf_row[j] + 0.5 * ta;
                        C->Snr_row[j] = C->Snr_row[j] + 0.5 * tn;
                        break;
                    }
                }
            }
            if (bB >= 0 && bdn == bB) {
                C->cle_i0 = C->cle_i0 + ta;
                C->clnre_i0 = C->clnre_i0 + tn;
            }
            C->count_hit++;
        }
        return;
    }
    const uint8_t *d_vpt = G->dist_tab + (size_t)C->vpt * (size_t)G->nV;
    int max_d = rem - 1;
    for (int p = p0; p < p1; ++p) {
        int sn = G->tr_dst[p];
        int vn = G->v_vi[sn];
        if (d_vpt[vn] > max_d) continue;
        int bn_v = G->bn_v[sn];
        if (ym_dfs_get_bit(C->vis_bn, bn_v)) continue;
        int bdn = G->bd[sn];
        int is_sw = (bdn != bd_prev);
        int bn_u = G->bn_u[sn];
        if (is_sw && ym_dfs_get_bit(C->vis_bn, bn_u)) continue;
        C->verts[depth + 1] = (int16_t)vn;
        C->bds[depth] = (int8_t)bdn;
        C->kvs[depth + 1] = G->kv[sn];
        C->lids[depth] = G->lid[sn];
        C->ss[depth] = G->sp[sn];
        ym_dfs_set_bit(C->vis_bn, bn_v);
        if (is_sw) ym_dfs_set_bit(C->vis_bn, bn_u);
        ym_dfs_recurse_c(C, depth + 1, sn, w * G->tr_step_hi[p], neg_w0 * G->tr_step0_lo[p]);
        ym_dfs_clr_bit(C->vis_bn, bn_v);
        if (is_sw) ym_dfs_clr_bit(C->vis_bn, bn_u);
    }
}

int ym_exact_cycles_dfs_batch_c(
    const ym_dfs_graph_c_t *G,
    const ym_dfs_task_c_t *tasks,
    int64_t t_begin,
    int64_t t_end,
    ym_dfs_accum_c_t *acc) {

    double lo64 = 0.0, hi64 = 0.0;
    float lo32 = 0.0f, hi32 = 0.0f;
    int neon_ok = 0;
    if (ym_directed_cpu_self_test_worker(&lo64, &hi64, &lo32, &hi32, &neon_ok) != 0) {
        acc->rounding_fail = 1;
        return -1;
    }

    if (fesetround(FE_UPWARD) != 0) {
        acc->rounding_fail = 1;
        return -2;
    }

    ym_dfs_ctx_c_t C;
    for (int64_t ti = t_begin; ti < t_end; ++ti) {
        const ym_dfs_task_c_t *tk = &tasks[ti];
        int s0 = tk->s0, p1 = tk->p1;
        int s1 = G->tr_dst[p1];
        int vn = G->v_vi[s1];
        int bdn = G->bd[s1];
        int bn_u = G->bn_u[s1], bn_v = G->bn_v[s1];
        int is_sw = (bdn != G->bd[s0]);
        if (G->dist_tab[(size_t)tk->vpt * (size_t)G->nV + (size_t)vn] > tk->target_m - 2) continue;

        memset(C.vis_bn, 0, sizeof(C.vis_bn));
        ym_dfs_set_bit(C.vis_bn, G->bn_u[s0]);
        ym_dfs_set_bit(C.vis_bn, G->bn_v[s0]);
        if (ym_dfs_get_bit(C.vis_bn, bn_v)) continue;
        if (is_sw && ym_dfs_get_bit(C.vis_bn, bn_u)) continue;
        ym_dfs_set_bit(C.vis_bn, bn_v);
        if (is_sw) ym_dfs_set_bit(C.vis_bn, bn_u);

        C.G = G;
        C.vpt = tk->vpt;
        C.kv0 = tk->kv0;
        C.bA = tk->bA;
        C.bB = tk->bB;
        C.degA = tk->degA;
        C.target_m = tk->target_m;
        C.use_exact_indep = tk->use_exact_indep;
        C.v1 = G->v_vi[s0];
        for (int j = 0; j < 6; ++j) C.n2i_v[j] = tk->n2i_v[j];
        C.verts[0] = (int16_t)tk->vpt;
        C.kvs[0] = (int8_t)tk->kv0;
        C.verts[1] = (int16_t)C.v1;
        C.bds[0] = G->bd[s0];
        C.kvs[1] = G->kv[s0];
        C.lids[0] = G->lid[s0];
        C.ss[0] = G->sp[s0];
        C.verts[2] = (int16_t)vn;
        C.bds[1] = (int8_t)bdn;
        C.kvs[2] = G->kv[s1];
        C.lids[1] = G->lid[s1];
        C.ss[1] = G->sp[s1];

        for (int j = 0; j < 6; ++j) { C.Sf_row[j] = 0.0; C.Snr_row[j] = 0.0; }
        C.cle_i0 = 0.0;
        C.clnre_i0 = 0.0;
        C.count_hit = 0;

        double w1 = G->w_edge_hi[s0] * G->tr_step_hi[p1];
        double nw1 = (-G->w_edge_lo[s0]) * G->tr_step0_lo[p1];
        ym_dfs_recurse_c(&C, 2, s1, w1, nw1);

        int vt = tk->vt, i0 = tk->i0, degA = tk->degA;
        for (int j = 0; j < degA; ++j) {
            acc->Sf[vt][i0 * degA + j] = acc->Sf[vt][i0 * degA + j] + C.Sf_row[j];
            acc->Snr[vt][i0 * degA + j] = acc->Snr[vt][i0 * degA + j] + C.Snr_row[j];
        }
        acc->cle[vt][i0] = acc->cle[vt][i0] + C.cle_i0;
        acc->clnre[vt][i0] = acc->clnre[vt][i0] + C.clnre_i0;
        acc->hits += C.count_hit;
    }

    fesetround(FE_TONEAREST);
    return 0;
}

void ym_sum_upward_f64_c(int32_t n, double *dst, const double *src) {
    fesetround(FE_UPWARD);
    for (int32_t i = 0; i < n; ++i) {
        dst[i] = dst[i] + src[i];
    }
    fesetround(FE_TONEAREST);
}

double ym_reduce_sum_directed_f64_c(int32_t n, int32_t rmode, const double *arr) {
    ym_set_rmode(rmode);
    double acc = 0.0;
    for (int32_t i = 0; i < n; ++i) {
        acc = acc + arr[i];
    }
    fesetround(FE_TONEAREST);
    return acc;
}

void ym_slab_spmm_range_f32(
    int32_t row_start, int32_t row_end,
    int32_t n_cols, int32_t rmode,
    const int32_t *indptr, const int32_t *indices,
    const float *data, const int16_t *gp_idx,
    const int16_t *inv_slot_tbl,
    const uint32_t *active_in, uint32_t *active_out,
    const float *V, float *Vn) {

    ym_set_rmode(rmode);
    float acc[2304] __attribute__((aligned(64)));

    for (int32_t row = row_start; row < row_end; ++row) {
        int32_t p0 = indptr[row];
        int32_t p1 = indptr[row + 1];
        int touched = 0;

        for (int32_t p = p0; p < p1; ++p) {
            int32_t src_row = indices[p];
            if (active_in && !((active_in[src_row >> 5] >> (src_row & 31)) & 1u)) {
                continue;
            }
            float w = data[p];
            if (w == 0.0f) continue;

            const float *src = V + (size_t)src_row * (size_t)n_cols;
            const int16_t *invp = inv_slot_tbl + (size_t)gp_idx[p] * (size_t)n_cols;

            if (!touched) {
                memset(acc, 0, (size_t)n_cols * sizeof(float));
                touched = 1;
            }
#if YM_HAS_NEON
            float32x4_t vw = vdupq_n_f32(w);
            int32_t c = 0;
            for (; c + 3 < n_cols; c += 4) {
                float tmp[4] = {src[invp[c]], src[invp[c + 1]], src[invp[c + 2]], src[invp[c + 3]]};
                float32x4_t vx = vld1q_f32(tmp);
                float32x4_t va = vld1q_f32(acc + c);
                vst1q_f32(acc + c, vaddq_f32(va, vmulq_f32(vw, vx)));
            }
            for (; c < n_cols; ++c) {
                acc[c] = acc[c] + w * src[invp[c]];
            }
#else
            for (int32_t c = 0; c < n_cols; ++c) {
                acc[c] = acc[c] + w * src[invp[c]];
            }
#endif
        }

        float *dst = Vn + (size_t)row * (size_t)n_cols;
        if (!touched) {
            memset(dst, 0, (size_t)n_cols * sizeof(float));
        } else {
            int nz = 0;
            for (int32_t c = 0; c < n_cols; ++c) {
                dst[c] = acc[c];
                if (acc[c] != 0.0f) nz = 1;
            }
            if (nz && active_out) {
                active_out[row >> 5] |= (1u << (row & 31));
            }
        }
    }
    fesetround(FE_TONEAREST);
}

void ym_slab_max_ratio_split_upward_f32(
    int32_t n_rows, int32_t n_cols, int32_t split_c,
    const float *V, const double *u,
    double *alpha_0_out, double *alpha_oth_out) {
    fesetround(FE_UPWARD);
    double mx0 = 0.0, mx1 = 0.0;
    for (int32_t row = 0; row < n_rows; ++row) {
        const float *vr = V + (size_t)row * (size_t)n_cols;
        float r0 = 0.0f, r1 = 0.0f;
        for (int32_t c = 0; c < split_c; ++c) {
            if (vr[c] > r0) r0 = vr[c];
        }
        for (int32_t c = split_c; c < n_cols; ++c) {
            if (vr[c] > r1) r1 = vr[c];
        }
        if (r0 > 0.0f) {
            double rat = (u[row] > 0.0) ? (((double)r0) / u[row]) : INFINITY;
            if (rat > mx0) mx0 = rat;
        }
        if (r1 > 0.0f) {
            double rat = (u[row] > 0.0) ? (((double)r1) / u[row]) : INFINITY;
            if (rat > mx1) mx1 = rat;
        }
    }
    fesetround(FE_TONEAREST);
    if (alpha_0_out) *alpha_0_out = mx0;
    if (alpha_oth_out) *alpha_oth_out = mx1;
}
