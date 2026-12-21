/*
 * iv_kernel.c — Minimal Auditable IEEE-754 Hardware Outward-Rounded Interval Kernel
 * =================================================================================
 * Strictly isolated C11 translation unit for the standalone computer-assisted
 * proof verifier of the 4D Wilson SU(2) vs U(1) separation theorem.
 *
 * Compile with:
 *   cc -O2 -ffp-contract=off -frounding-math -fno-fast-math -fno-associative-math \
 *      -shared -fPIC -o libiv_kernel.so iv_kernel.c -lm
 *
 * All interval primitives execute with hardware FE_UPWARD rounding active and use
 * exact IEEE-754 sign-negation (-fl_up((-a) op (-b)) = fl_down(a op b)) for lower
 * endpoints, avoiding per-operation fesetround() overhead while preserving strict
 * mathematical enclosure [lo, hi] for every single addition, subtraction,
 * multiplication, division, and tensor contraction.
 */

#include <fenv.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#pragma STDC FENV_ACCESS ON

static inline double dmax2(double a, double b) { return a > b ? a : b; }
static inline double dmax4(double a, double b, double c, double d) {
    return dmax2(dmax2(a, b), dmax2(c, d));
}

/* Under FE_UPWARD: outward-rounded interval addition [alo, ahi] + [blo, bhi]. */
static inline void iv_add_up(double alo, double ahi, double blo, double bhi,
                             double *rlo, double *rhi) {
    double nlo = (-alo) + (-blo);
    *rlo = -nlo;
    *rhi = ahi + bhi;
}

/* Under FE_UPWARD: outward-rounded interval subtraction [alo, ahi] - [blo, bhi]. */
static inline void iv_sub_up(double alo, double ahi, double blo, double bhi,
                             double *rlo, double *rhi) {
    double nlo = (-alo) + bhi;
    *rlo = -nlo;
    *rhi = ahi + (-blo);
}

/* Under FE_UPWARD: outward-rounded interval multiplication [alo, ahi] * [blo, bhi]. */
static inline void iv_mul_up(double alo, double ahi, double blo, double bhi,
                             double *rlo, double *rhi) {
    double nalo = -alo;
    double nahi = -ahi;
    double nlo = dmax4(nalo * blo, nalo * bhi, nahi * blo, nahi * bhi);
    double hi  = dmax4(alo  * blo, alo  * bhi, ahi  * blo, ahi  * bhi);
    *rlo = -nlo;
    *rhi = hi;
}

/* Under FE_UPWARD: outward-rounded interval accumulate acc += a * b. */
static inline void iv_fma_up(double *acclo, double *acchi,
                             double alo, double ahi, double blo, double bhi) {
    double plo, phi;
    iv_mul_up(alo, ahi, blo, bhi, &plo, &phi);
    iv_add_up(*acclo, *acchi, plo, phi, acclo, acchi);
}

/* Hardware directed-rounding self-test: verifies FE_DOWNWARD, FE_UPWARD, and
 * interval multiplication enclosure on this exact CPU/compiler build.
 * Returns 0 on PASS, nonzero error code on FAIL. */
int iv_selftest(void) {
    volatile double one = 1.0;
    volatile double tiny = 1e-17;
    volatile double three = 3.0;
    volatile double m_one = -1.0;

    if (fesetround(FE_DOWNWARD) != 0) return -1;
    double d_dn = one + tiny;
    double neg_dn = m_one - tiny;
    double third_dn = one / three;

    if (fesetround(FE_UPWARD) != 0) { fesetround(FE_TONEAREST); return -2; }
    double d_up = one + tiny;
    double neg_up = m_one - tiny;
    double third_up = one / three;

    double prod_lo = 0.0, prod_hi = 0.0;
    iv_mul_up(third_dn, third_up, 3.0, 3.0, &prod_lo, &prod_hi);

    double nprod_lo = 0.0, nprod_hi = 0.0;
    iv_mul_up(-third_up, -third_dn, 3.0, 3.0, &nprod_lo, &nprod_hi);

    fesetround(FE_TONEAREST);

    if (d_dn != 1.0) return -3;
    if (d_up != nextafter(1.0, INFINITY)) return -4;
    if (neg_up != -1.0) return -5;
    if (neg_dn != nextafter(-1.0, -INFINITY)) return -6;
    if (!(third_dn < third_up)) return -7;
    if (!(prod_lo <= 1.0 && 1.0 <= prod_hi && prod_lo < prod_hi)) return -8;
    if (!(nprod_lo <= -1.0 && -1.0 <= nprod_hi && nprod_lo < nprod_hi)) return -9;
    return 0;
}

/* Rigorous outward-rounded sqrt([lo, hi]) for intervals with hi >= 0 (clamps lo at 0). */
void iv_sqrt_scalar(double lo, double hi, double *rlo, double *rhi) {
    double cl = lo > 0.0 ? lo : 0.0;
    double ch = hi > 0.0 ? hi : 0.0;
    fesetround(FE_DOWNWARD);
    *rlo = sqrt(cl);
    fesetround(FE_UPWARD);
    *rhi = sqrt(ch);
    fesetround(FE_TONEAREST);
}

/* Elementwise c = a + b */
void iv_add_arr(size_t n,
                const double *alo, const double *ahi,
                const double *blo, const double *bhi,
                double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_add_up(alo[i], ahi[i], blo[i], bhi[i], &clo[i], &chi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Elementwise c = a - b */
void iv_sub_arr(size_t n,
                const double *alo, const double *ahi,
                const double *blo, const double *bhi,
                double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_sub_up(alo[i], ahi[i], blo[i], bhi[i], &clo[i], &chi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Elementwise c = a * b */
void iv_mul_arr(size_t n,
                const double *alo, const double *ahi,
                const double *blo, const double *bhi,
                double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_mul_up(alo[i], ahi[i], blo[i], bhi[i], &clo[i], &chi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Elementwise c += a * b */
void iv_mul_add_arr(size_t n,
                    const double *alo, const double *ahi,
                    const double *blo, const double *bhi,
                    double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_fma_up(&clo[i], &chi[i], alo[i], ahi[i], blo[i], bhi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Elementwise c += s * a where s = [slo, shi] is a scalar interval */
void iv_axpy_arr(size_t n, double slo, double shi,
                 const double *alo, const double *ahi,
                 double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_fma_up(&clo[i], &chi[i], slo, shi, alo[i], ahi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Elementwise c = s * a where s = [slo, shi] is a scalar interval */
void iv_scale_arr(size_t n, double slo, double shi,
                  const double *alo, const double *ahi,
                  double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_mul_up(slo, shi, alo[i], ahi[i], &clo[i], &chi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Elementwise c = s + a where s = [slo, shi] is a scalar interval */
void iv_shift_arr(size_t n, double slo, double shi,
                  const double *alo, const double *ahi,
                  double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < n; ++i) {
        iv_add_up(slo, shi, alo[i], ahi[i], &clo[i], &chi[i]);
    }
    fesetround(FE_TONEAREST);
}

/* Dot product sum_{i=0}^{n-1} a[i] * b[i] */
void iv_dot(size_t n,
            const double *alo, const double *ahi,
            const double *blo, const double *bhi,
            double *rlo, double *rhi) {
    fesetround(FE_UPWARD);
    double slo = 0.0, shi = 0.0;
    for (size_t i = 0; i < n; ++i) {
        iv_fma_up(&slo, &shi, alo[i], ahi[i], blo[i], bhi[i]);
    }
    *rlo = slo;
    *rhi = shi;
    fesetround(FE_TONEAREST);
}

/* Triple dot product sum_{i=0}^{n-1} a[i] * b[i] * c[i] */
void iv_dot3(size_t n,
             const double *alo, const double *ahi,
             const double *blo, const double *bhi,
             const double *clo, const double *chi,
             double *rlo, double *rhi) {
    fesetround(FE_UPWARD);
    double slo = 0.0, shi = 0.0;
    for (size_t i = 0; i < n; ++i) {
        double tlo, thi;
        iv_mul_up(alo[i], ahi[i], blo[i], bhi[i], &tlo, &thi);
        iv_fma_up(&slo, &shi, tlo, thi, clo[i], chi[i]);
    }
    *rlo = slo;
    *rhi = shi;
    fesetround(FE_TONEAREST);
}

/* Matrix-vector product y = A x, A is m x n row-major */
void iv_matvec(size_t m, size_t n,
               const double *Alo, const double *Ahi,
               const double *xlo, const double *xhi,
               double *ylo, double *yhi) {
    fesetround(FE_UPWARD);
    for (size_t i = 0; i < m; ++i) {
        double slo = 0.0, shi = 0.0;
        const double *rlo = Alo + i * n;
        const double *rhi = Ahi + i * n;
        for (size_t j = 0; j < n; ++j) {
            iv_fma_up(&slo, &shi, rlo[j], rhi[j], xlo[j], xhi[j]);
        }
        ylo[i] = slo;
        yhi[i] = shi;
    }
    fesetround(FE_TONEAREST);
}

/* Exact CG multiplication c[k] = sum_{|i-j|<=k<=i+j, i+j+k even} a[i] * b[j] */
void iv_cg_mul(int DMAX,
               const double *alo, const double *ahi,
               const double *blo, const double *bhi,
               double *clo, double *chi) {
    fesetround(FE_UPWARD);
    for (int k = 0; k < DMAX; ++k) { clo[k] = 0.0; chi[k] = 0.0; }
    for (int i = 0; i < DMAX; ++i) {
        if (alo[i] == 0.0 && ahi[i] == 0.0) continue;
        for (int j = 0; j < DMAX; ++j) {
            if (blo[j] == 0.0 && bhi[j] == 0.0) continue;
            double plo, phi;
            iv_mul_up(alo[i], ahi[i], blo[j], bhi[j], &plo, &phi);
            int k0 = i >= j ? i - j : j - i;
            int k1 = i + j < DMAX - 1 ? i + j : DMAX - 1;
            for (int k = k0; k <= k1; k += 2) {
                iv_add_up(clo[k], chi[k], plo, phi, &clo[k], &chi[k]);
            }
        }
    }
    fesetround(FE_TONEAREST);
}

/* Outward-rounded K_4 6-edge contraction over all N_nz nonzero Wigner 6j^2 tuples:
 * G_lo, G_hi have shape (B, 6, DMAX); nz_idx has shape (N_nz, 6); w_lo, w_hi have shape (N_nz,).
 * Computes out[b] = sum_{t=0}^{N_nz-1} w[t] * prod_{k=0}^5 G[b, k, nz_idx[t, k]]. */
void iv_k4_contract_batch(int B, int N_nz, int DMAX,
                          const double *w_lo, const double *w_hi,
                          const int32_t *nz_idx,
                          const double *G_lo, const double *G_hi,
                          double *out_lo, double *out_hi) {
    fesetround(FE_UPWARD);
    const int stride_b = 6 * DMAX;
    for (int b = 0; b < B; ++b) {
        const double *g0_lo = G_lo + b * stride_b;
        const double *g0_hi = G_hi + b * stride_b;
        const double *g1_lo = g0_lo + DMAX;
        const double *g1_hi = g0_hi + DMAX;
        const double *g2_lo = g1_lo + DMAX;
        const double *g2_hi = g1_hi + DMAX;
        const double *g3_lo = g2_lo + DMAX;
        const double *g3_hi = g2_hi + DMAX;
        const double *g4_lo = g3_lo + DMAX;
        const double *g4_hi = g3_hi + DMAX;
        const double *g5_lo = g4_lo + DMAX;
        const double *g5_hi = g4_hi + DMAX;

        double acc_lo = 0.0, acc_hi = 0.0;
        for (int t = 0; t < N_nz; ++t) {
            const int32_t *idx = nz_idx + 6 * t;
            int i0 = idx[0], i1 = idx[1], i2 = idx[2], i3 = idx[3], i4 = idx[4], i5 = idx[5];
            if ((g0_lo[i0] == 0.0 && g0_hi[i0] == 0.0) ||
                (g1_lo[i1] == 0.0 && g1_hi[i1] == 0.0) ||
                (g2_lo[i2] == 0.0 && g2_hi[i2] == 0.0) ||
                (g3_lo[i3] == 0.0 && g3_hi[i3] == 0.0) ||
                (g4_lo[i4] == 0.0 && g4_hi[i4] == 0.0) ||
                (g5_lo[i5] == 0.0 && g5_hi[i5] == 0.0)) continue;
            double plo, phi, tlo, thi;
            iv_mul_up(w_lo[t], w_hi[t], g0_lo[i0], g0_hi[i0], &plo, &phi);
            iv_mul_up(plo, phi, g1_lo[i1], g1_hi[i1], &tlo, &thi);
            iv_mul_up(tlo, thi, g2_lo[i2], g2_hi[i2], &plo, &phi);
            iv_mul_up(plo, phi, g3_lo[i3], g3_hi[i3], &tlo, &thi);
            iv_mul_up(tlo, thi, g4_lo[i4], g4_hi[i4], &plo, &phi);
            iv_fma_up(&acc_lo, &acc_hi, plo, phi, g5_lo[i5], g5_hi[i5]);
        }
        out_lo[b] = acc_lo;
        out_hi[b] = acc_hi;
    }
    fesetround(FE_TONEAREST);
}

/* Outward-rounded K_3 spin projection on axis k (0, 1, or 2):
 * Given K3_wt (M x M x M), W (M x M x M), ch (DMAX x M), computes for j=1..DMAX-1:
 *   out[j-1] = sum_{idx_k} ch[j, idx_k] * (sum_{other two axes} K3_wt * W). */
void iv_k3_int_spins_axis(int M, int DMAX, int axis,
                          const double *ch_lo, const double *ch_hi,
                          const double *K3_lo, const double *K3_hi,
                          const double *W_lo, const double *W_hi,
                          double *out_lo, double *out_hi) {
    fesetround(FE_UPWARD);
    double marg_lo[64], marg_hi[64];
    for (int i = 0; i < M; ++i) { marg_lo[i] = 0.0; marg_hi[i] = 0.0; }
    for (int a = 0; a < M; ++a) {
        for (int b = 0; b < M; ++b) {
            size_t base = ((size_t)a * M + b) * M;
            for (int c = 0; c < M; ++c) {
                size_t idx = base + c;
                int slot = (axis == 0) ? a : ((axis == 1) ? b : c);
                iv_fma_up(&marg_lo[slot], &marg_hi[slot],
                          K3_lo[idx], K3_hi[idx], W_lo[idx], W_hi[idx]);
            }
        }
    }
    for (int j = 1; j < DMAX; ++j) {
        double slo = 0.0, shi = 0.0;
        const double *rlo = ch_lo + (size_t)j * M;
        const double *rhi = ch_hi + (size_t)j * M;
        for (int c = 0; c < M; ++c) {
            iv_fma_up(&slo, &shi, rlo[c], rhi[c], marg_lo[c], marg_hi[c]);
        }
        out_lo[j - 1] = slo;
        out_hi[j - 1] = shi;
    }
    fesetround(FE_TONEAREST);
}

/* Outward-rounded K_3 variance / std enclosure:
 * Computes m1 = sum K3_wt * W, m2 = sum K3_wt * W^2, and returns
 * std in [std_lo, std_hi] = sqrt(max(0, m2 - m1^2)). */
void iv_k3_std(size_t N,
               const double *K3_lo, const double *K3_hi,
               const double *W_lo, const double *W_hi,
               double *std_lo, double *std_hi) {
    fesetround(FE_UPWARD);
    double m1_lo = 0.0, m1_hi = 0.0;
    double m2_lo = 0.0, m2_hi = 0.0;
    for (size_t i = 0; i < N; ++i) {
        double wlo = W_lo[i], whi = W_hi[i];
        double klo = K3_lo[i], khi = K3_hi[i];
        iv_fma_up(&m1_lo, &m1_hi, klo, khi, wlo, whi);
        double sq_lo, sq_hi;
        iv_mul_up(wlo, whi, wlo, whi, &sq_lo, &sq_hi);
        if (sq_lo < 0.0) sq_lo = 0.0; /* exact square is >= 0 */
        iv_fma_up(&m2_lo, &m2_hi, klo, khi, sq_lo, sq_hi);
    }
    double m1sq_lo, m1sq_hi;
    iv_mul_up(m1_lo, m1_hi, m1_lo, m1_hi, &m1sq_lo, &m1sq_hi);
    if (m1sq_lo < 0.0) m1sq_lo = 0.0;
    double var_lo, var_hi;
    iv_sub_up(m2_lo, m2_hi, m1sq_lo, m1sq_hi, &var_lo, &var_hi);
    fesetround(FE_TONEAREST);
    iv_sqrt_scalar(var_lo, var_hi, std_lo, std_hi);
}

/* Outward-rounded 3-slot tensor contraction:
 * out[s] = sum_{i,j,k} T[s,i,j,k] * v1[i] * v2[j] * v3[k], T shape (S, D, D, D). */
void iv_einsum3(int S, int D,
                const double *T_lo, const double *T_hi,
                const double *v1_lo, const double *v1_hi,
                const double *v2_lo, const double *v2_hi,
                const double *v3_lo, const double *v3_hi,
                double *out_lo, double *out_hi) {
    fesetround(FE_UPWARD);
    int D2 = D * D, D3 = D * D * D;
    for (int s = 0; s < S; ++s) {
        const double *Ts_lo = T_lo + s * D3;
        const double *Ts_hi = T_hi + s * D3;
        double alo = 0.0, ahi = 0.0;
        for (int i = 0; i < D; ++i) {
            if (v1_lo[i] == 0.0 && v1_hi[i] == 0.0) continue;
            for (int j = 0; j < D; ++j) {
                if (v2_lo[j] == 0.0 && v2_hi[j] == 0.0) continue;
                double p12_lo, p12_hi;
                iv_mul_up(v1_lo[i], v1_hi[i], v2_lo[j], v2_hi[j], &p12_lo, &p12_hi);
                int off = i * D2 + j * D;
                for (int k = 0; k < D; ++k) {
                    if (v3_lo[k] == 0.0 && v3_hi[k] == 0.0) continue;
                    double p123_lo, p123_hi;
                    iv_mul_up(p12_lo, p12_hi, v3_lo[k], v3_hi[k], &p123_lo, &p123_hi);
                    iv_fma_up(&alo, &ahi, Ts_lo[off + k], Ts_hi[off + k], p123_lo, p123_hi);
                }
            }
        }
        out_lo[s] = alo;
        out_hi[s] = ahi;
    }
    fesetround(FE_TONEAREST);
}

/* Outward-rounded 3-slot matrix-vector contraction:
 * out[s] = sum_{i,j,k} T[s,i,j,k] * M12[i,j] * v3[k], T shape (S, D, D, D). */
void iv_einsum3_mat(int S, int D,
                    const double *T_lo, const double *T_hi,
                    const double *M12_lo, const double *M12_hi,
                    const double *v3_lo, const double *v3_hi,
                    double *out_lo, double *out_hi) {
    fesetround(FE_UPWARD);
    int D2 = D * D, D3 = D * D * D;
    for (int s = 0; s < S; ++s) {
        const double *Ts_lo = T_lo + s * D3;
        const double *Ts_hi = T_hi + s * D3;
        double alo = 0.0, ahi = 0.0;
        for (int ij = 0; ij < D2; ++ij) {
            if (M12_lo[ij] == 0.0 && M12_hi[ij] == 0.0) continue;
            int off = ij * D;
            for (int k = 0; k < D; ++k) {
                if (v3_lo[k] == 0.0 && v3_hi[k] == 0.0) continue;
                double p_lo, p_hi;
                iv_mul_up(M12_lo[ij], M12_hi[ij], v3_lo[k], v3_hi[k], &p_lo, &p_hi);
                iv_fma_up(&alo, &ahi, Ts_lo[off + k], Ts_hi[off + k], p_lo, p_hi);
            }
        }
        out_lo[s] = alo;
        out_hi[s] = ahi;
    }
    fesetround(FE_TONEAREST);
}

/* Outward-rounded 4-slot matrix-matrix contraction:
 * out[o] = sum_{a,b,c,d} T[o,a,b,c,d] * M01[a,b] * M23[c,d], T shape (O, D, D, D, D). */
void iv_einsum4_mat2(int O, int D,
                     const double *T_lo, const double *T_hi,
                     const double *M01_lo, const double *M01_hi,
                     const double *M23_lo, const double *M23_hi,
                     double *out_lo, double *out_hi) {
    fesetround(FE_UPWARD);
    int D2 = D * D, D4 = D2 * D2;
    for (int o = 0; o < O; ++o) {
        const double *To_lo = T_lo + o * D4;
        const double *To_hi = T_hi + o * D4;
        double alo = 0.0, ahi = 0.0;
        for (int ab = 0; ab < D2; ++ab) {
            if (M01_lo[ab] == 0.0 && M01_hi[ab] == 0.0) continue;
            int off = ab * D2;
            for (int cd = 0; cd < D2; ++cd) {
                if (M23_lo[cd] == 0.0 && M23_hi[cd] == 0.0) continue;
                double p_lo, p_hi;
                iv_mul_up(M01_lo[ab], M01_hi[ab], M23_lo[cd], M23_hi[cd], &p_lo, &p_hi);
                iv_fma_up(&alo, &ahi, To_lo[off + cd], To_hi[off + cd], p_lo, p_hi);
            }
        }
        out_lo[o] = alo;
        out_hi[o] = ahi;
    }
    fesetround(FE_TONEAREST);
}

/* Outward-rounded outer product accumulate: M[i,j] += a[i] * b[j] */
void iv_outer_add(int D,
                  const double *alo, const double *ahi,
                  const double *blo, const double *bhi,
                  double *Mlo, double *Mhi) {
    fesetround(FE_UPWARD);
    for (int i = 0; i < D; ++i) {
        if (alo[i] == 0.0 && ahi[i] == 0.0) continue;
        for (int j = 0; j < D; ++j) {
            if (blo[j] == 0.0 && bhi[j] == 0.0) continue;
            iv_fma_up(&Mlo[i * D + j], &Mhi[i * D + j], alo[i], ahi[i], blo[j], bhi[j]);
        }
    }
    fesetround(FE_TONEAREST);
}
