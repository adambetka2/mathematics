/*
 * ym_transfer_metal.mm — Apple Silicon Metal GPU 1-SIMD-Group Equivariant SpMM Engine
 * ====================================================================================
 * Compiles MSL shaders at runtime with MTLMathModeSafe (strict IEEE-754 RN)
 * so ZERO Xcode MetalToolchain download is required.
 *
 * Key optimizations on Apple Silicon Unified Memory (empirically tuned on M1 Pro):
 *   1. 1-SIMD-Group (32 threads) per orbit row, 6 columns/thread (192 cols total):
 *      - Eliminates 6x redundant CSR/control instructions & cross-SIMD sync vs 192-thread TGs;
 *      - Each thread maintains 6 register accumulators (a0..a5), giving 6x memory ILP;
 *      - N_0-coset 8-wide permutation ordering keeps every 32-thread load/store across
 *        4 aligned 8-float blocks (128 bytes = 1 exact Apple GPU cacheline, 100% coalesced);
 *      - Compact uint8_t permutation table (144 KB total, half of int16_t) stays resident in L2;
 *      - Zero threadgroup barriers in SpMM and zero threadgroup barriers in final projection!
 *   2. Zero-copy MTLResourceStorageModeShared buffers for V, Vn, CSR, perms, readouts.
 *   3. Uniform active-row bitmask skips empty source rows in early steps (m = 8..17)
 *      and disables active_out atomics & blits completely once dense (m >= 17).
 *   4. Register-only Knuth TwoSum compensated float2 GPU readouts (512 threadgroups,
 *      uniform switch(ec) over 9 register float2 pairs — zero thread-local spill!).
 *   5. Rigorous nonnegative ULP-directed + FTZ-safe rounding:
 *      - cert_hi: fma(w, v, acc) -> clamp up to FLT_MIN if subnormal/0, else bits + 1u
 *      - cert_lo: fma(w, v, acc) -> 0.0f if <= FLT_MIN, else bits - 1u
 *      Provably bounds the exact real sum for all nonnegative floats, even under FTZ!
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "ymcore/ym_transfer.hpp"
#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace ymcore {

static NSString *const kMetalSpmmSrc = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct StepParams {
    uint n_rows;
    uint st_p;
    uint use_active_in;
    uint use_active_out;
    uint readout_slot;
};

// Runtime self-test verifying strict IEEE-754 RN + ULP-directed & FTZ-safe bounds
kernel void self_test_rounding(device float *out [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    if (tid != 0) return;
    float a = 1.0f;
    float b = 1e-9f;
    float r = fma(1.0f, b, a);
    uint bits = as_type<uint>(r);
    float hi = (bits < 0x00800000u) ? as_type<float>(0x00800000u)
                                    : ((bits < 0x7f800000u) ? as_type<float>(bits + 1u) : r);
    float lo = (bits <= 0x00800000u) ? 0.0f : as_type<float>(bits - 1u);

    float tiny = fma(1e-25f, 1e-20f, 0.0f);
    uint tbits = as_type<uint>(tiny);
    float tiny_hi = (tbits < 0x00800000u) ? as_type<float>(0x00800000u) : as_type<float>(tbits + 1u);
    float tiny_lo = (tbits <= 0x00800000u) ? 0.0f : as_type<float>(tbits - 1u);

    out[0] = r;
    out[1] = hi;
    out[2] = lo;
    out[3] = tiny_hi;
    out[4] = tiny_lo;
}

inline float acc_explore(float a, float w, float v) {
    return fma(w, v, a);
}

inline float acc_cert_hi(float a, float w, float v) {
    if (v > 0.0f) {
        float r = fma(w, v, a);
        uint bits = as_type<uint>(r);
        return (bits < 0x00800000u) ? as_type<float>(0x00800000u)
                                    : ((bits < 0x7f800000u) ? as_type<float>(bits + 1u) : r);
    }
    return a;
}

inline float acc_cert_lo(float a, float w, float v) {
    if (v > 0.0f) {
        float r = fma(w, v, a);
        uint bits = as_type<uint>(r);
        return (bits <= 0x00800000u) ? 0.0f : as_type<float>(bits - 1u);
    }
    return a;
}

#define DEFINE_SPMM32_KERNEL(NAME, ACC_FN, W_SKIP_COND, NZ_EXPR) \
kernel void NAME( \
    device const int    *indptr     [[buffer(0)]], \
    device const int    *indices    [[buffer(1)]], \
    device const float  *data       [[buffer(2)]], \
    device const short  *ep_base    [[buffer(3)]], \
    device const uchar  *perms      [[buffer(4)]], \
    device const uint   *active_in  [[buffer(5)]], \
    device atomic_uint  *active_out [[buffer(6)]], \
    device const float  *V          [[buffer(7)]], \
    device float        *Vn         [[buffer(8)]], \
    constant StepParams &P          [[buffer(9)]], \
    uint row   [[threadgroup_position_in_grid]], \
    uint c     [[thread_position_in_threadgroup]]) \
{ \
    if (row >= P.n_rows) return; \
    int p0 = indptr[row]; \
    int p1 = indptr[row + 1]; \
    float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f, a4 = 0.0f, a5 = 0.0f; \
    for (int p = p0; p < p1; ++p) { \
        int src = indices[p]; \
        if (P.use_active_in && !((active_in[src >> 5] >> (src & 31)) & 1u)) continue; \
        float w = data[p]; \
        if (W_SKIP_COND) continue; \
        uint pid = uint(int(ep_base[p]) ^ int(P.st_p)); \
        ulong base = ulong(src) * 192ul; \
        if (pid < 2u) { \
            a0 = ACC_FN(a0, w, V[base + c +   0u]); \
            a1 = ACC_FN(a1, w, V[base + c +  32u]); \
            a2 = ACC_FN(a2, w, V[base + c +  64u]); \
            a3 = ACC_FN(a3, w, V[base + c +  96u]); \
            a4 = ACC_FN(a4, w, V[base + c + 128u]); \
            a5 = ACC_FN(a5, w, V[base + c + 160u]); \
        } else { \
            uint pb = pid * 192u; \
            a0 = ACC_FN(a0, w, V[base + uint(perms[pb + c +   0u])]); \
            a1 = ACC_FN(a1, w, V[base + uint(perms[pb + c +  32u])]); \
            a2 = ACC_FN(a2, w, V[base + uint(perms[pb + c +  64u])]); \
            a3 = ACC_FN(a3, w, V[base + uint(perms[pb + c +  96u])]); \
            a4 = ACC_FN(a4, w, V[base + uint(perms[pb + c + 128u])]); \
            a5 = ACC_FN(a5, w, V[base + uint(perms[pb + c + 160u])]); \
        } \
    } \
    ulong ob = ulong(row) * 192ul; \
    Vn[ob + c +   0u] = a0; \
    Vn[ob + c +  32u] = a1; \
    Vn[ob + c +  64u] = a2; \
    Vn[ob + c +  96u] = a3; \
    Vn[ob + c + 128u] = a4; \
    Vn[ob + c + 160u] = a5; \
    if (P.use_active_out) { \
        bool nz = (NZ_EXPR); \
        if (simd_any(nz) && c == 0u) { \
            atomic_fetch_or_explicit(&active_out[row >> 5], 1u << (row & 31), memory_order_relaxed); \
        } \
    } \
}

DEFINE_SPMM32_KERNEL(spmm_32_explore, acc_explore, w == 0.0f,
                     (a0 != 0.0f || a1 != 0.0f || a2 != 0.0f || a3 != 0.0f || a4 != 0.0f || a5 != 0.0f))
DEFINE_SPMM32_KERNEL(spmm_32_cert_hi, acc_cert_hi, w <= 0.0f,
                     (a0 > 0.0f || a1 > 0.0f || a2 > 0.0f || a3 > 0.0f || a4 > 0.0f || a5 > 0.0f))
DEFINE_SPMM32_KERNEL(spmm_32_cert_lo, acc_cert_lo, w <= 0.0f,
                     (a0 > 0.0f || a1 > 0.0f || a2 > 0.0f || a3 > 0.0f || a4 > 0.0f || a5 > 0.0f))

// Register-resident Knuth TwoSum compensated float2 partial readout (zero thread-local spill!)
inline float2 twosum_add(float2 s, float x) {
    float t = s.x + x;
    float v = t - s.x;
    float e = (s.x - (t - v)) + (x - v);
    float c = s.y + e;
    float hi = t + c;
    float lo = c - (hi - t);
    return float2(hi, lo);
}

kernel void readout_9x192_twosum(
    device const int   *ec_of_row  [[buffer(0)]],
    device const float *V          [[buffer(1)]],
    device float2      *partials   [[buffer(2)]],
    constant StepParams &P         [[buffer(3)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint n_tg  [[threadgroups_per_grid]],
    uint c     [[thread_position_in_threadgroup]])
{
    uint chunk = (P.n_rows + n_tg - 1u) / n_tg;
    uint r0 = tg_id * chunk;
    uint r1 = min(P.n_rows, r0 + chunk);

    float2 a0 = float2(0.0f), a1 = float2(0.0f), a2 = float2(0.0f);
    float2 a3 = float2(0.0f), a4 = float2(0.0f), a5 = float2(0.0f);
    float2 a6 = float2(0.0f), a7 = float2(0.0f), a8 = float2(0.0f);

    for (uint r = r0; r < r1; ++r) {
        int ec = ec_of_row[r];
        float v = V[ulong(r) * 192ul + ulong(c)];
        if (v != 0.0f) {
            switch (ec) {
                case 0: a0 = twosum_add(a0, v); break;
                case 1: a1 = twosum_add(a1, v); break;
                case 2: a2 = twosum_add(a2, v); break;
                case 3: a3 = twosum_add(a3, v); break;
                case 4: a4 = twosum_add(a4, v); break;
                case 5: a5 = twosum_add(a5, v); break;
                case 6: a6 = twosum_add(a6, v); break;
                case 7: a7 = twosum_add(a7, v); break;
                default: a8 = twosum_add(a8, v); break;
            }
        }
    }

    ulong base = (ulong(P.readout_slot) * ulong(n_tg) + ulong(tg_id)) * (9ul * 192ul);
    partials[base + 0ul * 192ul + ulong(c)] = a0;
    partials[base + 1ul * 192ul + ulong(c)] = a1;
    partials[base + 2ul * 192ul + ulong(c)] = a2;
    partials[base + 3ul * 192ul + ulong(c)] = a3;
    partials[base + 4ul * 192ul + ulong(c)] = a4;
    partials[base + 5ul * 192ul + ulong(c)] = a5;
    partials[base + 6ul * 192ul + ulong(c)] = a6;
    partials[base + 7ul * 192ul + ulong(c)] = a7;
    partials[base + 8ul * 192ul + ulong(c)] = a8;
}

// 1-SIMD-group (32 threads) barrier-free per-row max/min + sum projection
kernel void proj_minmax_32(
    device const float *V         [[buffer(0)]],
    device float       *proj_out  [[buffer(1)]],
    device float       *rsum_out  [[buffer(2)]],
    constant StepParams &P        [[buffer(3)]],
    uint row   [[threadgroup_position_in_grid]],
    uint c     [[thread_position_in_threadgroup]])
{
    if (row >= P.n_rows) return;
    ulong b = ulong(row) * 192ul;
    float v0 = V[b + c +   0u];
    float v1 = V[b + c +  32u];
    float v2 = V[b + c +  64u];
    float v3 = V[b + c +  96u];
    float v4 = V[b + c + 128u];
    float v5 = V[b + c + 160u];

    float loc_ext = (P.st_p != 0u)
        ? max(max(max(v0, v1), max(v2, v3)), max(v4, v5))
        : min(min(min(v0, v1), min(v2, v3)), min(v4, v5));
    float loc_sum = (v0 + v1) + (v2 + v3) + (v4 + v5);

    float ext = (P.st_p != 0u) ? simd_max(loc_ext) : simd_min(loc_ext);
    float tot = simd_sum(loc_sum);
    if (c == 0u) {
        proj_out[row] = ext;
        rsum_out[row] = tot;
    }
}
)MSL";

static constexpr uint32_t kReadoutGroups = 512;

struct MetalTransferState {
    id<MTLDevice> device = nil;
    id<MTLCommandQueue> queue = nil;
    id<MTLComputePipelineState> pso_explore = nil;
    id<MTLComputePipelineState> pso_cert_hi = nil;
    id<MTLComputePipelineState> pso_cert_lo = nil;
    id<MTLComputePipelineState> pso_readout = nil;
    id<MTLComputePipelineState> pso_proj = nil;

    // Static graph buffers in Apple Unified Memory (MTLResourceStorageModeShared)
    id<MTLBuffer> buf_indptr = nil;
    id<MTLBuffer> buf_indices = nil;
    id<MTLBuffer> buf_ep_base = nil;
    id<MTLBuffer> buf_perms_u8 = nil;
    id<MTLBuffer> buf_ec_of_row = nil;

    // Dynamic / reusable session buffers (zero repeated 2.4 GB reallocations!)
    id<MTLBuffer> buf_data = nil;
    id<MTLBuffer> buf_V = nil;
    id<MTLBuffer> buf_Vn = nil;
    id<MTLBuffer> buf_act0 = nil;
    id<MTLBuffer> buf_act1 = nil;
    id<MTLBuffer> buf_proj = nil;
    id<MTLBuffer> buf_rsum = nil;
    id<MTLBuffer> buf_partials = nil;
    size_t partials_slots = 0;

    int32_t n_rows = 0;
    int64_t nnz = 0;
};

static id<MTLDevice> get_metal_device() {
    static id<MTLDevice> dev = nil;
    static bool checked = false;
    if (!checked) {
        @autoreleasepool {
            dev = MTLCreateSystemDefaultDevice();
        }
        checked = true;
    }
    return dev;
}

bool metal_is_available() {
    return get_metal_device() != nil;
}

int metal_device_name_impl(char *buf, int buf_len) {
    id<MTLDevice> dev = get_metal_device();
    if (!dev || !buf || buf_len <= 0) return -1;
    @autoreleasepool {
        std::snprintf(buf, static_cast<size_t>(buf_len), "%s", dev.name.UTF8String);
    }
    return 0;
}

static id<MTLLibrary> compile_metal_lib(id<MTLDevice> dev) {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (@available(macOS 15.0, *)) {
        opts.mathMode = MTLMathModeSafe;
    } else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
        opts.fastMathEnabled = NO;
#pragma clang diagnostic pop
    }
    NSError *err = nil;
    id<MTLLibrary> lib = [dev newLibraryWithSource:kMetalSpmmSrc options:opts error:&err];
    if (!lib) {
        std::fprintf(stderr, "[ymcore metal] shader compile error: %s\n",
                     err ? err.localizedDescription.UTF8String : "unknown");
    }
    return lib;
}

bool metal_self_test_rounding() {
    id<MTLDevice> dev = get_metal_device();
    if (!dev) return false;
    @autoreleasepool {
        id<MTLLibrary> lib = compile_metal_lib(dev);
        if (!lib) return false;
        NSError *err = nil;
        id<MTLFunction> fn = [lib newFunctionWithName:@"self_test_rounding"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) return false;
        id<MTLBuffer> buf = [dev newBufferWithLength:5 * sizeof(float) options:MTLResourceStorageModeShared];
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:buf offset:0 atIndex:0];
        [enc dispatchThreads:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        const float *p = static_cast<const float *>(buf.contents);
        float exp_hi = std::nextafterf(1.0f, INFINITY);
        float exp_lo = std::nextafterf(1.0f, -INFINITY);
        bool ok = (p[0] == 1.0f) && (p[1] == exp_hi) && (p[2] == exp_lo) &&
                  (p[3] >= 1e-45f && p[3] <= 1.2e-38f) && (p[4] == 0.0f);
        return ok;
    }
}

MetalTransferState *metal_transfer_create(const ym_symgraph_t *g) {
    id<MTLDevice> dev = get_metal_device();
    if (!dev || !g || g->nG_half != 192) return nullptr;

    @autoreleasepool {
        id<MTLLibrary> lib = compile_metal_lib(dev);
        if (!lib) return nullptr;

        auto make_pso = [&](NSString *name) -> id<MTLComputePipelineState> {
            NSError *err = nil;
            id<MTLFunction> fn = [lib newFunctionWithName:name];
            if (!fn) return nil;
            id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
            if (!pso) {
                std::fprintf(stderr, "[ymcore metal] PSO error (%s): %s\n",
                             name.UTF8String, err ? err.localizedDescription.UTF8String : "unknown");
            }
            return pso;
        };

        auto *st = new MetalTransferState();
        st->device = dev;
        st->queue = [dev newCommandQueue];
        st->pso_explore = make_pso(@"spmm_32_explore");
        st->pso_cert_hi = make_pso(@"spmm_32_cert_hi");
        st->pso_cert_lo = make_pso(@"spmm_32_cert_lo");
        st->pso_readout = make_pso(@"readout_9x192_twosum");
        st->pso_proj    = make_pso(@"proj_minmax_32");

        if (!st->queue || !st->pso_explore || !st->pso_cert_hi || !st->pso_cert_lo ||
            !st->pso_readout || !st->pso_proj) {
            delete st;
            return nullptr;
        }

        st->n_rows = g->n_orb7;
        st->nnz = g->nnz7;

        // Pack perms_flat (values in 0..191) into compact uint8_t (144 KB total!)
        std::vector<uint8_t> perms_u8(g->perms_flat.size());
        for (size_t i = 0; i < g->perms_flat.size(); ++i) {
            perms_u8[i] = static_cast<uint8_t>(g->perms_flat[i]);
        }

        auto mk_buf_copy = [&](const void *src, size_t bytes) -> id<MTLBuffer> {
            return [dev newBufferWithBytes:src length:std::max<size_t>(bytes, 16u) options:MTLResourceStorageModeShared];
        };
        auto mk_buf_empty = [&](size_t bytes) -> id<MTLBuffer> {
            return [dev newBufferWithLength:std::max<size_t>(bytes, 16u) options:MTLResourceStorageModeShared];
        };

        st->buf_indptr    = mk_buf_copy(g->csr_indptr.data(),    g->csr_indptr.size() * sizeof(int32_t));
        st->buf_indices   = mk_buf_copy(g->csr_indices.data(),   g->csr_indices.size() * sizeof(int32_t));
        st->buf_ep_base   = mk_buf_copy(g->csr_ep_base.data(),   g->csr_ep_base.size() * sizeof(int16_t));
        st->buf_perms_u8  = mk_buf_copy(perms_u8.data(),         perms_u8.size() * sizeof(uint8_t));
        st->buf_ec_of_row = mk_buf_copy(g->ec_of_row_i32.data(), g->ec_of_row_i32.size() * sizeof(int32_t));

        size_t v_bytes = static_cast<size_t>(st->n_rows) * 192u * sizeof(float);
        size_t act_words = (static_cast<size_t>(st->n_rows) + 31u) / 32u;
        st->buf_data = mk_buf_empty(static_cast<size_t>(st->nnz) * sizeof(float));
        st->buf_V    = mk_buf_empty(v_bytes);
        st->buf_Vn   = mk_buf_empty(v_bytes);
        st->buf_act0 = mk_buf_empty(act_words * sizeof(uint32_t));
        st->buf_act1 = mk_buf_empty(act_words * sizeof(uint32_t));
        st->buf_proj = mk_buf_empty(static_cast<size_t>(st->n_rows) * sizeof(float));
        st->buf_rsum = mk_buf_empty(static_cast<size_t>(st->n_rows) * sizeof(float));

        if (!st->buf_indptr || !st->buf_indices || !st->buf_ep_base || !st->buf_perms_u8 ||
            !st->buf_V || !st->buf_Vn || !st->buf_data || !st->buf_act0 || !st->buf_act1) {
            delete st;
            return nullptr;
        }
        return st;
    }
}

void metal_transfer_free(MetalTransferState *st) {
    if (!st) return;
    @autoreleasepool {
        delete st;
    }
}

struct StepParamsHost {
    uint32_t n_rows;
    uint32_t st_p;
    uint32_t use_active_in;
    uint32_t use_active_out;
    uint32_t readout_slot;
};

int metal_propagate_192_session(
    MetalTransferState *st,
    const ym_symgraph_t *g,
    int32_t M_exact,
    int32_t rmode,
    int32_t rigor_mode,
    const double *q_dat,
    const double *lw,
    const double *w_e_base,
    const double *sw_b,
    const double *g_nosw,
    const double *g_sw,
    double *ex_readout_out,
    double *X0_out,
    double *X1_out,
    double *mix_rs_out,
    double *wall_sec_out) {

    if (!st || !g || M_exact < 10 || (M_exact & 1)) return -1;
    auto t0 = std::chrono::steady_clock::now();

    const int32_t n_rows = g->n_orb7;
    const int64_t nnz = g->nnz7;
    const int32_t nE = g->nE;
    const int32_t n_ec = g->n_uniq_ec;
    const int32_t n_even = (M_exact - 10) / 2 + 1;
    const size_t act_words = (static_cast<size_t>(n_rows) + 31u) / 32u;

    const int32_t eff_rmode = (rigor_mode == YM_MODE_EXPLORE) ? 0 : rmode;
    const double gfac = (eff_rmode > 0) ? (1.0 + 1e-13) : (eff_rmode < 0 ? (1.0 - 1e-13) : 1.0);
    // Rigorous TwoSum readout guard: chunk size <= 3100 -> error <= 3100 * (2^-24)^2 = 1.1e-11 << 1e-9!
    const double ro_guard = (eff_rmode > 0) ? (1.0 + 1e-9) : (eff_rmode < 0 ? (1.0 - 1e-9) : 1.0);

    auto &pool = ThreadPool::instance();
    const int nt = pool.num_threads();

    @autoreleasepool {
        size_t need_slots = static_cast<size_t>(n_even);
        if (st->partials_slots < need_slots) {
            size_t bytes = need_slots * kReadoutGroups * 9u * 192u * sizeof(float) * 2u;
            st->buf_partials = [st->device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
            if (!st->buf_partials) return -2;
            st->partials_slots = need_slots;
        }

        // Prepare directed CSR data directly in shared GPU buffer
        {
            std::vector<double> q64(static_cast<size_t>(nnz));
            const int32_t *ord = g->ord_dst.data();
            pool.parallel_for(nnz, 32768, [&](int, int64_t b0, int64_t b1) {
                for (int64_t k = b0; k < b1; ++k) q64[k] = q_dat[ord[k]] * gfac;
                ym_cast_f64_to_f32_directed_range(
                    static_cast<size_t>(b0), static_cast<size_t>(b1),
                    eff_rmode, q64.data(), static_cast<float *>(st->buf_data.contents));
            });
        }

        std::vector<double> lw64(static_cast<size_t>(n_rows));
        for (int32_t i = 0; i < n_rows; ++i) lw64[i] = lw[i] * gfac;

        std::memset(X0_out, 0, static_cast<size_t>(n_rows) * static_cast<size_t>(n_ec) * sizeof(double));
        std::memset(X1_out, 0, static_cast<size_t>(n_rows) * static_cast<size_t>(n_ec) * sizeof(double));

        id<MTLComputePipelineState> pso_step =
            (rigor_mode == YM_MODE_EXPLORE) ? st->pso_explore :
            (rmode > 0 ? st->pso_cert_hi : st->pso_cert_lo);

        const bool do_prof = (std::getenv("YM_PROFILE") != nullptr);
        double prof_init = 0.0, prof_gpu = 0.0, prof_post = 0.0, prof_gpu_hw = 0.0;
        std::vector<double> t_sp(nt), t_vs(nt);

        for (int32_t ec_i = 0; ec_i < n_ec; ++ec_i) {
            auto tp0 = std::chrono::steady_clock::now();
            int32_t ec = g->uniq_last_e[ec_i];
            id<MTLBuffer> curV   = st->buf_V;
            id<MTLBuffer> nxtV   = st->buf_Vn;
            id<MTLBuffer> curAct = st->buf_act0;
            id<MTLBuffer> nxtAct = st->buf_act1;

            // 1. CPU fast parallel init5 + lift directly into shared curV & curAct!
            symgraph_init5_and_lift_f32(
                g, ec_i, eff_rmode, lw64.data(), w_e_base, sw_b, g_nosw, g_sw,
                static_cast<float *>(curV.contents),
                static_cast<uint32_t *>(curAct.contents));
            auto tp1 = std::chrono::steady_clock::now();

            // 2. Encode ALL M_exact - 7 SpMM steps + even readouts + final proj in ONE CB!
            id<MTLCommandBuffer> cb = [st->queue commandBuffer];
            int32_t ro_slot = 0;

            for (int32_t m_cur = 8; m_cur <= M_exact; ++m_cur) {
                const uint32_t use_act_in  = (m_cur <= 17) ? 1u : 0u;
                const uint32_t use_act_out = (m_cur < 17) ? 1u : 0u;
                if (use_act_out) {
                    id<MTLBlitCommandEncoder> blit = [cb blitCommandEncoder];
                    [blit fillBuffer:nxtAct range:NSMakeRange(0, act_words * sizeof(uint32_t)) value:0];
                    [blit endEncoding];
                }

                uint32_t st_p = static_cast<uint32_t>((g->e_par[ec] ^ (m_cur - 1)) & 1);
                StepParamsHost sp{
                    static_cast<uint32_t>(n_rows),
                    st_p,
                    use_act_in,
                    use_act_out,
                    static_cast<uint32_t>(ro_slot)
                };

                {
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:pso_step];
                    [enc setBuffer:st->buf_indptr   offset:0 atIndex:0];
                    [enc setBuffer:st->buf_indices  offset:0 atIndex:1];
                    [enc setBuffer:st->buf_data     offset:0 atIndex:2];
                    [enc setBuffer:st->buf_ep_base  offset:0 atIndex:3];
                    [enc setBuffer:st->buf_perms_u8 offset:0 atIndex:4];
                    [enc setBuffer:curAct           offset:0 atIndex:5];
                    [enc setBuffer:nxtAct           offset:0 atIndex:6];
                    [enc setBuffer:curV             offset:0 atIndex:7];
                    [enc setBuffer:nxtV             offset:0 atIndex:8];
                    [enc setBytes:&sp length:sizeof(sp) atIndex:9];
                    [enc dispatchThreadgroups:MTLSizeMake(static_cast<NSUInteger>(n_rows), 1, 1)
                        threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
                    [enc endEncoding];
                }

                std::swap(curV, nxtV);
                std::swap(curAct, nxtAct);

                if (m_cur >= 10 && (m_cur & 1) == 0) {
                    StepParamsHost rp{
                        static_cast<uint32_t>(n_rows),
                        st_p,
                        0u,
                        0u,
                        static_cast<uint32_t>(ro_slot)
                    };
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:st->pso_readout];
                    [enc setBuffer:st->buf_ec_of_row offset:0 atIndex:0];
                    [enc setBuffer:curV              offset:0 atIndex:1];
                    [enc setBuffer:st->buf_partials  offset:0 atIndex:2];
                    [enc setBytes:&rp length:sizeof(rp) atIndex:3];
                    [enc dispatchThreadgroups:MTLSizeMake(kReadoutGroups, 1, 1)
                        threadsPerThreadgroup:MTLSizeMake(192, 1, 1)];
                    [enc endEncoding];
                    ++ro_slot;
                }
            }

            {
                StepParamsHost pp{
                    static_cast<uint32_t>(n_rows),
                    (rmode >= 0) ? 1u : 0u,
                    0u,
                    0u,
                    0u
                };
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:st->pso_proj];
                [enc setBuffer:curV         offset:0 atIndex:0];
                [enc setBuffer:st->buf_proj offset:0 atIndex:1];
                [enc setBuffer:st->buf_rsum offset:0 atIndex:2];
                [enc setBytes:&pp length:sizeof(pp) atIndex:3];
                [enc dispatchThreadgroups:MTLSizeMake(static_cast<NSUInteger>(n_rows), 1, 1)
                    threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
                [enc endEncoding];
            }

            [cb commit];
            [cb waitUntilCompleted];
            auto tp2 = std::chrono::steady_clock::now();
            if (cb.status != MTLCommandBufferStatusCompleted) {
                std::fprintf(stderr, "[ymcore metal] command buffer failed: %s\n",
                             cb.error ? cb.error.localizedDescription.UTF8String : "unknown");
                return -3;
            }
            if (do_prof) {
                prof_init += std::chrono::duration<double>(tp1 - tp0).count();
                prof_gpu  += std::chrono::duration<double>(tp2 - tp1).count();
                prof_gpu_hw += (cb.GPUEndTime - cb.GPUStartTime);
            }

            // 3. Finish 512-group TwoSum reduction on CPU in parallel across even steps!
            const float *partials = static_cast<const float *>(st->buf_partials.contents);
            pool.parallel_for(n_even, 1, [&](int, int64_t s0, int64_t s1) {
                double sums_9[9 * 192];
                for (int64_t si = s0; si < s1; ++si) {
                    int32_t m_cur = 10 + 2 * static_cast<int32_t>(si);
                    int32_t st_p = (g->e_par[ec] ^ (m_cur - 1)) & 1;
                    std::memset(sums_9, 0, sizeof(sums_9));
                    const float *slot_ptr = partials + static_cast<size_t>(si) * kReadoutGroups * 9u * 192u * 2u;
                    for (uint32_t tg = 0; tg < kReadoutGroups; ++tg) {
                        const float *gp = slot_ptr + static_cast<size_t>(tg) * 9u * 192u * 2u;
                        for (int idx = 0; idx < 9 * 192; ++idx) {
                            sums_9[idx] += static_cast<double>(gp[2 * idx]) + static_cast<double>(gp[2 * idx + 1]);
                        }
                    }
                    double *out_row = ex_readout_out + (static_cast<size_t>(si) * n_ec + ec_i) * static_cast<size_t>(nE);
                    const auto &rm = g->ro_map[st_p];
                    for (int32_t ej = 0; ej < nE; ++ej) {
                        const auto &re = rm[ej];
                        double val = 0.0;
                        const double *s_o = sums_9 + static_cast<size_t>(re.o_j) * 192u;
                        for (int16_t sl : re.slots) val += s_o[sl];
                        out_row[ej] = val * ro_guard;
                    }
                }
            });

            // 4. Parallel scatter GPU proj into X0_out / X1_out & compute v_mix
            const float *proj = static_cast<const float *>(st->buf_proj.contents);
            const float *rsum = static_cast<const float *>(st->buf_rsum.contents);
            int32_t st_p_end = (g->e_par[ec] ^ (M_exact - 1)) & 1;
            const int8_t *ep7 = g->e_par7.data();
            std::fill(t_sp.begin(), t_sp.end(), 0.0);
            std::fill(t_vs.begin(), t_vs.end(), 0.0);
            pool.parallel_for(n_rows, 32768, [&](int tid, int64_t r0, int64_t r1) {
                double sp = 0.0, vs = 0.0;
                for (int64_t r = r0; r < r1; ++r) {
                    double pv = static_cast<double>(proj[r]);
                    sp += pv;
                    vs += static_cast<double>(rsum[r]);
                    if (((ep7[r] ^ st_p_end) & 1) == 0) {
                        X0_out[static_cast<size_t>(r) * n_ec + ec_i] = pv;
                    } else {
                        X1_out[static_cast<size_t>(r) * n_ec + ec_i] = pv;
                    }
                }
                t_sp[tid] += sp;
                t_vs[tid] += vs;
            });
            double sum_proj = 0.0, vsum = 0.0;
            for (int t = 0; t < nt; ++t) { sum_proj += t_sp[t]; vsum += t_vs[t]; }
            if (mix_rs_out) {
                mix_rs_out[ec_i] = sum_proj * 192.0 / std::max(1e-30, vsum);
            }
            if (do_prof) {
                auto tp3 = std::chrono::steady_clock::now();
                prof_post += std::chrono::duration<double>(tp3 - tp2).count();
            }
        }
        if (do_prof) {
            std::fprintf(stderr, "[ymcore metal 32th profile] init5+lift=%.3fs  gpu_wall=%.3fs (gpu_hw=%.3fs)  cpu_post=%.3fs\n",
                         prof_init, prof_gpu, prof_gpu_hw, prof_post);
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    if (wall_sec_out) *wall_sec_out = std::chrono::duration<double>(t1 - t0).count();
    return 0;
}

} // namespace ymcore
