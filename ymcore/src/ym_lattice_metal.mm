/*
 * ym_lattice_metal.mm — Apple Metal GPU Checkerboard 4D SU(2) Heatbath & Overrelaxation
 * =====================================================================================
 * Counter-based SplitMix64 PRNG per (site, sweep, mu) on GPU for massive 4D lattices
 * (L = 12, 16, 24, 32) with zero-copy unified memory. Falls back gracefully to CPU
 * when Metal is unavailable or lattice dimensions are odd.
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "ymcore/ym_lattice.hpp"

#include <cmath>
#include <cstdio>
#include <vector>

namespace ymcore {

static NSString *const kMetalLatticeSrc = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct LatParams {
    uint n_sites;
    uint mu;
    float beta;
    uint pad;
    ulong seed_lo;
};

inline float4 qmul(float4 x, float4 y) {
    return float4(
        x.x*y.x - x.y*y.y - x.z*y.z - x.w*y.w,
        x.x*y.y + x.y*y.x + x.z*y.w - x.w*y.z,
        x.x*y.z - x.y*y.w + x.z*y.x + x.w*y.y,
        x.x*y.w + x.y*y.z - x.z*y.y + x.w*y.x
    );
}
inline float4 qconj(float4 x) { return float4(x.x, -x.y, -x.z, -x.w); }

inline ulong splitmix64(thread ulong &x) {
    ulong z = (x += 0x9e3779b97f4a7c15ul);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ul;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebul;
    return z ^ (z >> 31);
}
inline float rng_u(thread ulong &st) {
    return float(splitmix64(st) >> 40) * (1.0f / 16777216.0f);
}
inline float rng_u_open(thread ulong &st) {
    return clamp(rng_u(st), 1e-7f, 1.0f - 1e-7f);
}

inline float4 staple_right(device const float4 *U, device const int *up, device const int *dn, int s, int mu) {
    int spm = up[s * 4 + mu];
    float4 sum = float4(0.0f);
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int spn = up[s * 4 + nu];
        int smn = dn[s * 4 + nu];
        int spmn = dn[spm * 4 + nu];
        float4 sf = qmul(qmul(U[spm * 4 + nu], qconj(U[spn * 4 + mu])), qconj(U[s * 4 + nu]));
        float4 sb = qmul(qmul(qconj(U[spmn * 4 + nu]), qconj(U[smn * 4 + mu])), U[smn * 4 + nu]);
        sum += sf + sb;
    }
    return sum;
}

kernel void su2_hb_checkerboard(
    device float4       *U      [[buffer(0)]],
    device const int    *up     [[buffer(1)]],
    device const int    *dn     [[buffer(2)]],
    device const int    *sites  [[buffer(3)]],
    constant LatParams  &P      [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.n_sites) return;
    int s = sites[tid];
    int mu = int(P.mu);
    float4 st = staple_right(U, up, dn, s, mu);
    float r = length(st);
    ulong rng = P.seed_lo ^ (ulong(s) * 0xbf58476d1ce4e5b9ul + ulong(mu) * 0x94d049bb133111ebul);
    float kappa = P.beta * r;
    float a0 = 1.0f;
    if (kappa > 1e-6f) {
        for (int tries = 0; tries < 64; ++tries) {
            float r1 = rng_u_open(rng);
            float r2 = rng_u_open(rng);
            float r3 = rng_u_open(rng);
            float c = cos(6.283185307f * r2);
            float d2 = -(log(r1) + log(r3) * c * c) / (2.0f * kappa);
            if (d2 > 1.0f) continue;
            float r4 = rng_u(rng);
            if (r4 * r4 <= 1.0f - d2) {
                a0 = 1.0f - 2.0f * d2;
                break;
            }
        }
    } else {
        a0 = 2.0f * rng_u(rng) - 1.0f;
    }
    float smag = sqrt(max(0.0f, 1.0f - a0 * a0));
    float z = 2.0f * rng_u(rng) - 1.0f;
    float phi = 6.283185307f * rng_u(rng);
    float rxy = sqrt(max(0.0f, 1.0f - z * z));
    float4 w = float4(a0, smag * rxy * cos(phi), smag * rxy * sin(phi), smag * z);
    if (r > 1e-12f) {
        U[s * 4 + mu] = normalize(qmul(w, qconj(st / r)));
    } else {
        U[s * 4 + mu] = normalize(w);
    }
}

kernel void su2_or_checkerboard(
    device float4       *U      [[buffer(0)]],
    device const int    *up     [[buffer(1)]],
    device const int    *dn     [[buffer(2)]],
    device const int    *sites  [[buffer(3)]],
    constant LatParams  &P      [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.n_sites) return;
    int s = sites[tid];
    int mu = int(P.mu);
    float4 st = staple_right(U, up, dn, s, mu);
    float r = length(st);
    if (r > 1e-12f) {
        float4 vhat = qconj(st) / r;
        float4 u = U[s * 4 + mu];
        U[s * 4 + mu] = normalize(2.0f * dot(u, vhat) * vhat - u);
    }
}
)MSL";

struct LatParamsHost {
    uint32_t n_sites;
    uint32_t mu;
    float beta;
    uint32_t pad;
    uint64_t seed_lo;
};

int lat4_su2_heatbath_metal_impl(
    const ym_lat4_t *lat, double beta, int n_hb, int n_or, uint64_t seed,
    double *U_raw, double *avg_plaq_out) {

    if (!lat || !U_raw) return -1;
    const bool even_dims = ((lat->L[0] | lat->L[1] | lat->L[2] | lat->L[3]) & 1) == 0;
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    if (!dev || !even_dims || lat->V < 256) {
        double ap = lat4_su2_heatbath_impl(lat, beta, n_hb, n_or, seed, U_raw);
        if (avg_plaq_out) *avg_plaq_out = ap;
        return 0;
    }

    @autoreleasepool {
        static id<MTLComputePipelineState> pso_hb = nil;
        static id<MTLComputePipelineState> pso_or = nil;
        static id<MTLCommandQueue> queue = nil;
        if (!pso_hb) {
            MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
            if (@available(macOS 15.0, *)) opts.mathMode = MTLMathModeSafe;
            NSError *err = nil;
            id<MTLLibrary> lib = [dev newLibraryWithSource:kMetalLatticeSrc options:opts error:&err];
            if (!lib) {
                double ap = lat4_su2_heatbath_impl(lat, beta, n_hb, n_or, seed, U_raw);
                if (avg_plaq_out) *avg_plaq_out = ap;
                return 0;
            }
            pso_hb = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"su2_hb_checkerboard"] error:&err];
            pso_or = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"su2_or_checkerboard"] error:&err];
            queue = [dev newCommandQueue];
        }

        const size_t E = static_cast<size_t>(lat->E);
        id<MTLBuffer> buf_U = [dev newBufferWithLength:E * 4u * sizeof(float) options:MTLResourceStorageModeShared];
        float *uf = static_cast<float *>(buf_U.contents);
        for (size_t i = 0; i < E * 4u; ++i) uf[i] = static_cast<float>(U_raw[i]);

        id<MTLBuffer> buf_up = [dev newBufferWithBytes:lat->up.data() length:lat->up.size() * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> buf_dn = [dev newBufferWithBytes:lat->dn.data() length:lat->dn.size() * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> buf_ev = [dev newBufferWithBytes:lat->even_sites.data() length:lat->even_sites.size() * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> buf_od = [dev newBufferWithBytes:lat->odd_sites.data() length:lat->odd_sites.size() * 4u options:MTLResourceStorageModeShared];
        id<MTLBuffer> par_bufs[2] = {buf_ev, buf_od};
        uint32_t par_cnts[2] = {static_cast<uint32_t>(lat->even_sites.size()), static_cast<uint32_t>(lat->odd_sites.size())};

        id<MTLCommandBuffer> cb = [queue commandBuffer];
        uint64_t tag = 0;
        for (int sw = 0; sw < n_hb; ++sw) {
            for (int mu = 0; mu < 4; ++mu) {
                for (int par = 0; par < 2; ++par) {
                    LatParamsHost P{par_cnts[par], static_cast<uint32_t>(mu), static_cast<float>(beta), 0u,
                                    seed ^ (++tag * 0x9e3779b97f4a7c15ULL)};
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:pso_hb];
                    [enc setBuffer:buf_U offset:0 atIndex:0];
                    [enc setBuffer:buf_up offset:0 atIndex:1];
                    [enc setBuffer:buf_dn offset:0 atIndex:2];
                    [enc setBuffer:par_bufs[par] offset:0 atIndex:3];
                    [enc setBytes:&P length:sizeof(P) atIndex:4];
                    [enc dispatchThreads:MTLSizeMake(par_cnts[par], 1, 1)
                        threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
                    [enc endEncoding];
                }
            }
            for (int io = 0; io < n_or; ++io) {
                for (int mu = 0; mu < 4; ++mu) {
                    for (int par = 0; par < 2; ++par) {
                        LatParamsHost P{par_cnts[par], static_cast<uint32_t>(mu), static_cast<float>(beta), 0u, 0ull};
                        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                        [enc setComputePipelineState:pso_or];
                        [enc setBuffer:buf_U offset:0 atIndex:0];
                        [enc setBuffer:buf_up offset:0 atIndex:1];
                        [enc setBuffer:buf_dn offset:0 atIndex:2];
                        [enc setBuffer:par_bufs[par] offset:0 atIndex:3];
                        [enc setBytes:&P length:sizeof(P) atIndex:4];
                        [enc dispatchThreads:MTLSizeMake(par_cnts[par], 1, 1)
                            threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
                        [enc endEncoding];
                    }
                }
            }
        }
        [cb commit];
        [cb waitUntilCompleted];

        // Promote back to unit double quaternions
        for (size_t e = 0; e < E; ++e) {
            Quat q = qnorm({uf[e * 4 + 0], uf[e * 4 + 1], uf[e * 4 + 2], uf[e * 4 + 3]});
            U_raw[e * 4 + 0] = q.a; U_raw[e * 4 + 1] = q.b;
            U_raw[e * 4 + 2] = q.c; U_raw[e * 4 + 3] = q.d;
        }
    }

    if (avg_plaq_out) {
        ym_lat_obs_t obs{};
        lat4_su2_observables_impl(lat, U_raw, &obs, nullptr, nullptr, nullptr);
        *avg_plaq_out = obs.avg_plaq;
    }
    return 0;
}

} // namespace ymcore
