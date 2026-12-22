#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "ymcore/ym_surface.hpp"

#include <algorithm>
#include <cstring>

namespace ymcore {
namespace {

NSString *const kKernel = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct Shape {
    uint classes;
    uint base;
};

kernel void surface_overlap(
    device const uint *xyz [[buffer(0)]],
    device const uchar *kind [[buffer(1)]],
    device const uint *start [[buffer(2)]],
    device const int *owner [[buffer(3)]],
    device const uint *bits [[buffer(4)]],
    device atomic_uint *out [[buffer(5)]],
    device const uint *cut [[buffer(6)]],
    constant Shape &shape [[buffer(7)]],
    uint2 at [[thread_position_in_grid]])
{
    const uint v = shape.base + at.y;
    const uint from = start[at.x];
    const uint n = min(start[at.x + 1] - from, 48u);
    uint cell[48];
    uint type[48];
    for (uint i = 0; i < n; ++i) {
        cell[i] = xyz[from + i];
        type[i] = kind[from + i];
    }
    device const uint *mine = bits + v * 768u;
    uint total = 0;
    for (uint j = 0; j < n; ++j) {
        const uint lo = cut[v * 7u + type[j]], hi = cut[v * 7u + type[j] + 1u];
        for (uint i = lo; i < hi; ++i) {
            const uint d = xyz[i] + 0x40404040u - cell[j];
            uint fresh = 1u;
            for (uint h = 0; h < j; ++h) {
                const uint q = cell[h] + d;
                if ((q & 0xf8f8f8f8u) != 0x40404040u) continue;
                const uint b = ((q & 7u) << 9 | (q >> 8 & 7u) << 6 | (q >> 16 & 7u) << 3 | (q >> 24 & 7u)) * 6u + type[h];
                if (mine[b >> 5] >> (b & 31u) & 1u) {
                    fresh = 0u;
                    break;
                }
            }
            total += fresh;
        }
    }
    atomic_fetch_add_explicit(&out[v * shape.classes + uint(owner[at.x])], total, memory_order_relaxed);
}
)MSL";

template <class T>
id<MTLBuffer> shared(id<MTLDevice> dev, const std::vector<T> &v) {
    return [dev newBufferWithBytes:v.data() length:v.size() * sizeof(T) options:MTLResourceStorageModeShared];
}

}

bool surface_overlap_metal(const SurfaceTable &t, int64_t *counts) {
    static_assert(kSurfaceBox == 8 && kSurfaceWords == 768);
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return false;
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kKernel options:nil error:&err];
        if (!lib) return false;
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"surface_overlap"] error:&err];
        if (!pso) return false;
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        const NSUInteger n = t.area.size(), m = t.owner.size();
        id<MTLBuffer> xyz = shared(dev, t.xyz), kind = shared(dev, t.kind), start = shared(dev, t.start);
        id<MTLBuffer> owner = shared(dev, t.owner), bits = shared(dev, t.bits);
        id<MTLBuffer> out = [dev newBufferWithLength:n * n * sizeof(uint32_t) options:MTLResourceStorageModeShared];
        if (!xyz || !kind || !start || !owner || !bits || !out) return false;
        std::memset(out.contents, 0, n * n * sizeof(uint32_t));
        id<MTLBuffer> cut = shared(dev, t.cut);
        const NSUInteger rows = std::max<NSUInteger>(1, std::min<NSUInteger>(n, (1u << 24) / std::max<NSUInteger>(m, 1)));
        for (NSUInteger lo = 0; lo < n; lo += rows) {
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            const uint32_t shape[2] = {uint32_t(n), uint32_t(lo)};
            id<MTLBuffer> all[7] = {xyz, kind, start, owner, bits, out, cut};
            [enc setComputePipelineState:pso];
            for (NSUInteger i = 0; i < 7; ++i) [enc setBuffer:all[i] offset:0 atIndex:i];
            [enc setBytes:shape length:sizeof(shape) atIndex:7];
            [enc dispatchThreads:MTLSizeMake(m, std::min(rows, n - lo), 1)
                threadsPerThreadgroup:MTLSizeMake(pso.threadExecutionWidth, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            if (cb.status != MTLCommandBufferStatusCompleted) return false;
        }
        const uint32_t *got = static_cast<const uint32_t *>(out.contents);
        std::copy(got, got + n * n, counts);
    }
    return true;
}

}
