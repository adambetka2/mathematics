#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <map>
#include <string>
#include <vector>

namespace {

NSString *const kSource = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct Par {
    uint sites;
    uint links;
    uint copies;
    uint step;
    uint seed;
    uint abelian;
    uint pinned;
    uint coarse;
    float dt;
    float align;
    float lam;
    float keep;
    float mix;
    float second;
    float coef[6];
};

struct Shape {
    uint start;
    uint count;
    uint length;
};

inline float4 mul(float4 x, float4 y) {
    return float4(x.x * y.x - dot(x.yzw, y.yzw), x.x * y.yzw + y.x * x.yzw + cross(x.yzw, y.yzw));
}
inline float4 inv(float4 x) { return float4(x.x, -x.yzw); }
inline float4 expo(float3 v) {
    const float r = length(v);
    return float4(cos(r), (r > 1e-6f ? sin(r) / r : 1.0f) * v);
}

inline float4 walk(device const float4 *U, device const int *up, device const int *dn, device const char *path, uint n, uint p) {
    float4 q = float4(1, 0, 0, 0);
    for (uint j = 0; j < n; ++j) {
        const int c = path[j];
        const uint d = uint(abs(c) - 1);
        if (c > 0) {
            q = mul(q, U[p * 4 + d]);
            p = uint(up[p * 4 + d]);
        } else {
            p = uint(dn[p * 4 + d]);
            q = mul(q, inv(U[p * 4 + d]));
        }
    }
    return q;
}

kernel void force(
    device const float4 *links [[buffer(0)]], device const int *up [[buffer(1)]], device const int *dn [[buffer(2)]],
    device const char *path [[buffer(3)]], constant Shape *shape [[buffer(4)]], constant Par &P [[buffer(5)]],
    device const float4 *pull [[buffer(6)]], device float4 *grad [[buffer(7)]], uint t [[thread_position_in_grid]])
{
    const uint e = t % P.links, mu = e % 4;
    device const float4 *U = links + (t - e);
    const float4 u = U[e];
    float4 S = 0;
    for (uint a = 0; a < 6; ++a) {
        if (P.coef[a] == 0) continue;
        const uint n = shape[a].length, m = shape[a].count;
        device const char *at = path + shape[a].start + mu * m * n;
        for (uint i = 0; i < m; ++i) {
            const float4 q = walk(U, up, dn, at + i * n, n, uint(up[e]));
            S += (a == 4 ? 8.0f * mul(u, q).x : 1.0f) * P.coef[a] * q;
        }
    }
    float3 g = mul(S, u).yzw;
    if (P.pinned) g += mul(inv(u), pull[t]).yzw;
    grad[t] = float4(g, 0);
}

kernel void measure(
    device const float4 *links [[buffer(0)]], device const int *up [[buffer(1)]], device const int *dn [[buffer(2)]],
    device const char *path [[buffer(3)]], constant Shape *shape [[buffer(4)]], constant Par &P [[buffer(5)]],
    device float4 *out [[buffer(6)]], uint2 t [[thread_position_in_grid]])
{
    const uint e = t.x % P.links, mu = e % 4, a = t.y;
    device const float4 *U = links + (t.x - e);
    const float4 u = U[e];
    const uint n = shape[a].length, m = shape[a].count;
    device const char *at = path + shape[a].start + mu * m * n;
    float4 S = 0;
    float v = 0;
    for (uint i = 0; i < m; ++i) {
        const float4 q = walk(U, up, dn, at + i * n, n, uint(up[e]));
        const float x = mul(u, q).x;
        S += (a == 4 ? 8.0f * x : 1.0f) * q;
        v += a == 4 ? 4.0f * x * x - 1.0f : x;
    }
    out[t.y * P.links * P.copies + t.x] = float4(-mul(S, u).yzw, v / float(n + 1));
}

kernel void smear(
    device const float4 *in [[buffer(0)]], device const int *up [[buffer(1)]], device const int *dn [[buffer(2)]],
    constant Par &P [[buffer(3)]], device float4 *out [[buffer(4)]], device float *scale [[buffer(5)]], uint t [[thread_position_in_grid]])
{
    const uint e = t % P.links, s = e / 4, mu = e % 4, f = uint(up[e]);
    device const float4 *U = in + (t - e);
    float4 S = 0;
    for (uint nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        const uint a = uint(up[s * 4 + nu]), b = uint(dn[s * 4 + nu]), c = uint(dn[f * 4 + nu]);
        S += mul(mul(U[s * 4 + nu], U[a * 4 + mu]), inv(U[f * 4 + nu]));
        S += mul(mul(inv(U[b * 4 + nu]), U[b * 4 + mu]), U[c * 4 + nu]);
    }
    const float4 M = P.keep * U[e] + P.mix * S;
    const float r = 1.0f / length(M);
    scale[t] = r;
    out[t] = r * M;
}

kernel void attach(
    device const float4 *V [[buffer(0)]], device const float4 *W [[buffer(1)]], device const int *block [[buffer(2)]],
    constant Par &P [[buffer(3)]], device float4 *pull [[buffer(4)]], uint t [[thread_position_in_grid]])
{
    const uint e = t % P.links, k = t / P.links;
    const int b = block[e * 3];
    if (b < 0) {
        pull[t] = 0;
        return;
    }
    const float4 v = V[k * P.coarse + uint(b)], q = W[t - e + uint(block[e * 3 + 2])];
    pull[t] = -P.lam * (block[e * 3 + 1] == 0 ? mul(v, inv(q)) : mul(inv(q), v));
}

kernel void project(
    device float4 *pull [[buffer(0)]], device const float4 *out [[buffer(1)]], device const float *scale [[buffer(2)]],
    uint t [[thread_position_in_grid]])
{
    pull[t] = scale[t] * (pull[t] - dot(pull[t], out[t]) * out[t]);
}

kernel void unsmear(
    device const float4 *in [[buffer(0)]], device const int *up [[buffer(1)]], device const int *dn [[buffer(2)]],
    constant Par &P [[buffer(3)]], device const float4 *from [[buffer(4)]], device float4 *to [[buffer(5)]], uint t [[thread_position_in_grid]])
{
    const uint e = t % P.links, s = e / 4, mu = e % 4, f = uint(up[e]);
    device const float4 *U = in + (t - e), *G = from + (t - e);
    float4 S = 0;
    for (uint m = 0; m < 4; ++m) {
        if (m == mu) continue;
        const uint a = uint(up[s * 4 + m]), b = uint(dn[s * 4 + m]), c = uint(dn[f * 4 + m]);
        S += mul(mul(inv(U[b * 4 + m]), G[b * 4 + mu]), U[c * 4 + m]);
        S += mul(mul(U[s * 4 + m], G[a * 4 + mu]), inv(U[f * 4 + m]));
        S += mul(G[s * 4 + m], inv(mul(U[f * 4 + m], inv(U[a * 4 + mu]))));
        S += mul(inv(G[b * 4 + m]), mul(U[b * 4 + mu], U[c * 4 + m]));
        S += mul(mul(U[s * 4 + m], U[a * 4 + mu]), inv(G[f * 4 + m]));
        S += mul(inv(mul(inv(U[b * 4 + mu]), U[b * 4 + m])), G[c * 4 + m]);
    }
    to[t] = P.keep * G[e] + P.mix * S;
}

inline uint4 scramble(uint4 v) {
    v = v * 1664525u + 1013904223u;
    v.x += v.y * v.w; v.y += v.z * v.x; v.z += v.x * v.y; v.w += v.y * v.z;
    v ^= v >> 16u;
    v.x += v.y * v.w; v.y += v.z * v.x; v.z += v.x * v.y; v.w += v.y * v.z;
    return v;
}

kernel void advance(
    device const float4 *links [[buffer(0)]], device const float4 *grad [[buffer(1)]], constant Par &P [[buffer(2)]],
    device float4 *out [[buffer(3)]], device const float4 *next [[buffer(4)]], device const float *speed [[buffer(5)]], uint t [[thread_position_in_grid]])
{
    const uint e = t % P.links, k = t / P.links, g = k / P.coarse;
    const float4 u = links[t], ref = links[g * P.coarse * P.links + e];
    const float dt = P.dt * speed[e];
    if (dt == 0) {
        out[t] = u;
        return;
    }
    const float4 r = (float4(scramble(uint4(e, P.step, g, P.seed))) + 0.5f) * 2.3283064e-10f;
    const float a = sqrt(-2.0f * log(r.x)), b = sqrt(-2.0f * log(r.z));
    float3 n = float3(a * cos(6.2831853f * r.y), a * sin(6.2831853f * r.y), b * cos(6.2831853f * r.w));
    if (P.abelian) n.xy = 0;
    if (k % P.coarse) {
        const float4 q = mul(inv(ref), u);
        const float m = dot(q.yzw, q.yzw);
        if (m > 1e-14f) n = q.x * n + (1.0f - q.x) / m * dot(q.yzw, n) * q.yzw - cross(q.yzw, n);
    }
    const float3 pull = P.second > 0 ? 0.5f * (1.0f + P.second * dt) * (grad[t].xyz + next[t].xyz) : grad[t].xyz;
    out[t] = normalize(mul(u, expo(-dt * pull + sqrt(2.0f * dt) * n)));
}

kernel void turn(
    device const float4 *links [[buffer(0)]], device const int *dn [[buffer(1)]], device const char *corner [[buffer(2)]],
    constant Par &P [[buffer(3)]], device float4 *gauge [[buffer(4)]], uint t [[thread_position_in_grid]])
{
    const uint s = t % P.sites, k = t / P.sites, g = k / P.coarse;
    if (k % P.coarse == 0 || corner[s] > (P.pinned ? 0 : 1)) {
        gauge[t] = float4(1, 0, 0, 0);
        return;
    }
    device const float4 *W = links + k * P.links, *U = links + g * P.coarse * P.links;
    float3 d = 0;
    for (uint mu = 0; mu < 4; ++mu) {
        const uint o = s * 4 + mu, i = uint(dn[o]) * 4 + mu;
        d += mul(inv(U[i]), W[i]).yzw - mul(W[o], inv(U[o])).yzw;
    }
    gauge[t] = expo(P.align * d);
}

kernel void regauge(
    device const float4 *in [[buffer(0)]], device const int *up [[buffer(1)]], device const float4 *gauge [[buffer(2)]],
    constant Par &P [[buffer(3)]], device float4 *out [[buffer(4)]], device const float *speed [[buffer(5)]], uint t [[thread_position_in_grid]])
{
    const uint e = t % P.links, k = t / P.links;
    device const float4 *g = gauge + k * P.sites;
    out[t] = k % P.coarse && speed[e] > 0 ? normalize(mul(mul(g[e / 4], in[t]), inv(g[up[e]]))) : in[t];
}
)MSL";

struct Par {
    uint32_t sites, links, copies, step, seed, abelian, pinned, coarse;
    float dt, align, lam, keep, mix, second, coef[6];
};

struct Shape {
    uint32_t start, count, length;
};

using Path = std::vector<int>;

std::array<std::vector<Path>, 6> closed_paths() {
    std::array<std::vector<Path>, 6> out;
    for (int m = 1; m <= 4; ++m) {
        for (int n = 1; n <= 4; ++n) {
            if (n > m) {
                out[0].push_back({m, n, -m, -n});
                out[1].push_back({m, m, n, -m, -m, -n});
                out[1].push_back({m, n, n, -m, -n, -n});
                out[5].push_back({m, m, n, n, -m, -m, -n, -n});
            }
            for (int r = n + 1; r <= 4; ++r) {
                if (n != m && r != m)
                    for (int a : {-1, 1})
                        for (int b : {-1, 1}) out[2].push_back({a * n, m, -a * n, b * r, -m, -b * r});
                if (n > m) {
                    out[3].push_back({n, -m, r, -n, m, -r});
                    out[3].push_back({n, m, r, -n, -m, -r});
                    out[3].push_back({m, n, r, -m, -n, -r});
                    out[3].push_back({m, r, n, -m, -r, -n});
                }
            }
        }
    }
    out[4] = out[0];
    return out;
}

struct Engine {
    int side[4];
    uint32_t sites = 1, links = 0, groups = 0, copies = 0, coarse = 0, abelian = 0, clock = 0;
    id<MTLDevice> dev;
    id<MTLCommandQueue> queue;
    std::map<std::string, id<MTLComputePipelineState>> pipe;
    id<MTLBuffer> U, T, T2, grad, grad2, up, dn, path, shape, block, corner, speed, gauge, V, pull[2];
    std::vector<id<MTLBuffer>> level, scale;
    bool ready = false;

    id<MTLBuffer> room(size_t bytes) { return [dev newBufferWithLength:std::max<size_t>(bytes, 16) options:MTLResourceStorageModeShared]; }
    uint32_t total() const { return links * groups * copies; }

    Engine(const int32_t *l, int g, int c, int ab) {
        for (int i = 0; i < 4; ++i) {
            side[i] = l[i];
            sites *= uint32_t(l[i]);
        }
        links = sites * 4;
        groups = uint32_t(g);
        copies = uint32_t(c);
        coarse = links / 16;
        abelian = uint32_t(ab);
        dev = MTLCreateSystemDefaultDevice();
        if (!dev) return;
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kSource options:nil error:&err];
        if (!lib) {
            NSLog(@"%@", err);
            return;
        }
        for (NSString *n in @[ @"force", @"measure", @"smear", @"attach", @"project", @"unsmear", @"advance", @"turn", @"regauge" ]) {
            id<MTLComputePipelineState> p = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:n] error:&err];
            if (!p) return;
            pipe[n.UTF8String] = p;
        }
        queue = [dev newCommandQueue];
        const size_t v4 = 4 * sizeof(float);
        U = room(total() * v4);
        T = room(total() * v4);
        T2 = room(total() * v4);
        grad2 = room(total() * v4);
        grad = room(total() * v4);
        pull[0] = room(total() * v4);
        pull[1] = room(total() * v4);
        gauge = room(size_t(sites) * groups * copies * v4);
        V = room(size_t(coarse) * groups * copies * v4);
        up = room(links * 4);
        dn = room(links * 4);
        block = room(links * 12);
        corner = room(sites);
        speed = room(links * 4);
        std::fill_n(static_cast<float *>(speed.contents), links, 1.0f);
        geometry();
        ready = true;
    }

    int index(const std::array<int, 4> &x) const {
        int s = 0;
        for (int i = 0; i < 4; ++i) s = s * side[i] + (x[i] % side[i] + side[i]) % side[i];
        return s;
    }

    void geometry() {
        int32_t *u = static_cast<int32_t *>(up.contents), *d = static_cast<int32_t *>(dn.contents), *b = static_cast<int32_t *>(block.contents);
        char *c = static_cast<char *>(corner.contents);
        std::array<int, 4> x;
        for (x[0] = 0; x[0] < side[0]; ++x[0])
            for (x[1] = 0; x[1] < side[1]; ++x[1])
                for (x[2] = 0; x[2] < side[2]; ++x[2])
                    for (x[3] = 0; x[3] < side[3]; ++x[3]) {
                        const int s = index(x);
                        int odd = 0, sc = 0;
                        for (int i = 0; i < 4; ++i) {
                            odd += x[i] & 1;
                            sc = sc * (side[i] / 2) + x[i] / 2;
                        }
                        c[s] = odd == 0;
                        for (int m = 0; m < 4; ++m) {
                            auto y = x, z = x;
                            ++y[m];
                            --z[m];
                            u[s * 4 + m] = index(y);
                            d[s * 4 + m] = index(z);
                            const bool on = odd == (x[m] & 1);
                            b[(s * 4 + m) * 3] = on ? sc * 4 + m : -1;
                            b[(s * 4 + m) * 3 + 1] = x[m] & 1;
                            b[(s * 4 + m) * 3 + 2] = index(x[m] & 1 ? z : y) * 4 + m;
                        }
                    }
        std::vector<char> steps;
        std::array<Shape, 6> table;
        const auto all = closed_paths();
        for (int a = 0; a < 6; ++a) {
            std::array<std::vector<Path>, 4> rest;
            for (const Path &p : all[a]) {
                const int n = int(p.size());
                for (int k = 0; k < n; ++k) {
                    Path r;
                    for (int j = 1; j < n; ++j) r.push_back(p[k] > 0 ? p[(k + j) % n] : -p[(k - j + n) % n]);
                    rest[std::abs(p[k]) - 1].push_back(r);
                }
            }
            table[a] = {uint32_t(steps.size()), uint32_t(rest[0].size()), uint32_t(all[a][0].size() - 1)};
            for (const auto &r : rest)
                for (const Path &p : r)
                    for (int q : p) steps.push_back(char(q));
        }
        path = [dev newBufferWithBytes:steps.data() length:steps.size() options:MTLResourceStorageModeShared];
        shape = [dev newBufferWithBytes:table.data() length:sizeof(table) options:MTLResourceStorageModeShared];
    }

    void go(id<MTLComputeCommandEncoder> enc, const char *name, std::vector<id<MTLBuffer>> bufs, int slot, const Par &p, MTLSize size) {
        id<MTLComputePipelineState> s = pipe[name];
        [enc setComputePipelineState:s];
        int at = 0;
        for (id<MTLBuffer> b : bufs) {
            if (at == slot) [enc setBytes:&p length:sizeof(p) atIndex:NSUInteger(at++)];
            [enc setBuffer:b offset:0 atIndex:NSUInteger(at++)];
        }
        if (at == slot) [enc setBytes:&p length:sizeof(p) atIndex:NSUInteger(at)];
        [enc dispatchThreads:size threadsPerThreadgroup:MTLSizeMake(std::min<NSUInteger>(s.maxTotalThreadsPerThreadgroup, 256), 1, 1)];
    }

    void encode_force(id<MTLComputeCommandEncoder> enc, Par p, int smears, id<MTLBuffer> from, id<MTLBuffer> to) {
        const MTLSize all = MTLSizeMake(total(), 1, 1);
        id<MTLBuffer> last = pull[0];
        if (p.pinned) {
            while (int(level.size()) < smears) {
                level.push_back(room(total() * 16));
                scale.push_back(room(total() * 4));
            }
            for (int k = 0; k < smears; ++k) go(enc, "smear", {k ? level[k - 1] : from, up, dn, level[k], scale[k]}, 3, p, all);
            go(enc, "attach", {V, smears ? level[smears - 1] : from, block, pull[0]}, 3, p, all);
            int now = 0;
            for (int k = smears - 1; k >= 0; --k) {
                go(enc, "project", {pull[now], level[k], scale[k]}, -1, p, all);
                go(enc, "unsmear", {k ? level[k - 1] : from, up, dn, pull[now], pull[1 - now]}, 3, p, all);
                now = 1 - now;
            }
            last = pull[now];
        }
        go(enc, "force", {from, up, dn, path, shape, last, to}, 5, p, all);
    }

    Par setup(const float *coef, float lam, float alpha, float dt, float align, uint32_t seed) {
        Par p{};
        p.sites = sites;
        p.links = links;
        p.copies = groups * copies;
        p.seed = seed;
        p.abelian = abelian;
        p.pinned = lam != 0;
        p.coarse = coarse;
        p.dt = dt;
        p.align = align;
        p.lam = lam;
        p.keep = 1 - alpha;
        p.mix = alpha / 6;
        std::copy(coef, coef + 6, p.coef);
        return p;
    }

    bool finish(id<MTLCommandBuffer> cb) {
        [cb commit];
        [cb waitUntilCompleted];
        return cb.status == MTLCommandBufferStatusCompleted;
    }

    bool run(const float *coef, float lam, int smears, float alpha, float dt, float align, int steps, uint32_t seed) {
        Par p = setup(coef, lam, alpha, dt, align, seed);
        const MTLSize all = MTLSizeMake(total(), 1, 1);
        for (int done = 0; done < steps;) {
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                for (int i = 0; i < 16 && done < steps; ++i, ++done) {
                    p.step = clock++;
                    encode_force(enc, p, smears, U, grad);
                    Par q = p;
                    q.coarse = copies;
                    go(enc, "advance", {U, grad, T, grad2, speed}, 2, q, all);
                    encode_force(enc, p, smears, T, grad2);
                    q.second = abelian ? 1e-9f : 4.0f / 3.0f;
                    go(enc, "advance", {U, grad, T2, grad2, speed}, 2, q, all);
                    if (copies > 1 && align > 0) {
                        go(enc, "turn", {T2, dn, corner, gauge}, 3, q, MTLSizeMake(size_t(sites) * groups * copies, 1, 1));
                        go(enc, "regauge", {T2, up, gauge, U, speed}, 3, q, all);
                    } else {
                        std::swap(U, T2);
                    }
                }
                [enc endEncoding];
                if (!finish(cb)) return false;
            }
        }
        return true;
    }

    bool force_only(const float *coef, float lam, int smears, float alpha, float *out) {
        @autoreleasepool {
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            encode_force(enc, setup(coef, lam, alpha, 0, 0, 0), smears, U, grad);
            [enc endEncoding];
            if (!finish(cb)) return false;
        }
        std::memcpy(out, grad.contents, size_t(total()) * 16);
        return true;
    }

    bool measure_all(float *out) {
        const float none[6] = {};
        id<MTLBuffer> got = room(size_t(total()) * 6 * 16);
        @autoreleasepool {
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            go(enc, "measure", {U, up, dn, path, shape, got}, 5, setup(none, 0, 0, 0, 0, 0), MTLSizeMake(total(), 6, 1));
            [enc endEncoding];
            if (!finish(cb)) return false;
        }
        std::memcpy(out, got.contents, size_t(total()) * 6 * 16);
        return true;
    }

    bool smear_links(int smears, float alpha, float *out) {
        const float none[6] = {};
        const Par p = setup(none, 0, alpha, 0, 0, 0);
        id<MTLBuffer> a = room(size_t(total()) * 16), b = room(size_t(total()) * 16), r = room(size_t(total()) * 4);
        std::memcpy(a.contents, U.contents, size_t(total()) * 16);
        for (int k = 0; k < smears; ++k) {
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                go(enc, "smear", {a, up, dn, b, r}, 3, p, MTLSizeMake(total(), 1, 1));
                [enc endEncoding];
                if (!finish(cb)) return false;
            }
            std::swap(a, b);
        }
        std::memcpy(out, a.contents, size_t(total()) * 16);
        return true;
    }
};

}

extern "C" {

void *ym_loops_create(const int32_t *side, int groups, int copies, int abelian) {
    auto *e = new Engine(side, groups, copies, abelian);
    if (e->ready) return e;
    delete e;
    return nullptr;
}

void ym_loops_destroy(void *h) { delete static_cast<Engine *>(h); }
float *ym_loops_links(void *h) { return static_cast<float *>(static_cast<Engine *>(h)->U.contents); }
float *ym_loops_speed(void *h) { return static_cast<float *>(static_cast<Engine *>(h)->speed.contents); }
char *ym_loops_corner(void *h) { return static_cast<char *>(static_cast<Engine *>(h)->corner.contents); }
float *ym_loops_blocks(void *h) { return static_cast<float *>(static_cast<Engine *>(h)->V.contents); }

int ym_loops_run(void *h, const float *coef, float lam, int smears, float alpha, float dt, float align, int steps, uint32_t seed) {
    return static_cast<Engine *>(h)->run(coef, lam, smears, alpha, dt, align, steps, seed) ? 0 : -1;
}

int ym_loops_force(void *h, const float *coef, float lam, int smears, float alpha, float *out) {
    return static_cast<Engine *>(h)->force_only(coef, lam, smears, alpha, out) ? 0 : -1;
}

int ym_loops_measure(void *h, float *out) { return static_cast<Engine *>(h)->measure_all(out) ? 0 : -1; }

int ym_loops_smear(void *h, int smears, float alpha, float *out) { return static_cast<Engine *>(h)->smear_links(smears, alpha, out) ? 0 : -1; }

}
