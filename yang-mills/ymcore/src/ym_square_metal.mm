#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <map>
#include <string>
#include <vector>

static NSString *const kSource = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct Par { uint n; uint axis; float beta; float top; float c[9]; float mix[16]; float noise; uint seed; };

inline uint fibre(uint f, uint axis, uint n, thread uint &stride) {
    const uint m = n * n;
    if (axis == 0) { stride = m * n; return f; }
    if (axis == 1) { stride = m; return (f / m) * m * n + f % m; }
    if (axis == 2) { stride = n; return (f / n) * m + f % n; }
    stride = 1;
    return f * n;
}

kernel void weight(device const float4 *left [[buffer(0)]], device const float4 *right [[buffer(1)]],
                   device const float *tilt [[buffer(2)]], device float *root [[buffer(3)]],
                   constant Par &p [[buffer(4)]], uint2 at [[thread_position_in_grid]]) {
    const uint n = p.n, a = at.y, b = at.x;
    const float s = p.beta * dot(left[a], right[b]) + tilt[a / n] + tilt[n + a % n] + tilt[2 * n + b / n] + tilt[3 * n + b % n];
    root[a * n * n + b] = exp(0.5f * (s - p.top));
}

kernel void gather(device const float *root [[buffer(0)]], device const float *v [[buffer(1)]],
                   device const float *den [[buffer(2)]], device float *t [[buffer(3)]],
                   constant Par &p [[buffer(4)]], uint f [[thread_position_in_grid]]) {
    uint stride;
    const uint base = fibre(f, p.axis, p.n, stride);
    float s = 0;
    for (uint i = 0; i < p.n; ++i) s += root[base + i * stride] * v[base + i * stride];
    t[f] = s * den[f];
}

kernel void scatter(device const float *root [[buffer(0)]], device const float *t [[buffer(1)]],
                    device const float *den [[buffer(2)]], device float *out [[buffer(3)]],
                    constant Par &p [[buffer(4)]], uint at [[thread_position_in_grid]]) {
    const uint n = p.n, m = n * n, c = m * n;
    const uint f0 = at % c, f1 = (at / c) * m + at % m, f2 = (at / m) * n + at % n, f3 = at / n;
    out[at] = root[at] * (t[f0] * den[f0] + t[c + f1] * den[c + f1] + t[2 * c + f2] * den[2 * c + f2] + t[3 * c + f3] * den[3 * c + f3]);
}

kernel void start(device const float4 *group [[buffer(0)]], device const float *root [[buffer(1)]],
                  device float *v [[buffer(2)]], constant Par &p [[buffer(3)]], uint at [[thread_position_in_grid]]) {
    const uint n = p.n;
    uint h = at * 747796405u + p.seed * 2891336453u;
    h = ((h >> ((h >> 28) + 4)) ^ h) * 277803737u;
    const uint e[4] = {at / (n * n * n), (at / (n * n)) % n, (at / n) % n, at % n};
    float s = p.noise * (float((h >> 22) ^ h) * 4.6566e-10f - 1.0f);
    for (uint i = 0; i < 4; ++i) s += dot(float4(p.mix[4 * i], p.mix[4 * i + 1], p.mix[4 * i + 2], p.mix[4 * i + 3]), group[e[i]]);
    v[at] = root[at] * s;
}

kernel void dots(device const float *a [[buffer(0)]], device const float *b [[buffer(1)]],
                 device float *out [[buffer(2)]], constant Par &p [[buffer(3)]], uint at [[thread_position_in_grid]]) {
    const uint total = p.n * p.n * p.n * p.n, first = at * 1024, last = min(first + 1024, total);
    float s = 0;
    for (uint i = first; i < last; ++i) s += a[i] * b[i];
    out[at] = s;
}

kernel void shift(device float *v [[buffer(0)]], device const float *root [[buffer(1)]],
                  constant Par &p [[buffer(2)]], uint at [[thread_position_in_grid]]) {
    v[at] = p.c[1] * (v[at] - p.c[0] * root[at]);
}

kernel void residue(device const float *x [[buffer(0)]], device const float *image [[buffer(1)]],
                    device float *r [[buffer(2)]], constant Par &p [[buffer(3)]], uint at [[thread_position_in_grid]]) {
    r[at] = image[at] - p.c[0] * x[at];
}

kernel void turn(device float *x [[buffer(0)]], device const float *r [[buffer(1)]], device float *q [[buffer(2)]],
                 constant Par &p [[buffer(3)]], uint at [[thread_position_in_grid]]) {
    const float move = p.c[1] * r[at] + p.c[2] * q[at];
    x[at] = p.c[0] * x[at] + move;
    q[at] = move;
}
)MSL";

struct Par {
    uint32_t n, axis;
    float beta, top, c[9], mix[16], noise;
    uint32_t seed;
};

static bool top_vector(const std::array<std::array<double, 3>, 3> &A, const std::array<std::array<double, 3>, 3> &G, int k, double *value, double *vec) {
    double L[3][3] = {}, M[3][3], Q[3][3] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, inv[3][3] = {};
    for (int i = 0; i < k; ++i)
        for (int j = 0; j <= i; ++j) {
            double s = G[i][j];
            for (int l = 0; l < j; ++l) s -= L[i][l] * L[j][l];
            if (i == j) {
                if (s <= 1e-12 * G[i][i]) return false;
                L[i][i] = std::sqrt(s);
            } else L[i][j] = s / L[j][j];
        }
    for (int i = 0; i < k; ++i) {
        inv[i][i] = 1 / L[i][i];
        for (int j = 0; j < i; ++j) {
            double s = 0;
            for (int l = j; l < i; ++l) s -= L[i][l] * inv[l][j];
            inv[i][j] = s / L[i][i];
        }
    }
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j) {
            M[i][j] = 0;
            for (int a = 0; a < k; ++a)
                for (int b = 0; b < k; ++b) M[i][j] += inv[i][a] * A[a][b] * inv[j][b];
        }
    for (int sweep = 0; sweep < 60; ++sweep)
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j) {
                if (std::fabs(M[i][j]) < 1e-15) continue;
                const double th = (M[j][j] - M[i][i]) / (2 * M[i][j]);
                const double t = (th >= 0 ? 1 : -1) / (std::fabs(th) + std::sqrt(th * th + 1)), c = 1 / std::sqrt(t * t + 1), s = t * c;
                for (int l = 0; l < k; ++l) {
                    const double a = M[l][i], b = M[l][j];
                    M[l][i] = c * a - s * b, M[l][j] = s * a + c * b;
                }
                for (int l = 0; l < k; ++l) {
                    const double a = M[i][l], b = M[j][l];
                    M[i][l] = c * a - s * b, M[j][l] = s * a + c * b;
                }
                for (int l = 0; l < k; ++l) {
                    const double a = Q[l][i], b = Q[l][j];
                    Q[l][i] = c * a - s * b, Q[l][j] = s * a + c * b;
                }
            }
    int best = 0;
    for (int i = 1; i < k; ++i)
        if (M[i][i] > M[best][best]) best = i;
    *value = M[best][best];
    for (int i = 0; i < 3; ++i) {
        vec[i] = 0;
        if (i < k)
            for (int j = 0; j < k; ++j) vec[i] += inv[j][i] * Q[j][best];
    }
    return true;
}

struct Square {
    uint32_t n;
    size_t total, cube;
    id<MTLDevice> dev;
    id<MTLCommandQueue> queue;
    std::map<std::string, id<MTLComputePipelineState>> pipe;
    id<MTLBuffer> group, left, right, tilt, root, den, one, t, x, ax, r, ar, q, aq, sum;

    id<MTLBuffer> room(size_t floats) { return [dev newBufferWithLength:std::max<size_t>(4 * floats, 16) options:MTLResourceStorageModeShared]; }

    bool init(const float *elements) {
        dev = MTLCreateSystemDefaultDevice();
        if (!dev) return false;
        queue = [dev newCommandQueue];
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kSource options:nil error:&err];
        if (!lib) {
            std::fprintf(stderr, "square: %s\n", err.localizedDescription.UTF8String);
            return false;
        }
        for (NSString *name in lib.functionNames) {
            pipe[name.UTF8String] = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:name] error:&err];
            if (!pipe[name.UTF8String]) return false;
        }
        cube = size_t(n) * n * n, total = cube * n;
        group = [dev newBufferWithBytes:elements length:16 * size_t(n) options:MTLResourceStorageModeShared];
        left = room(4 * size_t(n) * n), right = room(4 * size_t(n) * n), tilt = room(4 * n);
        root = room(total), x = room(total), ax = room(total), r = room(total), ar = room(total), q = room(total), aq = room(total);
        den = room(4 * cube), one = room(4 * cube), t = room(4 * cube), sum = room(total / 1024 + 1);
        std::fill_n((float *)one.contents, 4 * cube, 1.0f);
        return sum != nil && aq != nil;
    }

    void go(id<MTLComputeCommandEncoder> enc, const char *name, std::vector<std::pair<id<MTLBuffer>, size_t>> bufs, const Par &p, MTLSize size) {
        id<MTLComputePipelineState> s = pipe[name];
        [enc setComputePipelineState:s];
        for (size_t i = 0; i < bufs.size(); ++i) [enc setBuffer:bufs[i].first offset:4 * bufs[i].second atIndex:i];
        [enc setBytes:&p length:sizeof(p) atIndex:bufs.size()];
        [enc dispatchThreads:size threadsPerThreadgroup:MTLSizeMake(std::min<NSUInteger>(s.maxTotalThreadsPerThreadgroup, 256), 1, 1)];
        [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
    }

    template <class F> bool run(F &&body) {
        id<MTLCommandBuffer> cb = [queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        body(enc);
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        return cb.status == MTLCommandBufferStatusCompleted;
    }

    double dot(id<MTLBuffer> a, id<MTLBuffer> b, Par p) {
        const size_t parts = (total + 1023) / 1024;
        if (!run([&](id<MTLComputeCommandEncoder> enc) { go(enc, "dots", {{a, 0}, {b, 0}, {sum, 0}}, p, MTLSizeMake(parts, 1, 1)); })) return NAN;
        const float *s = (const float *)sum.contents;
        double out = 0;
        for (size_t i = 0; i < parts; ++i) out += s[i];
        return out;
    }

    bool clean(id<MTLBuffer> v, double scale, double rr, Par p) {
        p.c[0] = float(dot(root, v, p) / rr), p.c[1] = float(scale);
        return run([&](id<MTLComputeCommandEncoder> enc) { go(enc, "shift", {{v, 0}, {root, 0}}, p, MTLSizeMake(total, 1, 1)); });
    }

    bool apply(id<MTLBuffer> v, id<MTLBuffer> out, double rr, Par p) {
        const bool ok = run([&](id<MTLComputeCommandEncoder> enc) {
            for (uint32_t a = 0; a < 4; ++a) {
                p.axis = a;
                go(enc, "gather", {{root, 0}, {v, 0}, {den, a * cube}, {t, a * cube}}, p, MTLSizeMake(cube, 1, 1));
            }
            go(enc, "scatter", {{root, 0}, {t, 0}, {den, 0}, {out, 0}}, p, MTLSizeMake(total, 1, 1));
        });
        return ok && clean(out, 1, rr, p);
    }

    int solve(float beta, const float *fields, const float *mix, int steps, double tol, uint32_t seed, double *out) {
        const float *g = (const float *)group.contents;
        float *l = (float *)left.contents, *rt = (float *)right.contents, *h = (float *)tilt.contents;
        for (uint32_t i = 0; i < n; ++i)
            for (uint32_t j = 0; j < n; ++j) {
                const float *a = g + 4 * i, *b = g + 4 * j;
                float *z = l + 4 * (size_t(i) * n + j), *w = rt + 4 * (size_t(i) * n + j);
                z[0] = a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3];
                z[1] = a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2];
                z[2] = a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1];
                z[3] = a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0];
                w[0] = z[0], w[1] = -z[1], w[2] = -z[2], w[3] = -z[3];
            }
        double top = std::fabs(beta);
        for (int a = 0; a < 4; ++a) {
            double size = 0;
            for (int c = 0; c < 4; ++c) size += double(fields[4 * a + c]) * fields[4 * a + c];
            top += std::sqrt(size);
            for (uint32_t i = 0; i < n; ++i) {
                h[a * n + i] = 0;
                for (int c = 0; c < 4; ++c) h[a * n + i] += fields[4 * a + c] * g[4 * i + c];
            }
        }
        Par p = {};
        p.n = n, p.beta = beta, p.top = float(top), p.seed = seed, p.noise = 0.05f;
        std::copy_n(mix, 16, p.mix);
        bool ok = run([&](id<MTLComputeCommandEncoder> enc) {
            go(enc, "weight", {{left, 0}, {right, 0}, {tilt, 0}, {root, 0}}, p, MTLSizeMake(size_t(n) * n, size_t(n) * n, 1));
            for (uint32_t a = 0; a < 4; ++a) {
                p.axis = a;
                go(enc, "gather", {{root, 0}, {root, 0}, {one, a * cube}, {den, a * cube}}, p, MTLSizeMake(cube, 1, 1));
            }
            go(enc, "start", {{group, 0}, {root, 0}, {x, 0}}, p, MTLSizeMake(total, 1, 1));
        });
        if (!ok) return -1;
        float *d = (float *)den.contents;
        for (size_t i = 0; i < 4 * cube; ++i) d[i] = 1 / std::sqrt(d[i]);
        const double rr = dot(root, root, p);
        ok = clean(x, 1, rr, p) && clean(x, 1 / std::sqrt(dot(x, x, p)), rr, p) && apply(x, ax, rr, p);
        double value = 0, left_over = 1;
        bool have = false;
        int it = 0;
        for (; ok && it < steps; ++it) {
            const double xx = dot(x, x, p);
            value = dot(x, ax, p) / xx;
            p.c[0] = float(value);
            ok = run([&](id<MTLComputeCommandEncoder> enc) { go(enc, "residue", {{x, 0}, {ax, 0}, {r, 0}}, p, MTLSizeMake(total, 1, 1)); });
            left_over = std::sqrt(dot(r, r, p) / xx);
            if (!ok || left_over < tol) break;
            ok = clean(r, 1, rr, p) && apply(r, ar, rr, p);
            const int k = have ? 3 : 2;
            id<MTLBuffer> v[3] = {x, r, q}, w[3] = {ax, ar, aq};
            std::array<std::array<double, 3>, 3> A = {}, G = {};
            for (int i = 0; i < k; ++i)
                for (int j = 0; j <= i; ++j) {
                    A[i][j] = A[j][i] = dot(v[i], w[j], p);
                    G[i][j] = G[j][i] = dot(v[i], v[j], p);
                }
            double best, c[3];
            if (!top_vector(A, G, k, &best, c) && !top_vector(A, G, 2, &best, c)) break;
            if (!have) {
                std::fill_n((float *)q.contents, total, 0.0f);
                std::fill_n((float *)aq.contents, total, 0.0f);
            }
            for (int i = 0; i < 3; ++i) p.c[i] = float(c[i]);
            ok = run([&](id<MTLComputeCommandEncoder> enc) {
                go(enc, "turn", {{x, 0}, {r, 0}, {q, 0}}, p, MTLSizeMake(total, 1, 1));
                go(enc, "turn", {{ax, 0}, {ar, 0}, {aq, 0}}, p, MTLSizeMake(total, 1, 1));
            });
            have = true;
            if (it % 8 == 7) ok = ok && clean(x, 1, rr, p) && apply(x, ax, rr, p);
        }
        ok = ok && clean(x, 1, rr, p) && apply(x, ax, rr, p);
        out[0] = dot(x, ax, p) / dot(x, x, p) - 3, out[1] = left_over, out[2] = it;
        return ok ? 0 : -1;
    }
};

extern "C" {
void *ym_square_create(int32_t n, const float *elements) {
    auto *s = new Square();
    s->n = uint32_t(n);
    if (!s->init(elements)) {
        delete s;
        return nullptr;
    }
    return s;
}
void ym_square_destroy(void *s) { delete static_cast<Square *>(s); }
int ym_square_solve(void *s, float beta, const float *fields, const float *mix, int32_t steps, double tol, uint32_t seed, double *out) {
    return static_cast<Square *>(s)->solve(beta, fields, mix, steps, tol, seed, out);
}
}
