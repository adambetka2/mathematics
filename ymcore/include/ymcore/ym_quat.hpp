#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>

namespace ymcore {

/* ============================================================================
 * Fast Deterministic PRNG (xoshiro256++ + splitmix64 + Box-Muller)
 * ============================================================================ */
struct Rng {
    uint64_t s[4];
    int has_spare = 0;
    double spare = 0.0;

    static inline uint64_t rotl64(uint64_t x, int k) {
        return (x << k) | (x >> (64 - k));
    }

    static inline uint64_t splitmix64(uint64_t &x) {
        uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }

    inline void seed(uint64_t seed_val) {
        uint64_t x = seed_val;
        for (int i = 0; i < 4; ++i) s[i] = splitmix64(x);
        has_spare = 0;
        spare = 0.0;
    }

    inline uint64_t next_u64() {
        const uint64_t res = rotl64(s[0] + s[3], 23) + s[0];
        const uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl64(s[3], 45);
        return res;
    }

    inline double uniform() {
        return static_cast<double>(next_u64() >> 11) * (1.0 / 9007199254740992.0);
    }

    inline double uniform_open() {
        double u = uniform();
        return (u < 1e-15) ? 1e-15 : ((u > 1.0 - 1e-15) ? (1.0 - 1e-15) : u);
    }

    inline double normal() {
        if (has_spare) {
            has_spare = 0;
            return spare;
        }
        double u1 = uniform_open();
        double u2 = uniform();
        double mag = std::sqrt(-2.0 * std::log(u1));
        double ang = 6.283185307179586476925286766559 * u2;
        spare = mag * std::sin(ang);
        has_spare = 1;
        return mag * std::cos(ang);
    }
};

/* ============================================================================
 * Unit Quaternion Algebra for SU(2) = S^3 (Zero-Overhead, Zero-Trig Transport)
 * Convention: U = a * I + i * (b * sigma_1 + c * sigma_2 + d * sigma_3)
 *             Tr(U) / 2 = a,   Wilson plaquette action S_W = -beta * sum_p a(U_p)
 * ============================================================================ */
struct alignas(32) Quat {
    double a, b, c, d;
};

static inline Quat qmul(Quat x, Quat y) {
    return {
        x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
        x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c,
        x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
        x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a
    };
}

static inline Quat qconj(Quat x) { return {x.a, -x.b, -x.c, -x.d}; }
static inline Quat qadd(Quat x, Quat y) { return {x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d}; }
static inline Quat qsub(Quat x, Quat y) { return {x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d}; }
static inline Quat qscale(Quat x, double s) { return {x.a * s, x.b * s, x.c * s, x.d * s}; }
static inline double qdot(Quat x, Quat y) { return x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d; }

static inline Quat qnorm(Quat x) {
    double n2 = qdot(x, x);
    double inv = (n2 > 1e-30) ? (1.0 / std::sqrt(n2)) : 1.0;
    return {x.a * inv, x.b * inv, x.c * inv, x.d * inv};
}

static inline Quat qexp_im(double vx, double vy, double vz) {
    double n2 = vx * vx + vy * vy + vz * vz;
    if (n2 < 1e-10) {
        double s = 1.0 - n2 * (1.0 / 6.0 - n2 * (1.0 / 120.0));
        double c = 1.0 - n2 * (0.5 - n2 * (1.0 / 24.0));
        return {c, s * vx, s * vy, s * vz};
    }
    double n = std::sqrt(n2);
    double s = std::sin(n) / n;
    return {std::cos(n), s * vx, s * vy, s * vz};
}

static inline void qlog_im(Quat q, double &ox, double &oy, double &oz) {
    double im2 = q.b * q.b + q.c * q.c + q.d * q.d;
    if (im2 < 1e-24) {
        if (q.a >= 0.0) {
            ox = q.b; oy = q.c; oz = q.d;
        } else {
            ox = 3.14159265358979323846; oy = 0.0; oz = 0.0;
        }
        return;
    }
    double im = std::sqrt(im2);
    double th = std::atan2(im, q.a);
    double fac = th / im;
    ox = fac * q.b;
    oy = fac * q.c;
    oz = fac * q.d;
}

/* Ad(q)(v) = q * (0, v) * q^* */
static inline void qad_vec(Quat q, double vx, double vy, double vz,
                           double &ox, double &oy, double &oz) {
    double tx = 2.0 * (q.c * vz - q.d * vy);
    double ty = 2.0 * (q.d * vx - q.b * vz);
    double tz = 2.0 * (q.b * vy - q.c * vx);
    ox = vx + q.a * tx + (q.c * tz - q.d * ty);
    oy = vy + q.a * ty + (q.d * tx - q.b * tz);
    oz = vz + q.a * tz + (q.b * ty - q.c * tx);
}

/* Ad(q^*)(v) = q^* * (0, v) * q */
static inline void qad_conj_vec(Quat q, double vx, double vy, double vz,
                                double &ox, double &oy, double &oz) {
    double ux = -q.b, uy = -q.c, uz = -q.d;
    double tx = 2.0 * (uy * vz - uz * vy);
    double ty = 2.0 * (uz * vx - ux * vz);
    double tz = 2.0 * (ux * vy - uy * vx);
    ox = vx + q.a * tx + (uy * tz - uz * ty);
    oy = vy + q.a * ty + (uz * tx - ux * tz);
    oz = vz + q.a * tz + (ux * ty - uy * tx);
}

/*
 * ZERO-TRIG, ZERO-SQRT Exact Levi-Civita Parallel Transport P_{U -> V}(w) on S^3!
 * Given rel = U^* V = (a, u) with cos(r) = a, sin(r) = |u|, n = u / |u|:
 *   P_{U->V}(w) = cos(r)*w + (1 - cos(r))*(n.w)*n - sin(r)*(n x w)
 *               = a*w + ((1 - a) / |u|^2)*(u.w)*u - (u x w)
 * Exact to machine precision with ZERO trig and ZERO sqrt!
 */
static inline void lc_parallel_transport_zero_trig(Quat rel,
                                                   double wx, double wy, double wz,
                                                   double &ox, double &oy, double &oz) {
    double im2 = rel.b * rel.b + rel.c * rel.c + rel.d * rel.d;
    if (im2 < 1e-22) {
        ox = wx; oy = wy; oz = wz;
        return;
    }
    double ca = rel.a;
    if (ca > 1.0) ca = 1.0;
    if (ca < -1.0) ca = -1.0;
    double c_par = (1.0 - ca) / im2;
    double uw = rel.b * wx + rel.c * wy + rel.d * wz;
    double cx = rel.c * wz - rel.d * wy;
    double cy = rel.d * wx - rel.b * wz;
    double cz = rel.b * wy - rel.c * wx;
    ox = ca * wx + c_par * uw * rel.b - cx;
    oy = ca * wy + c_par * uw * rel.c - cy;
    oz = ca * wz + c_par * uw * rel.d - cz;
}

/* Kennedy-Pendleton exact SU(2) heatbath sampling of dU ~ exp(kappa * a(U)) */
static inline Quat su2_kp_sample(double kappa, Rng &rng) {
    if (kappa < 1e-12) {
        // Uniform on S^3 via 4 standard normals
        Quat q{rng.normal(), rng.normal(), rng.normal(), rng.normal()};
        return qnorm(q);
    }
    double a0 = 1.0;
    for (int tries = 0; tries < 256; ++tries) {
        double r1 = rng.uniform_open();
        double r2 = rng.uniform_open();
        double r3 = rng.uniform_open();
        double c = std::cos(6.283185307179586476925286766559 * r2);
        double d2 = -(std::log(r1) + std::log(r3) * c * c) / (2.0 * kappa);
        if (d2 > 1.0) continue;
        double r4 = rng.uniform();
        if (r4 * r4 <= 1.0 - d2) {
            a0 = 1.0 - 2.0 * d2;
            break;
        }
    }
    double s = std::sqrt(std::max(0.0, 1.0 - a0 * a0));
    double z = 2.0 * rng.uniform() - 1.0;
    double phi = 6.283185307179586476925286766559 * rng.uniform();
    double rxy = std::sqrt(std::max(0.0, 1.0 - z * z));
    return {a0, s * rxy * std::cos(phi), s * rxy * std::sin(phi), s * z};
}

} // namespace ymcore
