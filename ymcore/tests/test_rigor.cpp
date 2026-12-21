#include "ymcore/ym_api.h"

#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <vector>

static double now_sec() {
    using clk = std::chrono::steady_clock;
    static auto t0 = clk::now();
    return std::chrono::duration<double>(clk::now() - t0).count();
}

int main() {
    int nt = ym_init(0);
    printf("=== ymcore C++ rigor & performance self-test (P-core threads=%d) ===\n", nt);

    // 1. Directed rounding self-test across ALL pool threads + Metal GPU
    double lo64 = 0, hi64 = 0;
    float lo32 = 0, hi32 = 0;
    int neon_ok = 0, metal_ok = 0;
    int rc = ym_self_test_directed_rounding(&lo64, &hi64, &lo32, &hi32, &neon_ok, &metal_ok);
    char mname[128] = "none";
    if (ym_has_metal()) ym_metal_device_name(mname, sizeof(mname));
    printf("  [1] directed rounding: rc=%d neon_ok=%d metal=%d (%s) metal_ok=%d\n",
           rc, neon_ok, ym_has_metal(), mname, metal_ok);
    assert(rc == 0 && neon_ok == 1);
    assert(lo64 == 1.0 && hi64 == std::nextafter(1.0, INFINITY));
    assert(lo32 == 1.0f && hi32 == std::nextafterf(1.0f, INFINITY));

    // 2. MPFR interval Bessel & LP poly certifier benchmark
    {
        double t0 = now_sec();
        double u_lo[12], u_hi[12];
        assert(ym_mpfr_bessel_ratios_iv(1.022, 11, 128, 34, u_lo, u_hi) == 0);
        assert(u_lo[2] <= u_hi[2] && (u_hi[2] - u_lo[2]) < 1e-15);
        // Sample 5-moment polynomial check at n_sub = 2400
        double coeffs[6] = {0.0, 1e-6, 1e-5, 1e-5, 1e-6, 1e-7};
        double def = -1.0;
        double t1 = now_sec();
        assert(ym_certify_bessel_ratio_poly_iv(1.022, 2, 7, 5.0, 5, coeffs, 2400, 128, 30, &def) == 0);
        double dt = (now_sec() - t1) * 1000.0;
        printf("  [2] MPFR Bessel u_{1/2}(1.022)=[%.15f, %.15f], 2400-sub LP iv cert in %.2f ms (def=%.4e)\n",
               u_lo[2], u_hi[2], dt, def);
        (void)t0;
    }

    // 3. Section 4 controls benchmark (compare against 13.36s Python baseline!)
    {
        double c_tup[3] = {1.122, 1.073, 0.391};
        ym_section4_res_t s4{};
        assert(ym_section4_controls(1.022, c_tup, &s4) == 0);
        printf("  [3] Section 4 controls: exact_su2=(%.4f,%.4f,%.4f) ab43_inf=%.6f in %.3f s\n",
               s4.exact_su2_bare[0], s4.exact_su2_bare[1], s4.exact_su2_bare[2],
               s4.global_inf_ab43, s4.wall_sec);
        assert(s4.u1_diverged[0] == 1 && s4.u1_iter[0] == 9);
        assert(s4.u1_diverged[4] == 1 && s4.u1_iter[4] == 6);
        assert(std::abs(s4.global_inf_ab43 - 1.0459063925824599) < 1e-7);
    }

    // 4. Section 3 exact K4 std (DMAX=11, DMAX_V=13, full 37-channel audit) benchmark at beta=1.022!
    {
        double M_tup[4] = {1.0072, 1.0072, 1.0440, 1.0155};
        double c_tup[3] = {1.122, 1.073, 0.391};
        double E_tup[3] = {1.0186120075541036, 1.0370227643681145, 1.0768506362847867};
        double cl_tup[3] = {0.01711718373961125, 0.032205892484098296, 0.18363210538545366};
        int32_t max_eta[10] = {0, 0, 0, 1, 1, 2, 3, 3, 4, 5};
        ym_section3_res_t s3{};
        assert(ym_section3_solve(1.022, M_tup, c_tup, E_tup, cl_tup, max_eta,
                                 0.0002, 0.55, 0.40, 11, 13, 1, 1, 1, &s3) == 0);
        printf("  [4] Section 3 (DMAX=11, DMAX_V=13, exact GMP 6j^2, AUDIT 37): %.3f s\n", s3.wall_sec);
        printf("      std4_ub=%.6f (ref 8.415089), core_max=%.6f (ref 0.994936), audit_max=%.6f (ref 0.992176), kt=%d ok_M=%d\n",
               s3.std4_ub, s3.core_max, s3.audit_max, s3.kt_verified, s3.ok_M);
        printf("      M_req=(%.6f, %.6f, %.6f, %.6f)\n",
               s3.M_req[0], s3.M_req[1], s3.M_req[2], s3.M_req[3]);
        assert(s3.converged == 1 && s3.kt_verified == 1 && s3.ok_M == 1);
        assert(std::abs(s3.std4_ub - 8.415088847653802) < 1e-6);
        assert(std::abs(s3.core_max - 0.9949357077216501) < 1e-6);
        assert(std::abs(s3.audit_max - 0.9921762567051721) < 1e-6);
    }

    // 5. Symgraph build (L=4 no-8-ALL: 1,557,292 orbits, 12,017,969 edges) + coset verify!
    {
        double t0 = now_sec();
        ym_symgraph_t *g = ym_symgraph_build_hypercube_no8(4, 7, nullptr, 1);
        double dt = now_sec() - t0;
        assert(g != nullptr);
        ym_symgraph_view_t v{};
        assert(ym_symgraph_get_view(g, &v) == 0);
        printf("  [5] Symgraph B_4 no-8-ALL cold build: nE=%d n_orb5=%d n_orb7=%d nnz7=%lld coset_blk=%d in %.3f s\n",
               v.nE, v.n_orb5, v.n_orb7, (long long)v.nnz7, v.coset_block_size, dt);
        assert(v.nE == 2304 && v.n_orb5 == 25642 && v.n_orb7 == 1557292 && v.nnz7 == 12017969);
        assert(v.coset_block_size == 8);
        ym_symgraph_free(g);
    }

    printf("=== ALL C++ RIGOR & PARITY TESTS PASSED ===\n");
    return 0;
}
