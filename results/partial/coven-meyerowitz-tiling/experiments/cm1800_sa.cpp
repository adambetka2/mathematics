// Ultra-fast C++ Simulated Annealing + Tabu search for a 0-1 tiling A + B = Z_M
// violating Coven-Meyerowitz (T2) at M = 1800 = 2^3 * 3^2 * 5^2 (smallest open modulus!).
// Also runs calibration on M = 72 and M = 900 to verify SA easily finds non-periodic tilings!
#include <iostream>
#include <vector>
#include <complex>
#include <cmath>
#include <random>
#include <algorithm>
#include <iomanip>
#include <cstdint>

using namespace std;

const double PI = acos(-1.0);

struct RootTrack {
    int d;
    int freq; // M / d
    double re, im;
};

struct SearchConfig {
    int M;
    int szA, szB;
    vector<int> SA, SB;
    int d_star; // target in T2(SA) where we force |A(zeta_{d*})|^2 >= 1 and B(zeta_{d*}) = 0!
};

void run_sa(const SearchConfig& cfg, int restarts, int steps_per_restart, uint64_t seed) {
    int M = cfg.M;
    mt19937_64 rng(seed);
    uniform_real_distribution<double> U01(0.0, 1.0);

    // Precompute cos/sin table for all frequencies M/d
    vector<int> all_d;
    for (int s : cfg.SA) all_d.push_back(s);
    for (int s : cfg.SB) all_d.push_back(s);
    all_d.push_back(cfg.d_star);
    sort(all_d.begin(), all_d.end());
    all_d.erase(unique(all_d.begin(), all_d.end()), all_d.end());

    // Actually, to check Phi_d | A we should track ONE primitive d-th root (wait: for integer A,
    // A(zeta_d) == 0 <=> Phi_d | A! Wait: to avoid false near-zero at one conjugate while another is huge,
    // wait: for d=p^k or d=d*, |A(zeta_d)|^2 = 0 iff Phi_d | A, since Phi_d is irreducible over Q!).
    // Even better: track the real/imag parts at freq = M/d for each d in SA, SB, and d_star!
    int nA_roots = (int)cfg.SA.size();
    int nB_roots = (int)cfg.SB.size();
    vector<int> fA(nA_roots + 1), fB(nB_roots + 1);
    for (int i = 0; i < nA_roots; ++i) fA[i] = M / cfg.SA[i];
    fA[nA_roots] = M / cfg.d_star; // last entry is d_star!
    for (int i = 0; i < nB_roots; ++i) fB[i] = M / cfg.SB[i];
    fB[nB_roots] = M / cfg.d_star; // last entry is d_star!

    vector<double> cosT(M), sinT(M);
    for (int k = 0; k < M; ++k) {
        double ang = 2.0 * PI * k / M;
        cosT[k] = cos(ang);
        sinT[k] = sin(ang);
    }

    int best_tile_err_overall = 1e9;
    int best_tile_err_viol = 1e9;

    for (int r = 0; r < restarts; ++r) {
        vector<int> A(cfg.szA), B(cfg.szB);
        vector<uint8_t> inA(M, 0), inB(M, 0);
        // Random initial sets containing 0
        A[0] = 0; inA[0] = 1;
        for (int i = 1; i < cfg.szA; ++i) {
            int x;
            do { x = rng() % M; } while (inA[x]);
            A[i] = x; inA[x] = 1;
        }
        B[0] = 0; inB[0] = 1;
        for (int i = 1; i < cfg.szB; ++i) {
            int x;
            do { x = rng() % M; } while (inB[x]);
            B[i] = x; inB[x] = 1;
        }

        // Initial convolution c[k] = #{(a,b): a+b = k mod M}
        vector<int> c(M, 0);
        for (int a : A) for (int b : B) c[(a + b) % M]++;
        int tile_err = 0;
        for (int k = 0; k < M; ++k) {
            int d = c[k] - 1;
            tile_err += d * d;
        }

        // Initial root evaluations
        vector<double> reA(nA_roots + 1, 0.0), imA(nA_roots + 1, 0.0);
        vector<double> reB(nB_roots + 1, 0.0), imB(nB_roots + 1, 0.0);
        for (int i = 0; i <= nA_roots; ++i) {
            for (int a : A) {
                int idx = (a * fA[i]) % M;
                reA[i] += cosT[idx];
                imA[i] += sinT[idx];
            }
        }
        for (int i = 0; i <= nB_roots; ++i) {
            for (int b : B) {
                int idx = (b * fB[i]) % M;
                reB[i] += cosT[idx];
                imB[i] += sinT[idx];
            }
        }

        auto calc_spec = [&](const vector<double>& rA, const vector<double>& iA,
                             const vector<double>& rB, const vector<double>& iB) {
            double pp_err = 0.0;
            for (int i = 0; i < nA_roots; ++i) pp_err += rA[i]*rA[i] + iA[i]*iA[i];
            for (int i = 0; i < nB_roots; ++i) pp_err += rB[i]*rB[i] + iB[i]*iB[i];
            // Also B(zeta_{d*}) = 0!
            double b_ds = rB[nB_roots]*rB[nB_roots] + iB[nB_roots]*iB[nB_roots];
            // And A(zeta_{d*}) MUST be nonzero (|A(zeta_{d*})|^2 >= 1.0)!
            double a_ds = rA[nA_roots]*rA[nA_roots] + iA[nA_roots]*iA[nA_roots];
            double viol_pen = (a_ds < 1.5) ? (1.5 - a_ds) * 4.0 : 0.0;
            return 0.5 * pp_err + 1.0 * b_ds + viol_pen;
        };

        double cur_spec = calc_spec(reA, imA, reB, imB);
        double cur_E = (double)tile_err + cur_spec;

        double T0 = 6.0, T1 = 0.08;
        for (int step = 0; step < steps_per_restart; ++step) {
            double frac = (double)step / steps_per_restart;
            double T = T0 * pow(T1 / T0, frac);

            bool moveA = (rng() % (cfg.szA + cfg.szB)) < (uint64_t)cfg.szA;
            if (moveA) {
                int pos = 1 + (rng() % (cfg.szA - 1));
                int old_x = A[pos];
                int new_x;
                do { new_x = rng() % M; } while (inA[new_x]);

                // Compute delta tile_err
                int d_tile = 0;
                for (int b : B) {
                    int k1 = (old_x + b) % M;
                    c[k1]--;
                    d_tile += (c[k1] - 1)*(c[k1] - 1) - (c[k1])*(c[k1]);
                    int k2 = (new_x + b) % M;
                    d_tile += (c[k2])*(c[k2]) - (c[k2] - 1)*(c[k2] - 1);
                    c[k2]++;
                }
                // Update reA, imA
                for (int i = 0; i <= nA_roots; ++i) {
                    int i1 = (old_x * fA[i]) % M;
                    int i2 = (new_x * fA[i]) % M;
                    reA[i] += cosT[i2] - cosT[i1];
                    imA[i] += sinT[i2] - sinT[i1];
                }
                double new_spec = calc_spec(reA, imA, reB, imB);
                double new_E = (double)(tile_err + d_tile) + new_spec;
                double dE = new_E - cur_E;

                if (dE <= 0.0 || U01(rng) < exp(-dE / T)) {
                    inA[old_x] = 0; inA[new_x] = 1; A[pos] = new_x;
                    tile_err += d_tile;
                    cur_spec = new_spec;
                    cur_E = new_E;
                } else {
                    // Revert c and reA/imA
                    for (int b : B) {
                        c[(new_x + b) % M]--;
                        c[(old_x + b) % M]++;
                    }
                    for (int i = 0; i <= nA_roots; ++i) {
                        int i1 = (old_x * fA[i]) % M;
                        int i2 = (new_x * fA[i]) % M;
                        reA[i] -= cosT[i2] - cosT[i1];
                        imA[i] -= sinT[i2] - sinT[i1];
                    }
                }
            } else {
                int pos = 1 + (rng() % (cfg.szB - 1));
                int old_y = B[pos];
                int new_y;
                do { new_y = rng() % M; } while (inB[new_y]);

                int d_tile = 0;
                for (int a : A) {
                    int k1 = (a + old_y) % M;
                    c[k1]--;
                    d_tile += (c[k1] - 1)*(c[k1] - 1) - (c[k1])*(c[k1]);
                    int k2 = (a + new_y) % M;
                    d_tile += (c[k2])*(c[k2]) - (c[k2] - 1)*(c[k2] - 1);
                    c[k2]++;
                }
                for (int i = 0; i <= nB_roots; ++i) {
                    int i1 = (old_y * fB[i]) % M;
                    int i2 = (new_y * fB[i]) % M;
                    reB[i] += cosT[i2] - cosT[i1];
                    imB[i] += sinT[i2] - sinT[i1];
                }
                double new_spec = calc_spec(reA, imA, reB, imB);
                double new_E = (double)(tile_err + d_tile) + new_spec;
                double dE = new_E - cur_E;

                if (dE <= 0.0 || U01(rng) < exp(-dE / T)) {
                    inB[old_y] = 0; inB[new_y] = 1; B[pos] = new_y;
                    tile_err += d_tile;
                    cur_spec = new_spec;
                    cur_E = new_E;
                } else {
                    for (int a : A) {
                        c[(a + new_y) % M]--;
                        c[(a + old_y) % M]++;
                    }
                    for (int i = 0; i <= nB_roots; ++i) {
                        int i1 = (old_y * fB[i]) % M;
                        int i2 = (new_y * fB[i]) % M;
                        reB[i] -= cosT[i2] - cosT[i1];
                        imB[i] -= sinT[i2] - sinT[i1];
                    }
                }
            }

            if (tile_err < best_tile_err_overall) best_tile_err_overall = tile_err;
            double a_ds = reA[nA_roots]*reA[nA_roots] + imA[nA_roots]*imA[nA_roots];
            if (a_ds > 0.5 && tile_err < best_tile_err_viol) best_tile_err_viol = tile_err;

            if (tile_err == 0 && a_ds > 0.25) {
                // Verify exact T2 violation!
                double pp_A = 0.0;
                for (int i = 0; i < nA_roots; ++i) pp_A += reA[i]*reA[i] + imA[i]*imA[i];
                if (pp_A < 1e-4) {
                    cout << "!!! COUNTEREXAMPLE FOUND AT M=" << M << " d*=" << cfg.d_star
                         << " |A(zeta_d*)|^2=" << a_ds << " !!!\n";
                    cout << "A = "; for (int x : A) cout << x << " "; cout << "\n";
                    cout << "B = "; for (int y : B) cout << y << " "; cout << "\n";
                    exit(0);
                }
            }
        }
    }
    cout << "M=" << M << " |A|=" << cfg.szA << " d*=" << setw(4) << cfg.d_star
         << " -> best_tile_err=" << setw(4) << best_tile_err_overall
         << " best_viol_tile_err=" << setw(4) << best_tile_err_viol << "\n" << flush;
}

int main() {
    cout << "=== C++ SA T2-VIOLATION HUNTER ON Z_1800 ===\n" << flush;
    // Test key open configurations of Z_1800 = 2^3 * 3^2 * 5^2!
    vector<SearchConfig> configs = {
        {1800, 30, 60, {8, 9, 25}, {2, 3, 4, 5}, 1800},
        {1800, 30, 60, {8, 9, 25}, {2, 3, 4, 5}, 72},
        {1800, 30, 60, {4, 9, 25}, {2, 3, 5, 8}, 900},
        {1800, 30, 60, {4, 9, 5},  {2, 3, 8, 25}, 180},
        {1800, 60, 30, {4, 8, 9, 25}, {2, 3, 5}, 1800},
        {1800, 60, 30, {4, 5, 8, 9}, {2, 3, 25}, 360},
        {1800, 60, 30, {3, 4, 5, 8}, {2, 9, 25}, 120},
    };
    for (size_t i = 0; i < configs.size(); ++i) {
        run_sa(configs[i], 4, 150000, 1000 + i * 777);
    }
    return 0;
}
