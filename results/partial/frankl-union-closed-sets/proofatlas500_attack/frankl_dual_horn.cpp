// Blazing-fast C++ Dual-Horn (top-down carving from 2^[n]) Frankl p=1/2 hunter!
// Any collection of dual Horn clauses (b -> A_i, i.e., if bit b is 1 then (S & A_i) != 0)
// defines a 100% EXACT union-closed family F = {S in 2^[n] : for all clauses (b, A), !( (S>>b)&1 && (S&A)==0 )}.
// Equivalently, F is the intersection of complements of forbidden cylinders C(b, A) = {S : b in S, S cap A = empty}!
// Wait: we can ALSO define F directly by its COATOMS? No, dual Horn clauses parameterize ALL union-closed families!
#include <iostream>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
#include <numeric>
#include <iomanip>
#include <cmath>
#include <cstdint>

using namespace std;

struct Clause {
    int b;
    uint32_t A; // bit b not in A, A != 0
};

struct Res {
    int size;
    int max_cnt;
    double max_freq;
    double avg_freq;
    int active_vars;
};

Res eval_clauses(int n, const vector<Clause>& clauses) {
    // Group clauses by b for speed!
    vector<uint32_t> by_b[22];
    for (auto& c : clauses) by_b[c.b].push_back(c.A);

    int N = 1 << n;
    int F = 0;
    int cnt[22] = {0};
    long long sum_sz = 0;
    uint32_t union_all = 0;

    for (uint32_t s = 0; s < (uint32_t)N; ++s) {
        bool ok = true;
        uint32_t t = s;
        while (t) {
            int b = __builtin_ctz(t);
            t &= t - 1;
            for (uint32_t A : by_b[b]) {
                if ((s & A) == 0) { ok = false; break; }
            }
            if (!ok) break;
        }
        if (ok) {
            F++;
            union_all |= s;
            sum_sz += __builtin_popcount(s);
            uint32_t u = s;
            while (u) {
                int b = __builtin_ctz(u);
                cnt[b]++;
                u &= u - 1;
            }
        }
    }
    if (F <= 1 || union_all == 0) return {F, 0, 1.0, 1.0, 0};
    int mx = 0, act = __builtin_popcount(union_all);
    for (int i = 0; i < n; ++i) {
        if ((union_all >> i) & 1) mx = max(mx, cnt[i]);
    }
    return {F, mx, (double)mx / F, (double)sum_sz / ((double)act * F), act};
}

// Fast cyclic evaluation: given base masks A_1, ..., A_m for b=0 (not containing bit 0),
// apply all n cyclic shifts!
vector<Clause> make_cyclic_clauses(int n, const vector<uint32_t>& base_As) {
    vector<Clause> cl;
    uint32_t full = (1u << n) - 1;
    for (int b = 0; b < n; ++b) {
        for (uint32_t A0 : base_As) {
            uint32_t A = ((A0 << b) | (A0 >> (n - b))) & full;
            A &= ~(1u << b);
            if (A) cl.push_back({b, A});
        }
    }
    return cl;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(20261221);

    cout << "=== 1. VERTEX-TRANSITIVE CYCLIC DUAL-HORN FAMILIES (n = 13..16) ===\n";
    for (int n : {13, 14, 15, 16}) {
        double best_f = 1.0;
        Res best_r{};
        vector<uint32_t> best_As;
        // Test 1 to 6 base clauses of sizes 2..4 (and mixed sizes!)
        for (int trial = 0; trial < 400; ++trial) {
            int m = 1 + (rng() % 6);
            vector<uint32_t> As;
            for (int i = 0; i < m; ++i) {
                int k = 2 + (rng() % 3); // clause size 2, 3, 4
                uint32_t A = 0;
                while (__builtin_popcount(A) < k) {
                    int bit = 1 + (rng() % (n - 1));
                    A |= (1u << bit);
                }
                As.push_back(A);
            }
            auto cl = make_cyclic_clauses(n, As);
            auto r = eval_clauses(n, cl);
            if (r.size > 2 && r.active_vars == n && r.max_freq < best_f) {
                best_f = r.max_freq;
                best_r = r;
                best_As = As;
                if (best_f < 0.5 - 1e-9) {
                    cout << "!!! COUNTEREXAMPLE TO FRANKL FOUND (CYCLIC DUAL-HORN) n=" << n
                         << " freq=" << best_f << " (" << r.max_cnt << "/" << r.size << ") !!!\n";
                    return 0;
                }
            }
        }
        cout << "  n=" << n << ": best cyclic dual-Horn max_freq=" << best_f
             << " (" << best_r.max_cnt << "/" << best_r.size << ", #base=" << best_As.size() << ")\n";
    }

    cout << "\n=== 2. ADVERSARIAL SA OVER GENERAL DUAL-HORN CLAUSES (n = 13, 14, 15) ===\n";
    for (int n : {13, 14, 15}) {
        double global_best = 1.0;
        Res best_r{};
        vector<Clause> best_cl;
        for (int restart = 0; restart < 15; ++restart) {
            // Start with 1..3 clauses per variable so every element is constrained!
            vector<Clause> cl;
            int init_m = n + (rng() % (2 * n));
            for (int i = 0; i < init_m; ++i) {
                int b = rng() % n;
                int k = 1 + (rng() % 3);
                uint32_t A = 0;
                while (__builtin_popcount(A) < k) {
                    int bit = rng() % n;
                    if (bit != b) A |= (1u << bit);
                }
                cl.push_back({b, A});
            }
            auto cur = eval_clauses(n, cl);
            // Penalize non-full active vars or trivial size <= 2
            auto score_fn = [&](const Res& r) {
                if (r.size <= 2) return 2.0;
                double pen = (r.active_vars < n) ? 0.05 * (n - r.active_vars) : 0.0;
                return r.max_freq + pen + 1e-4 * r.avg_freq;
            };
            double cur_sc = score_fn(cur);
            double T = 0.03;
            for (int step = 0; step < 300; ++step) {
                T *= 0.99;
                auto cand = cl;
                int mv = rng() % 4;
                if (mv == 0 && !cand.empty()) {
                    // flip a bit in a clause's A
                    int idx = rng() % cand.size();
                    int bit = rng() % n;
                    if (bit != cand[idx].b) {
                        uint32_t nA = cand[idx].A ^ (1u << bit);
                        if (nA != 0) cand[idx].A = nA;
                    }
                } else if (mv == 1 && !cand.empty()) {
                    // change head b of a clause
                    int idx = rng() % cand.size();
                    int nb = rng() % n;
                    uint32_t nA = cand[idx].A & ~(1u << nb);
                    if (nA != 0) { cand[idx].b = nb; cand[idx].A = nA; }
                } else if (mv == 2 && (int)cand.size() < 4 * n) {
                    // add a clause targeting the CURRENT MAX-FREQ variable!! (greedy adversarial!)
                    int b = rng() % n;
                    int k = 1 + (rng() % 3);
                    uint32_t A = 0;
                    while (__builtin_popcount(A) < k) {
                        int bit = rng() % n;
                        if (bit != b) A |= (1u << bit);
                    }
                    cand.push_back({b, A});
                } else if (mv == 3 && cand.size() > 1) {
                    cand.erase(cand.begin() + (rng() % cand.size()));
                }
                auto r = eval_clauses(n, cand);
                double sc = score_fn(r);
                if (sc < cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - sc) / T)) {
                    cl = std::move(cand);
                    cur = r;
                    cur_sc = sc;
                    if (r.size > 2 && r.max_freq < global_best) {
                        global_best = r.max_freq;
                        best_r = r;
                        best_cl = cl;
                        if (global_best < 0.5 - 1e-9) {
                            cout << "!!! COUNTEREXAMPLE TO FRANKL FOUND (DUAL-HORN SA) n=" << n
                                 << " freq=" << global_best << " (" << r.max_cnt << "/" << r.size << ") !!!\n";
                            return 0;
                        }
                    }
                }
            }
        }
        cout << "  n=" << n << ": SA dual-Horn best max_freq=" << global_best
             << " (" << best_r.max_cnt << "/" << best_r.size << ", act=" << best_r.active_vars
             << ", avg=" << best_r.avg_freq << ", #cl=" << best_cl.size() << ")\n";
    }
    return 0;
}
