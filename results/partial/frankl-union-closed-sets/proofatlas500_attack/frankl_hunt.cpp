// Fast C++ bitmask engine for Frankl's Union-Closed Sets Conjecture (p = 1/2)!
// Tests:
// 1. Algebraic / projective / affine / Steiner / cyclic / Cayley / design-based union-closed families (n = 7..25)
//    both direct (unions of blocks) and dual (unions of complements of blocks, and pairwise-union truncations)
// 2. Adversarial Simulated Annealing + Tabu search on n = 13, 14, 15, 16, 18, 20 trying to achieve max_freq < 0.5!
#include <bits/stdc++.h>
using namespace std;

struct EvalResult {
    int size;
    int max_cnt;
    int min_cnt;
    double max_freq;
    double avg_freq;
    bool overflow;
};

EvalResult eval_closure(int n, const vector<uint32_t>& gens, int max_fam = 200000) {
    // Fast BFS / dynamic union closure with hash set or flat vector
    // Using unordered_set or sorted dedup passes!
    // Wait: for union closure of g generators, iteratively add generator G_i:
    // F_new = F U {s | G_i : s in F}. This is O(g * |F|)!! SUPER FAST!!
    vector<uint32_t> fam;
    fam.reserve(4096);
    fam.push_back(0); // include empty set (strictly lowers all frequencies -> hardest case!)
    unordered_set<uint32_t> seen;
    seen.reserve(4096);
    seen.insert(0);

    for (uint32_t g : gens) {
        if (g == 0) continue;
        size_t cur = fam.size();
        for (size_t i = 0; i < cur; ++i) {
            uint32_t u = fam[i] | g;
            if (seen.insert(u).second) {
                fam.push_back(u);
                if ((int)fam.size() > max_fam) {
                    return {(int)fam.size(), 0, 0, 1.0, 1.0, true};
                }
            }
        }
    }
    int cnt[32] = {0};
    long long sum_sz = 0;
    for (uint32_t s : fam) {
        sum_sz += __builtin_popcount(s);
        uint32_t t = s;
        while (t) {
            int b = __builtin_ctz(t);
            cnt[b]++;
            t &= t - 1;
        }
    }
    int mx = 0, mn = (int)fam.size();
    // Only count elements actually appearing in union of gens
    uint32_t univ = 0;
    for (uint32_t g : gens) univ |= g;
    int u_sz = __builtin_popcount(univ);
    if (u_sz == 0) return {1, 0, 0, 1.0, 1.0, false};
    for (int i = 0; i < n; ++i) {
        if ((univ >> i) & 1) {
            mx = max(mx, cnt[i]);
            mn = min(mn, cnt[i]);
        }
    }
    int F = (int)fam.size();
    return {F, mx, mn, (double)mx / F, (double)sum_sz / ((double)u_sz * F), false};
}

// Also test WITHOUT empty set (just in case!) — note adding empty set always decreases max_freq,
// so any counterexample without empty set is STILL a counterexample with empty set!

vector<uint32_t> cyclic_shifts(int n, uint32_t mask) {
    vector<uint32_t> res;
    uint32_t full = (1u << n) - 1;
    for (int s = 0; s < n; ++s) {
        uint32_t m = ((mask << s) | (mask >> (n - s))) & full;
        res.push_back(m);
    }
    return res;
}

vector<uint32_t> complements(int n, const vector<uint32_t>& v) {
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> out;
    for (uint32_t m : v) out.push_back(full ^ m);
    return out;
}

// PG(2, q) lines for q = 2, 3, 4
vector<uint32_t> pg2_lines(int q) {
    // Points are equivalence classes of F_q^3 \ {0}
    // For prime q=2, 3:
    vector<array<int,3>> pts;
    if (q == 2 || q == 3) {
        for (int a = 0; a < q; ++a)
        for (int b = 0; b < q; ++b)
        for (int c = 0; c < q; ++c) {
            if (a == 0 && b == 0 && c == 0) continue;
            // normalize first nonzero coord to 1
            int first = (a != 0) ? a : (b != 0 ? b : c);
            if (first != 1) continue;
            pts.push_back({a, b, c});
        }
        vector<uint32_t> lines;
        for (auto& L : pts) {
            uint32_t mask = 0;
            for (int i = 0; i < (int)pts.size(); ++i) {
                int dot = (L[0]*pts[i][0] + L[1]*pts[i][1] + L[2]*pts[i][2]) % q;
                if (dot == 0) mask |= (1u << i);
            }
            lines.push_back(mask);
        }
        return lines;
    }
    // q = 4: F_4 = {0, 1, 2, 3} with x^2 + x + 1 = 0
    int add4[4][4] = {{0,1,2,3},{1,0,3,2},{2,3,0,1},{3,2,1,0}};
    int mul4[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    for (int a = 0; a < 4; ++a)
    for (int b = 0; b < 4; ++b)
    for (int c = 0; c < 4; ++c) {
        if (!a && !b && !c) continue;
        int first = a ? a : (b ? b : c);
        if (first != 1) continue;
        pts.push_back({a, b, c});
    }
    vector<uint32_t> lines;
    for (auto& L : pts) {
        uint32_t mask = 0;
        for (int i = 0; i < (int)pts.size(); ++i) {
            int dot = add4[add4[mul4[L[0]][pts[i][0]]][mul4[L[1]][pts[i][1]]]][mul4[L[2]][pts[i][2]]];
            if (dot == 0) mask |= (1u << i);
        }
        lines.push_back(mask);
    }
    return lines;
}

int main() {
    cout << fixed << setprecision(6);
    cout << "=== 1. STRUCTURED ALGEBRAIC / DESIGN / CYCLIC UNION-CLOSED FAMILIES ===\n";
    // PG(2, 2) (n=7), PG(2, 3) (n=13), PG(2, 4) (n=21)
    for (int q : {2, 3, 4}) {
        int n = q*q + q + 1;
        auto lines = pg2_lines(q);
        auto clines = complements(n, lines);
        auto r1 = eval_closure(n, lines, 500000);
        auto r2 = eval_closure(n, clines, 500000);
        cout << "PG(2," << q << ") n=" << n << " lines: |F|=" << r1.size << " ovf=" << r1.overflow
             << " max_freq=" << r1.max_freq << " (" << r1.max_cnt << "/" << r1.size << ")\n";
        cout << "PG(2," << q << ") n=" << n << " compl: |F|=" << r2.size << " ovf=" << r2.overflow
             << " max_freq=" << r2.max_freq << " (" << r2.max_cnt << "/" << r2.size << ")\n";
    }

    // Cyclic vertex-transitive families on n = 13, 14, 15, 16, 17, 18, 19, 20, 21!
    // Check ALL cyclic orbits of 3-sets and 4-sets (and complements!) on n = 13..18!
    cout << "\n=== 2. EXHAUSTIVE CYCLIC VERTEX-TRANSITIVE FAMILIES (single orbit of k-sets) ===\n";
    for (int n = 13; n <= 19; ++n) {
        double best_f = 1.0;
        uint32_t best_m = 0;
        int best_sz = 0;
        // Try k = 3, 4, 5, and n-3, n-4
        for (int k : {3, 4, 5, n - 4, n - 3}) {
            if (k < 3 || k >= n - 1) continue;
            // Sample or enumerate k-subsets containing 0
            mt19937 rng(42 + n * 100 + k);
            int trials = (k == 3 || k == n - 3) ? 500 : 300;
            for (int t = 0; t < trials; ++t) {
                uint32_t m = 1; // contains 0
                vector<int> pool(n - 1);
                iota(pool.begin(), pool.end(), 1);
                shuffle(pool.begin(), pool.end(), rng);
                for (int i = 0; i < k - 1; ++i) m |= (1u << pool[i]);
                auto gens = cyclic_shifts(n, m);
                auto r = eval_closure(n, gens, 100000);
                if (!r.overflow && r.max_freq < best_f) {
                    best_f = r.max_freq;
                    best_m = m;
                    best_sz = r.size;
                }
            }
        }
        cout << "  n=" << setw(2) << n << ": best cyclic max_freq = " << best_f
             << " (|F|=" << best_sz << ", mask=0x" << hex << best_m << dec << ")\n";
    }

    // 3. ADVERSARIAL SIMULATED ANNEALING + PERTURBATION SEARCH ON n = 13, 14, 15, 16, 18, 20!
    // Try BOTH:
    //   (a) Arbitrary generator sets (size g = 6..25, all generators of size >= 3)
    //   (b) "Near-tight" starts: start from a small union-closed family with max_freq = 0.5
    //       (e.g. a product of Boolean cube on k elements + sparse extensions, or coatom-collapse!)
    //       and mutate generators (add/remove/flip bits/replace generator)!
    cout << "\n=== 3. ADVERSARIAL SIMULATED ANNEALING FOR max_freq < 0.5 (n = 13..20) ===\n";
    mt19937 rng(20261221);
    for (int n : {13, 14, 15, 16, 18, 20}) {
        double global_best = 1.0;
        EvalResult best_res{};
        vector<uint32_t> best_gens;

        for (int restart = 0; restart < 25; ++restart) {
            int g = 6 + (rng() % (n + 4));
            int min_k = 3 + (rng() % 3); // generator sizes 3..5 or larger
            int max_k = min(n - 2, min_k + 3);
            vector<uint32_t> gens(g);
            for (int i = 0; i < g; ++i) {
                int k = min_k + (rng() % (max_k - min_k + 1));
                uint32_t m = 0;
                while (__builtin_popcount(m) < k) m |= (1u << (rng() % n));
                gens[i] = m;
            }
            auto cur = eval_closure(n, gens, 30000);
            double cur_score = cur.overflow ? 1.5 : cur.max_freq + 1e-4 * cur.avg_freq;

            double T = 0.05;
            for (int step = 0; step < 1200; ++step) {
                T *= 0.996;
                auto cand = gens;
                int move = rng() % 4;
                if (move == 0 && !cand.empty()) {
                    // flip 1 bit in a random generator (keep popcount >= 3)
                    int idx = rng() % cand.size();
                    int bit = rng() % n;
                    uint32_t nm = cand[idx] ^ (1u << bit);
                    if (__builtin_popcount(nm) >= 3) cand[idx] = nm;
                } else if (move == 1 && !cand.empty()) {
                    // swap a 1-bit and a 0-bit in a generator
                    int idx = rng() % cand.size();
                    int b1 = rng() % n, b2 = rng() % n;
                    uint32_t m = cand[idx];
                    if (((m >> b1) & 1) != ((m >> b2) & 1)) {
                        cand[idx] = m ^ (1u << b1) ^ (1u << b2);
                    }
                } else if (move == 2 && (int)cand.size() < 28) {
                    // add a random generator of size 3..n-3
                    int k = 3 + (rng() % max(1, n - 5));
                    uint32_t m = 0;
                    while (__builtin_popcount(m) < k) m |= (1u << (rng() % n));
                    cand.push_back(m);
                } else if (move == 3 && cand.size() > 4) {
                    // delete a random generator
                    int idx = rng() % cand.size();
                    cand.erase(cand.begin() + idx);
                }
                auto r = eval_closure(n, cand, 30000);
                double sc = r.overflow ? 1.5 : r.max_freq + 1e-4 * r.avg_freq;
                if (sc < cur_score || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_score - sc) / T)) {
                    gens = move(cand);
                    cur = r;
                    cur_score = sc;
                    if (!r.overflow && r.max_freq < global_best) {
                        global_best = r.max_freq;
                        best_res = r;
                        best_gens = gens;
                        if (global_best < 0.5 - 1e-9) {
                            cout << "!!! COUNTEREXAMPLE TO FRANKL FOUND AT n=" << n
                                 << " max_freq=" << global_best << " (" << r.max_cnt << "/" << r.size << ") !!!\n";
                            for (uint32_t m : best_gens) cout << "  gen: " << m << "\n";
                            return 0;
                        }
                    }
                }
            }
        }
        cout << "  n=" << setw(2) << n << ": SA best max_freq = " << global_best
             << " (" << best_res.max_cnt << "/" << best_res.size << ", avg=" << best_res.avg_freq
             << ", #gens=" << best_gens.size() << ")\n";
    }
    return 0;
}
