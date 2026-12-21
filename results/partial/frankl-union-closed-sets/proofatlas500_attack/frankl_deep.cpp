// Deep C++ Frankl (p = 1/2 ONLY!) probe:
// 1. Greedy-targeted Dual-Horn SA (explicitly targeting argmax_x freq(x) while enforcing separating & no 1-sets/2-sets!)
// 2. Classic non-distributive lattices & extremal combinatorial constructions (subspace lattices, partition lattices,
//    Johnson/Kneser closures, truncated Boolean cubes + lower attachments, Steiner triple systems STS(13), STS(15),
//    AG(2,4), Hadamard designs, Paley tournaments!).
#include <iostream>
#include <vector>
#include <array>
#include <unordered_set>
#include <random>
#include <algorithm>
#include <numeric>
#include <iomanip>
#include <cmath>
#include <cstdint>

using namespace std;

struct Clause { int b; uint32_t A; };

struct DHRes {
    int size;
    int max_cnt;
    int max_var;
    double max_freq;
    double avg_freq;
    int active_vars;
    int min_set_sz; // minimum nonzero set size in F
    bool separating;
};

DHRes eval_dh(int n, const vector<Clause>& clauses) {
    vector<uint32_t> by_b[20];
    for (auto& c : clauses) by_b[c.b].push_back(c.A);
    int N = 1 << n;
    int F = 0;
    int cnt[20] = {0};
    long long sum_sz = 0;
    uint32_t union_all = 0;
    int min_sz = n + 1;
    // Also check separating via pairwise hash of presence vector!
    uint64_t sig[20] = {0};
    uint64_t h = 0x9e3779b97f4a7c15ULL;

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
            int pc = __builtin_popcount(s);
            if (pc > 0 && pc < min_sz) min_sz = pc;
            sum_sz += pc;
            h = (h ^ s) * 0xbf58476d1ce4e5b9ULL;
            uint32_t u = s;
            while (u) {
                int b = __builtin_ctz(u);
                cnt[b]++;
                sig[b] ^= h;
                u &= u - 1;
            }
        }
    }
    if (F <= 1 || union_all == 0) return {F, 0, 0, 1.0, 1.0, 0, 0, false};
    int mx = -1, mx_v = 0, act = __builtin_popcount(union_all);
    vector<uint64_t> sigs;
    for (int i = 0; i < n; ++i) {
        if ((union_all >> i) & 1) {
            if (cnt[i] > mx) { mx = cnt[i]; mx_v = i; }
            sigs.push_back(sig[i]);
        }
    }
    sort(sigs.begin(), sigs.end());
    bool sep = (unique(sigs.begin(), sigs.end()) == sigs.end());
    return {F, mx, mx_v, (double)mx / F, (double)sum_sz / ((double)act * F), act, min_sz, sep};
}

// Fast union-closure evaluator for larger universes (n up to 30)
struct UCRes {
    int size;
    int max_cnt;
    double max_freq;
    double avg_freq;
    bool overflow;
};

UCRes eval_uc(int n, const vector<uint32_t>& gens, int max_fam = 300000) {
    vector<uint32_t> fam = {0};
    unordered_set<uint32_t> seen;
    seen.insert(0);
    for (uint32_t g : gens) {
        if (!g) continue;
        size_t cur = fam.size();
        for (size_t i = 0; i < cur; ++i) {
            uint32_t u = fam[i] | g;
            if (seen.insert(u).second) {
                fam.push_back(u);
                if ((int)fam.size() > max_fam) return {(int)fam.size(), 0, 1.0, 1.0, true};
            }
        }
    }
    int cnt[32] = {0};
    long long sum_sz = 0;
    uint32_t univ = 0;
    for (uint32_t s : fam) {
        univ |= s;
        sum_sz += __builtin_popcount(s);
        uint32_t t = s;
        while (t) { cnt[__builtin_ctz(t)]++; t &= t - 1; }
    }
    int u_sz = __builtin_popcount(univ), mx = 0;
    for (int i = 0; i < n; ++i) if ((univ >> i) & 1) mx = max(mx, cnt[i]);
    return {(int)fam.size(), mx, (double)mx / fam.size(), (double)sum_sz / ((double)u_sz * fam.size()), false};
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(987654321);

    cout << "=== 1. SPECIAL LATTICES & DESIGN UNION-CLOSED FAMILIES ===\n";
    // (a) STS(13) cyclic Steiner triple system on Z_13: base blocks {0,1,4}, {0,2,7}
    {
        int n = 13;
        vector<uint32_t> gens;
        for (int s = 0; s < n; ++s) {
            gens.push_back((1u<<s) | (1u<<((s+1)%n)) | (1u<<((s+4)%n)));
            gens.push_back((1u<<s) | (1u<<((s+2)%n)) | (1u<<((s+7)%n)));
        }
        auto r = eval_uc(n, gens);
        cout << "STS(13) blocks: |F|=" << r.size << " max_freq=" << r.max_freq << " (" << r.max_cnt << "/" << r.size << ")\n";
        // Complements of STS(13) blocks
        uint32_t full = (1u<<n) - 1;
        vector<uint32_t> cgens;
        for (uint32_t m : gens) cgens.push_back(full ^ m);
        auto rc = eval_uc(n, cgens);
        cout << "STS(13) compl : |F|=" << rc.size << " max_freq=" << rc.max_freq << " (" << rc.max_cnt << "/" << rc.size << ")\n";
    }
    // (b) Subspace lattice of F_2^4 (15 nonzero points, 35 lines of size 3, 15 planes of size 7)
    // Wait: subspaces of F_2^4 form an INTERSECTION-CLOSED family!
    // Take their COMPLEMENTS -> UNION-CLOSED family on 15 points!
    {
        int n = 15;
        uint32_t full = (1u<<n) - 1;
        // All 15 hyperplanes (size 7) -> complements have size 8!
        vector<uint32_t> hplanes, chplanes;
        for (int a = 1; a <= 15; ++a) {
            uint32_t m = 0;
            for (int x = 1; x <= 15; ++x) {
                if (__builtin_parity(a & x) == 0) m |= (1u << (x - 1));
            }
            hplanes.push_back(m);
            chplanes.push_back(full ^ m);
        }
        auto r1 = eval_uc(n, hplanes);
        auto r2 = eval_uc(n, chplanes); // complements of hyperplanes -> union-closure = complements of ALL subspaces of F_2^4!!
        cout << "F_2^4 hyperplanes (union-closed): |F|=" << r1.size << " max_freq=" << r1.max_freq << "\n";
        cout << "F_2^4 dual subspaces (complements): |F|=" << r2.size << " max_freq=" << r2.max_freq << " (" << r2.max_cnt << "/" << r2.size << ")\n";
    }
    // (c) AG(2, 4) affine plane on 16 points (20 lines of size 4) -> blocks and complements
    {
        int n = 16;
        int add4[4][4] = {{0,1,2,3},{1,0,3,2},{2,3,0,1},{3,2,1,0}};
        int mul4[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
        vector<uint32_t> lines;
        // y = m*x + b
        for (int m = 0; m < 4; ++m)
        for (int b = 0; b < 4; ++b) {
            uint32_t mask = 0;
            for (int x = 0; x < 4; ++x) {
                int y = add4[mul4[m][x]][b];
                mask |= (1u << (4*x + y));
            }
            lines.push_back(mask);
        }
        // x = c
        for (int c = 0; c < 4; ++c) {
            uint32_t mask = 0;
            for (int y = 0; y < 4; ++y) mask |= (1u << (4*c + y));
            lines.push_back(mask);
        }
        uint32_t full = (1u<<n) - 1;
        vector<uint32_t> clines;
        for (uint32_t m : lines) clines.push_back(full ^ m);
        auto r1 = eval_uc(n, lines);
        auto r2 = eval_uc(n, clines);
        cout << "AG(2,4) lines : |F|=" << r1.size << " ovf=" << r1.overflow << " max_freq=" << r1.max_freq << "\n";
        cout << "AG(2,4) compl : |F|=" << r2.size << " ovf=" << r2.overflow << " max_freq=" << r2.max_freq << " (" << r2.max_cnt << "/" << r2.size << ")\n";
    }
    // (d) Paley-13 quadratic residues / non-residues on Z_13 (size 6)
    {
        int n = 13;
        uint32_t qr = 0;
        for (int i = 1; i < 13; ++i) qr |= (1u << ((i*i) % 13));
        vector<uint32_t> gens;
        for (int s = 0; s < 13; ++s) gens.push_back(((qr << s) | (qr >> (13 - s))) & ((1u<<13)-1));
        auto r = eval_uc(13, gens);
        cout << "Paley(13) QR  : |F|=" << r.size << " max_freq=" << r.max_freq << " (" << r.max_cnt << "/" << r.size << ")\n";
    }
    // (e) Quadratic residues on Z_17 (size 8), Z_19 (size 9)
    for (int p : {17, 19}) {
        uint32_t qr = 0;
        for (int i = 1; i < p; ++i) qr |= (1u << ((i*i) % p));
        vector<uint32_t> gens;
        uint32_t full = (1u<<p) - 1;
        for (int s = 0; s < p; ++s) gens.push_back(((qr << s) | (qr >> (p - s))) & full);
        auto r = eval_uc(p, gens);
        cout << "Paley(" << p << ") QR  : |F|=" << r.size << " ovf=" << r.overflow << " max_freq=" << r.max_freq << " (" << r.max_cnt << "/" << r.size << ")\n";
    }

    cout << "\n=== 2. GREEDY-TARGETED SEPARATING NO-1-NO-2 DUAL-HORN SA (n = 13, 14) ===\n";
    for (int n : {13, 14}) {
        double best_f = 1.0;
        DHRes best_r{};
        for (int restart = 0; restart < 20; ++restart) {
            // Initialize so NO singletons or pairs survive: give every element b two disjoint 2-clauses?
            // Actually just start with 2 random 2-clauses per variable and let greedy targeting steer!
            vector<Clause> cl;
            for (int b = 0; b < n; ++b) {
                for (int t = 0; t < 2; ++t) {
                    int a1, a2;
                    do { a1 = rng() % n; } while (a1 == b);
                    do { a2 = rng() % n; } while (a2 == b || a2 == a1);
                    cl.push_back({b, (1u << a1) | (1u << a2)});
                }
            }
            auto cur = eval_dh(n, cl);
            auto score_fn = [&](const DHRes& r) {
                if (r.size <= 4) return 2.0;
                double pen = 0.0;
                if (r.active_vars < n) pen += 0.1 * (n - r.active_vars);
                if (!r.separating) pen += 0.05;
                if (r.min_set_sz < 3) pen += 0.04 * (3 - r.min_set_sz);
                return r.max_freq + pen + 1e-4 * r.avg_freq;
            };
            double cur_sc = score_fn(cur);
            double T = 0.02;
            for (int step = 0; step < 400; ++step) {
                T *= 0.992;
                auto cand = cl;
                int mv = rng() % 5;
                if (mv == 0 || mv == 1) {
                    // GREEDY ADVERSARIAL: add a clause with head = cur.max_var!!
                    int b = cur.max_var;
                    int k = 2 + (rng() % 3); // size 2, 3, 4
                    uint32_t A = 0;
                    while (__builtin_popcount(A) < k) {
                        int bit = rng() % n;
                        if (bit != b) A |= (1u << bit);
                    }
                    if ((int)cand.size() < 5 * n) cand.push_back({b, A});
                    else cand[rng() % cand.size()] = {b, A};
                } else if (mv == 2 && !cand.empty()) {
                    // flip 1 bit in A
                    int idx = rng() % cand.size();
                    int bit = rng() % n;
                    if (bit != cand[idx].b) {
                        uint32_t nA = cand[idx].A ^ (1u << bit);
                        if (nA) cand[idx].A = nA;
                    }
                } else if (mv == 3 && cand.size() > (size_t)n) {
                    // delete a clause whose head is NOT cur.max_var (preferentially deleting clauses that hurt low-freq vars!)
                    int idx = rng() % cand.size();
                    cand.erase(cand.begin() + idx);
                } else if (mv == 4 && !cand.empty()) {
                    // replace a clause with a new clause targeting cur.max_var
                    int idx = rng() % cand.size();
                    int b = cur.max_var;
                    int k = 1 + (rng() % 3);
                    uint32_t A = 0;
                    while (__builtin_popcount(A) < k) {
                        int bit = rng() % n;
                        if (bit != b) A |= (1u << bit);
                    }
                    cand[idx] = {b, A};
                }
                auto r = eval_dh(n, cand);
                double sc = score_fn(r);
                if (sc < cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - sc) / T)) {
                    cl = std::move(cand);
                    cur = r;
                    cur_sc = sc;
                    if (r.size > 4 && r.active_vars == n && r.separating && r.min_set_sz >= 3 && r.max_freq < best_f) {
                        best_f = r.max_freq;
                        best_r = r;
                        if (best_f < 0.5 - 1e-9) {
                            cout << "!!! COUNTEREXAMPLE TO FRANKL FOUND AT n=" << n
                                 << " max_freq=" << best_f << " (" << r.max_cnt << "/" << r.size << ") !!!\n";
                            return 0;
                        }
                    }
                }
            }
        }
        cout << "  n=" << n << ": greedy separating (min_sz>=3) best max_freq=" << best_f
             << " (" << best_r.max_cnt << "/" << best_r.size << ", min_sz=" << best_r.min_set_sz
             << ", avg=" << best_r.avg_freq << ")\n";
    }
    return 0;
}
