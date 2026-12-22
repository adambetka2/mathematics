#include "ymcore/ym_surface.hpp"

#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <map>
#include <mutex>
#include <numeric>
#include <unordered_map>
#include <unordered_set>

namespace ymcore {
namespace {

using Site = std::array<int, 4>;

constexpr int kPlane[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

int plane_of(int a, int b) {
    if (a > b) std::swap(a, b);
    for (int o = 0; o < 6; ++o)
        if (kPlane[o][0] == a && kPlane[o][1] == b) return o;
    return -1;
}

struct Cell {
    Site x;
    int o;
    bool operator==(const Cell &) const = default;
};

using Cells = std::vector<Cell>;
using Key = std::vector<uint32_t>;

struct KeyHash {
    size_t operator()(const Key &k) const noexcept {
        uint64_t h = k.size();
        for (uint32_t v : k) {
            h ^= v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
            h *= 0xff51afd7ed558ccdull;
        }
        return static_cast<size_t>(h ^ (h >> 32));
    }
};

uint32_t pack(const Cell &c) {
    return uint32_t(c.x[0]) << 18 | uint32_t(c.x[1]) << 13 | uint32_t(c.x[2]) << 8 | uint32_t(c.x[3]) << 3 | uint32_t(c.o);
}

Cell unpack(uint32_t v) {
    return {{int(v >> 18 & 31), int(v >> 13 & 31), int(v >> 8 & 31), int(v >> 3 & 31)}, int(v & 7)};
}

Cells cells_of(const Key &key) {
    Cells out;
    for (uint32_t v : key) out.push_back(unpack(v));
    return out;
}

struct Symmetry {
    std::array<int, 4> to;
    std::array<int, 4> flip;
    std::array<int, 6> plane;
};

const std::vector<Symmetry> &symmetries() {
    static const std::vector<Symmetry> all = [] {
        std::vector<Symmetry> out;
        std::array<int, 4> p{0, 1, 2, 3};
        do {
            for (int m = 0; m < 16; ++m) {
                Symmetry s;
                s.to = p;
                for (int a = 0; a < 4; ++a) s.flip[a] = m >> a & 1;
                for (int o = 0; o < 6; ++o) s.plane[o] = plane_of(p[kPlane[o][0]], p[kPlane[o][1]]);
                out.push_back(s);
            }
        } while (std::next_permutation(p.begin(), p.end()));
        return out;
    }();
    return all;
}

Cell moved(const Cell &c, const Symmetry &s) {
    Cell r;
    for (int a = 0; a < 4; ++a) {
        const int in = a == kPlane[c.o][0] || a == kPlane[c.o][1];
        r.x[s.to[a]] = s.flip[a] ? -c.x[a] - in : c.x[a];
    }
    r.o = s.plane[c.o];
    return r;
}

Site lowest(const Cells &c) {
    Site lo = c[0].x;
    for (const Cell &p : c)
        for (int a = 0; a < 4; ++a) lo[a] = std::min(lo[a], p.x[a]);
    return lo;
}

void shift(Cells &c, const Site &lo) {
    for (Cell &p : c)
        for (int a = 0; a < 4; ++a) p.x[a] -= lo[a];
}

Key key_of(Cells c) {
    shift(c, lowest(c));
    Key k;
    for (const Cell &p : c) k.push_back(pack(p));
    std::sort(k.begin(), k.end());
    return k;
}

Key canonical(const Cells &c) {
    const size_t n = c.size();
    const Site lo = lowest(c);
    std::array<int, 4> extent{}, used{}, even{}, odd{};
    std::vector<std::array<int, 4>> x(n), in(n);
    for (size_t i = 0; i < n; ++i) {
        for (int a = 0; a < 4; ++a) {
            x[i][a] = c[i].x[a] - lo[a];
            in[i][a] = a == kPlane[c[i].o][0] || a == kPlane[c[i].o][1];
            extent[a] = std::max(extent[a], x[i][a] + in[i][a]);
            used[a] += in[i][a];
        }
    }
    for (size_t i = 0; i < n; ++i) {
        for (int a = 0; a < 4; ++a) {
            const int y = 2 * x[i][a] + in[i][a] - extent[a];
            even[a] += y * y;
            odd[a] += y * y * y;
        }
    }
    std::array<std::array<int, 4>, 4> mark;
    for (int a = 0; a < 4; ++a) mark[a] = {extent[a], used[a], even[a], std::abs(odd[a])};
    Key best, k(n);
    for (const Symmetry &s : symmetries()) {
        bool ok = true;
        for (int a = 0; a < 4 && ok; ++a) {
            ok = odd[a] == 0 || (odd[a] > 0) == bool(s.flip[a]);
            for (int b = 0; b < 4 && ok; ++b) ok = !(mark[a] < mark[b]) || s.to[a] < s.to[b];
        }
        if (!ok) continue;
        for (size_t i = 0; i < n; ++i) {
            uint32_t v = uint32_t(s.plane[c[i].o]);
            for (int a = 0; a < 4; ++a)
                v |= uint32_t(s.flip[a] ? extent[a] - x[i][a] - in[i][a] : x[i][a]) << (18 - 5 * s.to[a]);
            k[i] = v;
        }
        std::sort(k.begin(), k.end());
        if (best.empty() || k < best) best = k;
    }
    return best;
}

Cells cube(const Site &x, int a, int b, int c) {
    const int t[3] = {a, b, c};
    Cells out;
    for (int i = 0; i < 3; ++i) {
        const int o = plane_of(t[(i + 1) % 3], t[(i + 2) % 3]);
        Site y = x;
        ++y[t[i]];
        out.push_back({x, o});
        out.push_back({y, o});
    }
    return out;
}

Cells glued(const Cells &s, const Cells &c) {
    Cells out;
    for (const Cell &p : s)
        if (std::find(c.begin(), c.end(), p) == c.end()) out.push_back(p);
    for (const Cell &p : c)
        if (std::find(s.begin(), s.end(), p) == s.end()) out.push_back(p);
    return out;
}

struct Edge {
    uint32_t id;
    int sheet;
    int slot;
};

uint32_t link_id(const Site &x, int a) {
    return uint32_t(x[0] + 2) << 20 | uint32_t(x[1] + 2) << 14 | uint32_t(x[2] + 2) << 8 | uint32_t(x[3] + 2) << 2 | uint32_t(a);
}

std::array<uint32_t, 4> links_of(const Cell &p) {
    const int a = kPlane[p.o][0], b = kPlane[p.o][1];
    Site xa = p.x, xb = p.x;
    ++xa[a];
    ++xb[b];
    return {link_id(p.x, a), link_id(xa, b), link_id(xb, a), link_id(p.x, b)};
}

std::vector<std::vector<Edge>> incidence(const Cells &c) {
    std::vector<Edge> e;
    for (size_t i = 0; i < c.size(); ++i) {
        const auto l = links_of(c[i]);
        for (int k = 0; k < 4; ++k) e.push_back({l[k], int(i), k});
    }
    std::sort(e.begin(), e.end(), [](const Edge &p, const Edge &q) {
        return std::tie(p.id, p.sheet, p.slot) < std::tie(q.id, q.sheet, q.slot);
    });
    std::vector<std::vector<Edge>> out;
    for (const Edge &x : e) {
        if (out.empty() || out.back()[0].id != x.id) out.emplace_back();
        out.back().push_back(x);
    }
    return out;
}

struct Union {
    std::vector<int> up;
    explicit Union(size_t n) : up(n) { std::iota(up.begin(), up.end(), 0); }
    int find(int i) {
        while (up[i] != i) i = up[i] = up[up[i]];
        return i;
    }
    bool join(int i, int j) {
        i = find(i);
        j = find(j);
        if (i == j) return false;
        up[i] = j;
        return true;
    }
};

bool connected(const Cells &c) {
    Union u(c.size());
    int left = int(c.size());
    for (const auto &g : incidence(c))
        for (size_t i = 1; i < g.size(); ++i) left -= u.join(g[0].sheet, g[i].sheet);
    return left == 1;
}

bool irreducible(const Cells &c) {
    const auto groups = incidence(c);
    Union u(c.size());
    for (const auto &g : groups)
        if (g.size() == 2) u.join(g[0].sheet, g[1].sheet);
    for (;;) {
        std::vector<int> labels;
        for (size_t i = 0; i < c.size(); ++i) labels.push_back(u.find(int(i)));
        std::sort(labels.begin(), labels.end());
        labels.erase(std::unique(labels.begin(), labels.end()), labels.end());
        if (labels.size() == 1) return true;
        bool merged = false;
        for (int l : labels) {
            std::map<uint32_t, int> site;
            std::vector<std::pair<const std::vector<Edge> *, std::pair<int, int>>> shared;
            for (const auto &g : groups) {
                bool in = false, out = false;
                for (const Edge &e : g) (u.find(e.sheet) == l ? in : out) = true;
                if (!in || !out) continue;
                const uint32_t a = g[0].id & 3, from = g[0].id >> 2;
                const uint32_t to = from + (1u << (18 - 6 * a));
                const int i = site.emplace(from, int(site.size())).first->second;
                const int j = site.emplace(to, int(site.size())).first->second;
                shared.push_back({&g, {i, j}});
            }
            Union v(site.size());
            std::vector<int> loop(site.size(), 0);
            std::vector<std::pair<int, int>> closing;
            for (const auto &s : shared)
                if (!v.join(s.second.first, s.second.second)) closing.push_back(s.second);
            for (const auto &s : closing) loop[v.find(s.first)] = 1;
            for (const auto &s : shared)
                if (loop[v.find(s.second.first)])
                    for (const Edge &e : *s.first) merged |= u.join(l, e.sheet);
            if (merged) break;
        }
        if (!merged) return false;
    }
}

Cells chords_of(const Cells &c) {
    std::vector<uint32_t> have;
    for (const auto &g : incidence(c)) have.push_back(g[0].id);
    const auto in = [&](uint32_t id) { return std::binary_search(have.begin(), have.end(), id); };
    Cells out;
    for (uint32_t id : have) {
        const Site x{int(id >> 20 & 63) - 2, int(id >> 14 & 63) - 2, int(id >> 8 & 63) - 2, int(id >> 2 & 63) - 2};
        const int a = int(id & 3);
        for (int b = 0; b < 4; ++b) {
            if (b == a) continue;
            const Cell q{x, plane_of(a, b)};
            const auto l = links_of(q);
            if (!std::all_of(l.begin(), l.end(), in)) continue;
            if (std::find(c.begin(), c.end(), q) != c.end()) continue;
            if (std::find(out.begin(), out.end(), q) == out.end()) out.push_back(q);
        }
    }
    return out;
}

int folds_of(const Cells &c) {
    std::vector<uint32_t> have;
    for (const auto &g : incidence(c)) have.push_back(g[0].id);
    const auto in = [&](uint32_t id) { return std::binary_search(have.begin(), have.end(), id); };
    const Site lo = lowest(c);
    Site hi = lo;
    for (const Cell &p : c)
        for (int a = 0; a < 4; ++a) hi[a] = std::max(hi[a], p.x[a] + 1);
    std::map<uint32_t, int> open;
    Site x;
    for (x[0] = lo[0] - 1; x[0] <= hi[0]; ++x[0])
        for (x[1] = lo[1] - 1; x[1] <= hi[1]; ++x[1])
            for (x[2] = lo[2] - 1; x[2] <= hi[2]; ++x[2])
                for (x[3] = lo[3] - 1; x[3] <= hi[3]; ++x[3])
                    for (int o = 0; o < 6; ++o) {
                        int missing = 0;
                        uint32_t gap = 0;
                        for (uint32_t l : links_of({x, o}))
                            if (!in(l)) {
                                ++missing;
                                gap = l;
                            }
                        if (missing == 1) ++open[gap];
                    }
    int total = 0;
    for (const auto &[l, k] : open) total += k * (k - 1) / 2;
    return total;
}

struct Pairings {
    std::vector<std::vector<int>> mate;
    std::vector<double> inverse;
};

void noncrossing(int lo, int hi, std::vector<int> &mate, std::vector<std::pair<int, int>> todo, std::vector<std::vector<int>> &out) {
    if (lo >= hi) {
        if (todo.empty()) {
            out.push_back(mate);
            return;
        }
        const auto next = todo.back();
        todo.pop_back();
        noncrossing(next.first, next.second, mate, todo, out);
        return;
    }
    for (int k = lo + 1; k < hi; k += 2) {
        mate[lo] = k;
        mate[k] = lo;
        auto rest = todo;
        rest.push_back({k + 1, hi});
        noncrossing(lo + 1, k, mate, rest, out);
    }
}

Pairings make_pairings(int m) {
    Pairings p;
    std::vector<int> mate(m);
    noncrossing(0, m, mate, {}, p.mate);
    const int n = int(p.mate.size());
    std::vector<double> a(size_t(n) * 2 * n, 0.0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            std::vector<char> seen(m, 0);
            double v = 1.0;
            for (int s = 0; s < m; ++s) {
                if (seen[s]) continue;
                v *= -2.0;
                for (int t = s; !seen[t];) {
                    seen[t] = 1;
                    const int q = p.mate[i][t];
                    seen[q] = 1;
                    t = p.mate[j][q];
                }
            }
            a[size_t(i) * 2 * n + j] = v;
        }
        a[size_t(i) * 2 * n + n + i] = 1.0;
    }
    for (int c = 0; c < n; ++c) {
        int best = c;
        for (int r = c; r < n; ++r)
            if (std::fabs(a[size_t(r) * 2 * n + c]) > std::fabs(a[size_t(best) * 2 * n + c])) best = r;
        for (int k = 0; k < 2 * n; ++k) std::swap(a[size_t(c) * 2 * n + k], a[size_t(best) * 2 * n + k]);
        const double d = a[size_t(c) * 2 * n + c];
        for (int k = 0; k < 2 * n; ++k) a[size_t(c) * 2 * n + k] /= d;
        for (int r = 0; r < n; ++r) {
            if (r == c) continue;
            const double f = a[size_t(r) * 2 * n + c];
            if (f == 0.0) continue;
            for (int k = 0; k < 2 * n; ++k) a[size_t(r) * 2 * n + k] -= f * a[size_t(c) * 2 * n + k];
        }
    }
    p.inverse.resize(size_t(n) * n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) p.inverse[size_t(i) * n + j] = a[size_t(i) * 2 * n + n + j];
    return p;
}

const Pairings &pairings(int m) {
    static const std::array<Pairings, 5> all = [] {
        std::array<Pairings, 5> t;
        for (int k = 1; k < 5; ++k) t[k] = make_pairings(2 * k);
        return t;
    }();
    return all[size_t(m / 2)];
}

using Lines = std::vector<int16_t>;

struct LinesHash {
    size_t operator()(const Lines &k) const noexcept {
        uint64_t h = 1469598103934665603ull;
        for (int16_t v : k) h = (h ^ uint16_t(v)) * 1099511628211ull;
        return static_cast<size_t>(h);
    }
};

bool sheet_integral(const Cells &sheets, double &value) {
    const auto groups = incidence(sheets);
    const int n = int(sheets.size()) * 8;
    std::vector<int> corner(n), pair(n, -1);
    for (int s = 0; s < int(sheets.size()); ++s) {
        const int b = 8 * s;
        const int join[4][2] = {{0, 6}, {1, 2}, {3, 5}, {4, 7}};
        for (const auto &j : join) {
            corner[b + j[0]] = b + j[1];
            corner[b + j[1]] = b + j[0];
        }
    }
    const auto node = [](const Edge &e, int end) { return 8 * e.sheet + 2 * e.slot + end; };
    std::vector<const std::vector<Edge> *> multi;
    double scale = sheets.size() % 2 ? -1.0 : 1.0;
    for (const auto &g : groups) {
        if (g.size() % 2) {
            value = 0.0;
            return true;
        }
        if (g.size() > 8) return false;
        if (g.size() > 2) {
            multi.push_back(&g);
            continue;
        }
        scale *= -0.5;
        for (int end = 0; end < 2; ++end) {
            pair[node(g[0], end)] = node(g[1], end);
            pair[node(g[1], end)] = node(g[0], end);
        }
    }
    std::vector<char> seen(n, 0);
    Lines lines(n, -1);
    for (int i = 0; i < n; ++i) {
        if (pair[i] >= 0) continue;
        int at = corner[i];
        seen[i] = 1;
        while (pair[at] >= 0) {
            seen[at] = 1;
            at = pair[at];
            seen[at] = 1;
            at = corner[at];
        }
        seen[at] = 1;
        lines[i] = int16_t(at);
    }
    for (int i = 0; i < n; ++i) {
        if (seen[i]) continue;
        scale *= -2.0;
        for (int at = i; !seen[at];) {
            seen[at] = 1;
            at = corner[at];
            seen[at] = 1;
            at = pair[at];
        }
    }
    std::unordered_map<Lines, double, LinesHash> state{{lines, scale}};
    for (const auto *g : multi) {
        const int m = int(g->size());
        const Pairings &p = pairings(m);
        const int k = int(p.mate.size());
        std::unordered_map<Lines, double, LinesHash> next;
        for (const auto &[from, coeff] : state) {
            for (int i = 0; i < k; ++i) {
                for (int j = 0; j < k; ++j) {
                    double v = coeff * p.inverse[size_t(i) * k + j];
                    if (v == 0.0) continue;
                    Lines to = from;
                    for (int end = 0; end < 2; ++end) {
                        const auto &mate = p.mate[end ? j : i];
                        for (int a = 0; a < m; ++a) {
                            if (mate[a] < a) continue;
                            const int x = node((*g)[a], end), y = node((*g)[mate[a]], end);
                            const int16_t fx = to[x], fy = to[y];
                            if (fx == y) {
                                v *= -2.0;
                            } else {
                                to[fx] = fy;
                                to[fy] = fx;
                            }
                            to[x] = to[y] = -1;
                        }
                    }
                    next[to] += v;
                }
            }
        }
        state = std::move(next);
    }
    value = 0.0;
    for (const auto &[l, v] : state) value += v;
    return true;
}

bool su2_table(const Cells &s, const Cells &q, double *out) {
    const int c = int(q.size());
    if (c > kChordMax) return false;
    if (c > kChordExact) {
        double v;
        if (!sheet_integral(s, v)) return false;
        double term = std::ldexp(v, int(s.size()));
        for (int k = 0; k <= c; ++k) {
            out[k] = term;
            term *= 2.0 * (c - k) / (k + 1);
        }
        return true;
    }
    for (int t = 0; t < 1 << c; ++t) {
        Cells sheets = s;
        for (int i = 0; i < c; ++i)
            if (t >> i & 1) sheets.insert(sheets.end(), 2, q[i]);
        double v;
        if (!sheet_integral(sheets, v)) return false;
        out[__builtin_popcount(unsigned(t))] += std::ldexp(v, int(s.size()));
    }
    return true;
}

bool u1_table(const Cells &s, const Cells &q, double *out) {
    const int n = int(s.size()), c = int(q.size());
    if (c > kChordMax) return false;
    Cells all = s;
    all.insert(all.end(), q.begin(), q.end());
    const auto groups = incidence(all);
    const auto sign = [](int slot) { return slot < 2 ? 1 : -1; };
    std::vector<std::vector<std::pair<int, int>>> next(n);
    std::vector<const std::vector<Edge> *> check;
    for (const auto &g : groups) {
        const bool plain = std::all_of(g.begin(), g.end(), [&](const Edge &e) { return e.sheet < n; });
        if (plain && g.size() == 2) {
            const int f = -sign(g[0].slot) * sign(g[1].slot);
            next[g[0].sheet].push_back({g[1].sheet, f});
            next[g[1].sheet].push_back({g[0].sheet, f});
        } else {
            check.push_back(&g);
        }
    }
    std::vector<int> piece(n, -1), rel(n, 0);
    int pieces = 0;
    for (int i = 0; i < n; ++i) {
        if (piece[i] >= 0) continue;
        std::vector<int> stack{i};
        piece[i] = pieces;
        rel[i] = 1;
        while (!stack.empty()) {
            const int a = stack.back();
            stack.pop_back();
            for (const auto &[b, f] : next[a]) {
                if (piece[b] < 0) {
                    piece[b] = pieces;
                    rel[b] = rel[a] * f;
                    stack.push_back(b);
                } else if (rel[b] != rel[a] * f) {
                    return true;
                }
            }
        }
        ++pieces;
    }
    if (pieces > 16) return false;
    const int exact = c > kChordExact ? 0 : c;
    std::vector<int> charge(c, 0);
    int powers = 1;
    for (int i = 0; i < exact; ++i) powers *= 3;
    for (int m = 0; m < 1 << pieces; ++m) {
        for (int t = 0; t < powers; ++t) {
            int used = 0;
            for (int i = 0, r = t; i < exact; ++i, r /= 3) {
                charge[i] = r % 3 == 2 ? -2 : 2 * (r % 3);
                used += charge[i] != 0;
            }
            bool ok = true;
            for (const auto *g : check) {
                int sum = 0;
                for (const Edge &e : *g)
                    sum += sign(e.slot) * (e.sheet < n ? rel[e.sheet] * (m >> piece[e.sheet] & 1 ? 1 : -1) : charge[e.sheet - n]);
                if (sum) {
                    ok = false;
                    break;
                }
            }
            if (ok) out[used] += 1.0;
        }
    }
    if (exact < c) {
        double term = out[0];
        for (int k = 0; k <= c; ++k) {
            out[k] = term;
            term *= double(c - k) / (k + 1);
        }
    }
    return true;
}

uint32_t box_index(int a, int b, int c, int d, int o) {
    return uint32_t((((a * kSurfaceBox + b) * kSurfaceBox + c) * kSurfaceBox + d) * 6 + o);
}

}

void surface_enumerate(int max_area, SurfaceTable &table) {
    ThreadPool &pool = ThreadPool::instance();
    std::unordered_set<Key, KeyHash> seen;
    std::vector<Key> frontier{canonical(cube({0, 0, 0, 0}, 0, 1, 2))}, reps;
    seen.insert(frontier[0]);
    std::mutex lock;
    while (!frontier.empty()) {
        reps.insert(reps.end(), frontier.begin(), frontier.end());
        std::unordered_set<Key, KeyHash> found;
        pool.parallel_for(int64_t(frontier.size()), 1, [&](int, int64_t lo, int64_t hi) {
            std::unordered_set<Key, KeyHash> mine;
            for (int64_t i = lo; i < hi; ++i) {
                const Cells s = cells_of(frontier[size_t(i)]);
                Cells seeds = s;
                for (const Cell &p : chords_of(s)) seeds.push_back(p);
                for (const Cell &p : seeds) {
                    const int a = kPlane[p.o][0], b = kPlane[p.o][1];
                    for (int r = 0; r < 4; ++r) {
                        if (r == a || r == b) continue;
                        for (int back = 0; back < 2; ++back) {
                            Site x = p.x;
                            x[r] -= back;
                            const Cells t = glued(s, cube(x, a, b, r));
                            if (t.empty() || int(t.size()) > max_area || !connected(t)) continue;
                            mine.insert(canonical(t));
                        }
                    }
                }
            }
            std::lock_guard<std::mutex> hold(lock);
            found.insert(mine.begin(), mine.end());
        });
        frontier.clear();
        for (const Key &k : found)
            if (seen.insert(k).second) frontier.push_back(k);
    }
    std::sort(reps.begin(), reps.end(), [](const Key &p, const Key &q) { return p.size() != q.size() ? p.size() < q.size() : p < q; });

    std::vector<char> keep(reps.size(), 0);
    pool.parallel_for(int64_t(reps.size()), 4, [&](int, int64_t lo, int64_t hi) {
        for (int64_t i = lo; i < hi; ++i) keep[size_t(i)] = irreducible(cells_of(reps[size_t(i)]));
    });
    std::vector<Key> classes;
    for (size_t i = 0; i < reps.size(); ++i)
        if (keep[i]) classes.push_back(reps[i]);
    const size_t n = classes.size();
    table = SurfaceTable{};
    table.max_area = max_area;
    table.split = int64_t(reps.size() - n);
    table.area.resize(n);
    table.chords.resize(n);
    table.orbit.resize(n);
    table.folds.resize(n);
    table.cut.assign(n * 7, 0);
    table.su2.assign(n * (kChordMax + 1), 0.0);
    table.u1.assign(n * (kChordMax + 1), 0.0);
    std::vector<std::vector<Cells>> images(n);
    std::vector<char> bad(n, 0);
    pool.parallel_for(int64_t(n), 1, [&](int, int64_t lo, int64_t hi) {
        for (int64_t i = lo; i < hi; ++i) {
            const size_t c = size_t(i);
            const Cells s = cells_of(classes[c]);
            const Cells q = chords_of(s);
            table.area[c] = int32_t(s.size());
            table.chords[c] = int32_t(q.size());
            table.folds[c] = folds_of(s);
            double *su2 = &table.su2[c * (kChordMax + 1)], *u1 = &table.u1[c * (kChordMax + 1)];
            if (!su2_table(s, q, su2) || !u1_table(s, q, u1)) bad[c] = 1;
            std::unordered_set<Key, KeyHash> distinct;
            for (const Symmetry &g : symmetries()) {
                Cells a, b;
                for (const Cell &p : s) a.push_back(moved(p, g));
                for (const Cell &p : q) b.push_back(moved(p, g));
                if (!distinct.insert(key_of(a)).second) continue;
                const Site low = lowest(a);
                a.insert(a.end(), b.begin(), b.end());
                shift(a, low);
                std::stable_sort(a.begin(), a.end(), [](const Cell &p, const Cell &q) { return p.o < q.o; });
                images[c].push_back(std::move(a));
            }
            table.orbit[c] = int32_t(images[c].size());
        }
    });
    table.start.push_back(0);
    table.bits.assign(n * kSurfaceWords, 0);
    for (size_t c = 0; c < n; ++c) {
        table.capped += bad[c];
        table.first.push_back(uint32_t(table.owner.size()));
        for (const Cells &s : images[c]) {
            for (const Cell &p : s) {
                table.xyz.push_back(uint32_t(p.x[0]) | uint32_t(p.x[1]) << 8 | uint32_t(p.x[2]) << 16 | uint32_t(p.x[3]) << 24);
                table.kind.push_back(uint8_t(p.o));
            }
            table.start.push_back(uint32_t(table.xyz.size()));
            table.owner.push_back(int32_t(c));
        }
        for (int o = 0; o <= 6; ++o) {
            const auto &rep = images[c][0];
            const auto at = std::partition_point(rep.begin(), rep.end(), [o](const Cell &p) { return p.o < o; });
            table.cut[c * 7 + size_t(o)] = table.start[table.first[c]] + uint32_t(at - rep.begin());
        }
        for (const Cell &p : images[c][0]) {
            const uint32_t b = box_index(p.x[0], p.x[1], p.x[2], p.x[3], p.o);
            table.bits[c * kSurfaceWords + (b >> 5)] |= 1u << (b & 31);
        }
    }
}

void surface_overlap_cpu(const SurfaceTable &t, int64_t *counts) {
    const int64_t n = int64_t(t.area.size());
    const int64_t m = int64_t(t.owner.size());
    std::fill(counts, counts + n * n, 0);
    ThreadPool::instance().parallel_for(n, 1, [&](int, int64_t lo, int64_t hi) {
        for (int64_t v = lo; v < hi; ++v) {
            const uint32_t *bits = &t.bits[size_t(v) * kSurfaceWords];
            const uint32_t v0 = t.start[t.first[size_t(v)]], v1 = t.start[t.first[size_t(v)] + 1];
            for (int64_t w = 0; w < m; ++w) {
                const uint32_t w0 = t.start[size_t(w)], w1 = t.start[size_t(w) + 1];
                int64_t total = 0;
                for (uint32_t j = w0; j < w1; ++j) {
                    for (uint32_t i = v0; i < v1; ++i) {
                        if (t.kind[i] != t.kind[j]) continue;
                        int d[4];
                        for (int a = 0; a < 4; ++a) d[a] = int(t.xyz[i] >> 8 * a & 255) - int(t.xyz[j] >> 8 * a & 255);
                        bool fresh = true;
                        for (uint32_t h = w0; h < j && fresh; ++h) {
                            int q[4];
                            bool in = true;
                            for (int a = 0; a < 4; ++a) {
                                q[a] = int(t.xyz[h] >> 8 * a & 255) + d[a];
                                in &= q[a] >= 0 && q[a] < kSurfaceBox;
                            }
                            if (!in) continue;
                            const uint32_t b = box_index(q[0], q[1], q[2], q[3], t.kind[h]);
                            fresh = !(bits[b >> 5] >> (b & 31) & 1);
                        }
                        total += fresh;
                    }
                }
                counts[v * n + t.owner[size_t(w)]] += total;
            }
        }
    });
}

}

extern "C" {

void *ym_surface_create(int max_area) {
    auto *t = new ymcore::SurfaceTable;
    ymcore::surface_enumerate(max_area, *t);
    return t;
}

void ym_surface_destroy(void *handle) { delete static_cast<ymcore::SurfaceTable *>(handle); }

void ym_surface_sizes(void *handle, int64_t *sizes) {
    const auto &t = *static_cast<ymcore::SurfaceTable *>(handle);
    sizes[0] = int64_t(t.area.size());
    sizes[1] = int64_t(t.owner.size());
    sizes[2] = t.split;
    sizes[3] = t.capped;
}

void ym_surface_read(void *handle, int32_t *area, int32_t *chords, int32_t *folds, int32_t *orbit, double *su2, double *u1) {
    const auto &t = *static_cast<ymcore::SurfaceTable *>(handle);
    std::copy(t.area.begin(), t.area.end(), area);
    std::copy(t.chords.begin(), t.chords.end(), chords);
    std::copy(t.folds.begin(), t.folds.end(), folds);
    std::copy(t.orbit.begin(), t.orbit.end(), orbit);
    std::copy(t.su2.begin(), t.su2.end(), su2);
    std::copy(t.u1.begin(), t.u1.end(), u1);
}

int ym_surface_overlap(void *handle, int metal, int64_t *counts) {
    const auto &t = *static_cast<ymcore::SurfaceTable *>(handle);
    if (metal) return ymcore::surface_overlap_metal(t, counts) ? 1 : -1;
    ymcore::surface_overlap_cpu(t, counts);
    return 0;
}

}
