#include "ymcore/ym_pool.hpp"

#include <algorithm>
#include <cstdlib>

#ifdef __APPLE__
#include <pthread/qos.h>
#include <sys/sysctl.h>
#endif

namespace ymcore {

int detect_pcore_count() {
    if (const char *env = std::getenv("YM_THREADS")) {
        int v = std::atoi(env);
        if (v >= 1 && v <= 64) return v;
    }
#ifdef __APPLE__
    int pcores = 0;
    size_t sz = sizeof(pcores);
    if (sysctlbyname("hw.perflevel0.logicalcpu", &pcores, &sz, nullptr, 0) == 0 && pcores > 0) {
        return pcores;
    }
#endif
    unsigned hw = std::thread::hardware_concurrency();
    return hw > 0 ? static_cast<int>(hw) : 4;
}

static void set_pcore_qos() {
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
}

ThreadPool &ThreadPool::instance() {
    static ThreadPool pool;
    return pool;
}

ThreadPool::ThreadPool() {
    set_pcore_qos();
    int n = detect_pcore_count();
    start_workers(std::max(0, n - 1));
}

ThreadPool::~ThreadPool() {
    stop_workers();
}

void ThreadPool::configure(int num_threads) {
    int target = (num_threads <= 0) ? detect_pcore_count() : std::clamp(num_threads, 1, 64);
    if (target == this->num_threads()) return;
    stop_workers();
    start_workers(target - 1);
}

void ThreadPool::start_workers(int n_workers) {
    stop_ = false;
    epoch_ = 0;
    workers_.reserve(n_workers);
    for (int i = 0; i < n_workers; ++i) {
        workers_.emplace_back(&ThreadPool::worker_loop, this, i + 1);
    }
}

void ThreadPool::stop_workers() {
    {
        std::lock_guard<std::mutex> lk(mtx_);
        stop_ = true;
        ++epoch_;
    }
    cv_start_.notify_all();
    for (auto &w : workers_) {
        if (w.joinable()) w.join();
    }
    workers_.clear();
}

void ThreadPool::worker_loop(int tid) {
    set_pcore_qos();
    uint64_t seen = 0;
    for (;;) {
        JobKind k;
        {
            std::unique_lock<std::mutex> lk(mtx_);
            cv_start_.wait(lk, [&] { return stop_ || epoch_ != seen; });
            if (stop_) return;
            seen = epoch_;
            k = kind_;
        }
        if (k == JobKind::Range) {
            const int64_t n = total_n_;
            const int64_t cs = chunk_sz_;
            auto *fn = range_fn_;
            for (;;) {
                int64_t b = next_idx_.fetch_add(cs, std::memory_order_relaxed);
                if (b >= n) break;
                int64_t e = std::min(b + cs, n);
                (*fn)(tid, b, e);
            }
        } else if (k == JobKind::AllThreads) {
            (*all_fn_)(tid);
        }
        {
            std::lock_guard<std::mutex> lk(mtx_);
            if (--active_workers_ == 0) {
                cv_done_.notify_one();
            }
        }
    }
}

void ThreadPool::parallel_for(int64_t n, int64_t grain,
                              const std::function<void(int, int64_t, int64_t)> &fn) {
    if (n <= 0) return;
    int nt = num_threads();
    if (nt <= 1 || n <= grain) {
        fn(0, 0, n);
        return;
    }
    int64_t cs = std::max<int64_t>(1, grain);
    // Keep enough chunks (~8 per thread) for dynamic load balancing without atomic contention
    int64_t max_cs = std::max<int64_t>(1, n / (nt * 8));
    if (cs > max_cs && max_cs >= 1) cs = std::max(grain, max_cs);
    if (n / cs < nt * 2) cs = std::max<int64_t>(1, n / (nt * 4));

    std::unique_lock<std::mutex> lk(mtx_);
    kind_ = JobKind::Range;
    total_n_ = n;
    chunk_sz_ = cs;
    next_idx_.store(0, std::memory_order_relaxed);
    range_fn_ = &fn;
    active_workers_ = static_cast<int>(workers_.size());
    ++epoch_;
    lk.unlock();
    cv_start_.notify_all();

    // Main thread participates as tid = 0
    for (;;) {
        int64_t b = next_idx_.fetch_add(cs, std::memory_order_relaxed);
        if (b >= n) break;
        int64_t e = std::min(b + cs, n);
        fn(0, b, e);
    }

    lk.lock();
    cv_done_.wait(lk, [&] { return active_workers_ == 0; });
    kind_ = JobKind::None;
    range_fn_ = nullptr;
}

void ThreadPool::run_on_all_threads(const std::function<void(int)> &fn) {
    if (workers_.empty()) {
        fn(0);
        return;
    }
    std::unique_lock<std::mutex> lk(mtx_);
    kind_ = JobKind::AllThreads;
    all_fn_ = &fn;
    active_workers_ = static_cast<int>(workers_.size());
    ++epoch_;
    lk.unlock();
    cv_start_.notify_all();

    fn(0);

    lk.lock();
    cv_done_.wait(lk, [&] { return active_workers_ == 0; });
    kind_ = JobKind::None;
    all_fn_ = nullptr;
}

} // namespace ymcore
