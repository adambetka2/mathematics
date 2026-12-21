#pragma once

#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <functional>
#include <mutex>
#include <thread>
#include <vector>

namespace ymcore {

/*
 * Persistent Performance-Core Thread Pool (Apple Silicon QoS User-Interactive)
 * ----------------------------------------------------------------------------
 * Eliminates repeated pthread_create/join overhead AND prevents the 2 slow
 * Efficiency cores on M1/M2/M3/M4 Pro/Max from stalling all 8+ Performance
 * cores via dynamic atomic chunk scheduling!
 */
class ThreadPool {
public:
    static ThreadPool &instance();

    void configure(int num_threads);
    int num_threads() const noexcept { return static_cast<int>(workers_.size()) + 1; }

    /* Parallel for over [0, n) with dynamic chunk stealing.
     * Callback signature: void(int tid, int64_t begin, int64_t end)
     * Calling thread participates as tid = 0; workers are tid = 1..n_threads-1. */
    void parallel_for(int64_t n, int64_t grain,
                      const std::function<void(int, int64_t, int64_t)> &fn);

    /* Runs fn(tid) once on every thread in the pool (for thread-local self-tests). */
    void run_on_all_threads(const std::function<void(int)> &fn);

    ~ThreadPool();

private:
    ThreadPool();
    void start_workers(int n_workers);
    void stop_workers();
    void worker_loop(int tid);

    std::vector<std::thread> workers_;
    std::mutex mtx_;
    std::condition_variable cv_start_;
    std::condition_variable cv_done_;

    bool stop_ = false;
    uint64_t epoch_ = 0;
    int active_workers_ = 0;

    enum class JobKind { None, Range, AllThreads };
    JobKind kind_ = JobKind::None;
    int64_t total_n_ = 0;
    int64_t chunk_sz_ = 1;
    std::atomic<int64_t> next_idx_{0};
    const std::function<void(int, int64_t, int64_t)> *range_fn_ = nullptr;
    const std::function<void(int)> *all_fn_ = nullptr;
};

int detect_pcore_count();

} // namespace ymcore
