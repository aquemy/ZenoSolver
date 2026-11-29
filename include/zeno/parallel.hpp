#pragma once

#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <functional>
#include <mutex>
#include <thread>
#include <vector>

namespace zeno
{
/// Number of worker threads for `requested` (0 = hardware concurrency).
[[nodiscard]] inline unsigned workerCount(unsigned requested) noexcept
{
    const unsigned hardware = std::max(1u, std::thread::hardware_concurrency());
    return requested == 0 ? hardware : requested;
}

/// Process-wide choice of parallelFor's threads (the thread-pool switch of
/// zeno/switches.hpp; solveFront and solveBracket set it from their options):
/// a persistent pool of workers, created on first use, or threads created
/// for each call. Both schedule the indices the same way.
void setThreadPool(bool enabled) noexcept;
[[nodiscard]] bool threadPoolEnabled() noexcept;

namespace detail
{
/// The persistent pool: hardware concurrency - 1 workers, plus the calling
/// thread, which takes part in every run. One run at a time; a parallelFor
/// called from inside a run (by a worker or by the caller) runs serially.
class ThreadPool
{
public:
    static ThreadPool& instance();
    /// job(i) for every i in [0, count), on the caller and up to `helpers`
    /// workers, with dynamic scheduling. Rethrows the first exception.
    void run(std::size_t count, std::size_t helpers, const std::function<void(std::size_t)>& job);
    /// True on a worker, and on a caller during its run.
    [[nodiscard]] static bool busy() noexcept;
    ~ThreadPool();
    ThreadPool(const ThreadPool&) = delete;
    ThreadPool& operator=(const ThreadPool&) = delete;

private:
    ThreadPool();
    void work(std::size_t id);
    void drain();

    std::vector<std::thread> workers_;
    std::mutex runMutex_;   ///< one run at a time
    std::mutex stateMutex_; ///< guards the fields below and the two condition variables
    std::condition_variable wake_, done_;
    std::uint64_t generation_ = 0;
    bool stop_ = false;
    const std::function<void(std::size_t)>* job_ = nullptr;
    std::size_t count_ = 0, helpers_ = 0, active_ = 0;
    std::atomic<std::size_t> next_{0};
    std::exception_ptr error_;
};
} // namespace detail

/// Calls body(i) for every i in [0, count), on up to `threads` threads (0 =
/// hardware concurrency), with dynamic scheduling. Rethrows the first exception.
template<class Body>
void parallelFor(std::size_t count, unsigned threads, Body&& body)
{
    const auto workers = static_cast<std::size_t>(std::min<std::size_t>(workerCount(threads), count));
    if(workers <= 1 || detail::ThreadPool::busy())
    {
        for(std::size_t i = 0; i < count; ++i)
            body(i);
        return;
    }
    if(threadPoolEnabled())
    {
        const std::function<void(std::size_t)> job = [&](std::size_t i) { body(i); };
        detail::ThreadPool::instance().run(count, workers - 1, job);
        return;
    }
    std::atomic<std::size_t> next{0};
    std::exception_ptr error;
    std::mutex errorMutex;
    // std::thread rather than std::jthread: Apple's libc++ does not provide
    // jthread on every supported Xcode.
    std::vector<std::thread> pool;
    pool.reserve(workers);
    for(std::size_t w = 0; w < workers; ++w)
        pool.emplace_back([&] {
            for(std::size_t i = next++; i < count; i = next++)
            {
                try
                {
                    body(i);
                }
                catch(...)
                {
                    const std::scoped_lock lock(errorMutex);
                    if(!error)
                        error = std::current_exception();
                    next = count;
                }
            }
        });
    for(auto& thread : pool)
        thread.join();
    if(error)
        std::rethrow_exception(error);
}
} // namespace zeno
