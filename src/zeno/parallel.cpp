#include <zeno/parallel.hpp>

namespace zeno
{
namespace
{
std::atomic<bool> poolEnabled{true};
thread_local bool insideRun = false;
} // namespace

void setThreadPool(bool enabled) noexcept { poolEnabled = enabled; }
bool threadPoolEnabled() noexcept { return poolEnabled; }

namespace detail
{
ThreadPool& ThreadPool::instance()
{
    static ThreadPool pool;
    return pool;
}

bool ThreadPool::busy() noexcept { return insideRun; }

ThreadPool::ThreadPool()
{
    const unsigned hardware = std::max(1u, std::thread::hardware_concurrency());
    for(unsigned id = 0; id + 1 < hardware; ++id)
        workers_.emplace_back([this, id] { work(id); });
}

ThreadPool::~ThreadPool()
{
    {
        const std::scoped_lock lock(stateMutex_);
        stop_ = true;
    }
    wake_.notify_all();
    for(auto& w : workers_)
        w.join();
}

void ThreadPool::drain()
{
    for(std::size_t i = next_++; i < count_; i = next_++)
    {
        try
        {
            (*job_)(i);
        }
        catch(...)
        {
            const std::scoped_lock lock(stateMutex_);
            if(!error_)
                error_ = std::current_exception();
            next_ = count_;
        }
    }
}

void ThreadPool::work(std::size_t id)
{
    insideRun = true; // a parallelFor called by a job runs serially
    std::uint64_t seen = 0;
    while(true)
    {
        {
            std::unique_lock lock(stateMutex_);
            wake_.wait(lock, [&] { return stop_ || generation_ != seen; });
            if(stop_)
                return;
            seen = generation_;
            if(id >= helpers_)
                continue; // not needed for this run
        }
        drain();
        {
            const std::scoped_lock lock(stateMutex_);
            if(--active_ == 0)
                done_.notify_one();
        }
    }
}

void ThreadPool::run(std::size_t count, std::size_t helpers, const std::function<void(std::size_t)>& job)
{
    const std::scoped_lock serial(runMutex_);
    helpers = std::min(helpers, workers_.size());
    {
        const std::scoped_lock lock(stateMutex_);
        job_ = &job;
        count_ = count;
        helpers_ = helpers;
        active_ = helpers;
        next_ = 0;
        error_ = nullptr;
        ++generation_;
    }
    wake_.notify_all();
    insideRun = true;
    drain();
    insideRun = false;
    std::exception_ptr error;
    {
        std::unique_lock lock(stateMutex_);
        done_.wait(lock, [&] { return active_ == 0; });
        job_ = nullptr;
        error = error_;
    }
    if(error)
        std::rethrow_exception(error);
}
} // namespace detail
} // namespace zeno
