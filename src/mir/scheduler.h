#ifndef YUGO_MIR_SCHEDULER_H
#define YUGO_MIR_SCHEDULER_H
#include <condition_variable>
#include <cstdint>
#include <deque>
#include <functional>
#include <mutex>
#include <optional>
#include <pthread.h>
#include <string>
#include <vector>

namespace yugo::mir::interpreter_detail {
// Only the baton holder touches interpreter state, including during unwinding.
// Host threads preserve recursive call stacks but run one at a time; join all
// before destruction. Virtual time advances only when every thread is blocked.
class Scheduler {
  public:
    using ThreadId = uint32_t;
    struct Abort {};
    static constexpr size_t live_limit = 64;
    struct SpawnOptions {
        size_t stack_bytes = 0;
        bool limited = true;
        bool recyclable = false;
    };
    explicit Scheduler(size_t stack_bytes = size_t{64} << 20);
    Scheduler(const Scheduler&) = delete;
    Scheduler& operator=(const Scheduler&) = delete;
    ~Scheduler();
    ThreadId current() const {
        return current_;
    }
    uint64_t now() const {
        return clock_;
    }
    void advance(uint64_t nanoseconds) {
        clock_ += nanoseconds;
    }
    // Creates a runnable thread; the caller keeps the baton. The body runs with
    // the baton held and must not throw. Fails at the live limit (limited threads)
    // or when the host cannot create a thread.
    std::optional<ThreadId> spawn(std::function<void()> body, SpawnOptions options);
    std::optional<ThreadId> spawn(std::function<void()> body) {
        return spawn(std::move(body), SpawnOptions{});
    }
    void yield();
    bool block(std::optional<uint64_t> deadline = std::nullopt);
    // Only the baton holder performs host IO. Advance virtual time only after a
    // timed-out wait, bounded by the next timer and other queues' service quantum.
    uint64_t park_io(uint64_t timeout);
    void wake(ThreadId thread);
    bool finished(ThreadId thread) const;
    void cancel(ThreadId thread);
    void reap(ThreadId thread);
    void abort();
    void shutdown();
    const std::string& failure() const {
        return failure_;
    }
    bool aborted() const {
        return aborted_;
    }

  private:
    enum class State { Runnable, Blocked, IoBlocked, Finished };
    struct Thread {
        State state = State::Runnable;
        std::optional<uint64_t> deadline;
        bool timed_out = false;
        uint64_t io_timeout = 0;
        bool hosted = false;
        bool limited = true;
        bool recyclable = false;
        bool cancelled = false;
        bool pooled = false;
        size_t stack_bytes = 0;
        pthread_t host{};
        std::function<void()> body;
        std::condition_variable wake;
    };
    static void* entry(void* context);
    void run(ThreadId id);
    // Passes the baton to the next runnable thread (resolving timeouts and
    // deadlocks). Called with the lock held by the current baton holder.
    void dispatch();
    void hand(ThreadId thread);
    void await(std::unique_lock<std::mutex>& lock, ThreadId self);
    void check(ThreadId self) const;
    std::mutex mutex_;
    std::deque<Thread> threads_;
    std::deque<ThreadId> runnable_;
    std::deque<ThreadId> io_;
    std::vector<ThreadId> pool_;
    ThreadId current_ = 0;
    std::optional<ThreadId> shutdown_owner_;
    bool aborted_ = false;
    bool stopping_ = false;
    uint64_t clock_ = 0;
    size_t stack_bytes_;
    size_t live_ = 1;
    std::string failure_;
};
}
#endif
