#include "scheduler.h"
#include <algorithm>

namespace yugo::mir::interpreter_detail {
namespace {
struct Start {
    Scheduler* scheduler;
    Scheduler::ThreadId id;
};
}
Scheduler::Scheduler(size_t stack_bytes) : stack_bytes_(stack_bytes) {
    threads_.emplace_back();
}
Scheduler::~Scheduler() {
    // The owner calls shutdown() before destruction whenever threads were spawned.
    for (auto& thread : threads_) {
        if (thread.hosted) {
            pthread_join(thread.host, nullptr);
        }
    }
}
void* Scheduler::entry(void* context) {
    auto start = *static_cast<Start*>(context);
    delete static_cast<Start*>(context);
    start.scheduler->run(start.id);
    return nullptr;
}
std::optional<Scheduler::ThreadId> Scheduler::spawn(std::function<void()> body,
                                                    SpawnOptions options) {
    std::unique_lock lock(mutex_);
    if ((options.limited && live_ >= live_limit) || aborted_) {
        return {};
    }
    auto stack = options.stack_bytes ? options.stack_bytes : stack_bytes_;
    if (options.recyclable) {
        for (size_t i = pool_.size(); i > 0; --i) {
            auto id = pool_[i - 1];
            auto& thread = threads_[id];
            if (thread.stack_bytes != stack) {
                continue;
            }
            pool_.erase(pool_.begin() + static_cast<std::ptrdiff_t>(i - 1));
            thread.state = State::Runnable;
            thread.deadline.reset();
            thread.timed_out = thread.cancelled = thread.pooled = false;
            thread.limited = options.limited;
            thread.body = std::move(body);
            live_ += thread.limited;
            runnable_.push_back(id);
            thread.wake.notify_one();
            return id;
        }
    }
    auto id = static_cast<ThreadId>(threads_.size());
    threads_.emplace_back();
    auto& thread = threads_.back();
    thread.body = std::move(body);
    thread.limited = options.limited;
    thread.recyclable = options.recyclable;
    thread.stack_bytes = stack;
    pthread_attr_t attributes;
    pthread_attr_init(&attributes);
    pthread_attr_setstacksize(&attributes, stack);
    auto start = new Start{this, id};
    int error = pthread_create(&thread.host, &attributes, entry, start);
    pthread_attr_destroy(&attributes);
    if (error) {
        delete start;
        threads_.pop_back();
        return {};
    }
    thread.hosted = true;
    live_ += thread.limited;
    runnable_.push_back(id);
    return id;
}
void Scheduler::run(ThreadId id) {
    std::unique_lock lock(mutex_);
    auto& thread = threads_[id];
    while (true) {
        bool started = true;
        try {
            await(lock, id);
        } catch (const Abort&) {
            started = false;
        }
        if (started) {
            lock.unlock();
            thread.body();
            lock.lock();
        }
        thread.state = State::Finished;
        thread.body = nullptr;
        live_ -= thread.limited;
        if (shutdown_owner_) {
            hand(*shutdown_owner_);
        } else {
            dispatch();
        }
        if (!thread.recyclable) {
            return;
        }
        thread.wake.wait(
            lock, [&] { return stopping_ || (!thread.pooled && thread.state == State::Runnable); });
        if (stopping_) {
            return;
        }
    }
}
void Scheduler::hand(ThreadId thread) {
    current_ = thread;
    threads_[thread].wake.notify_one();
}
void Scheduler::check(ThreadId self) const {
    if (aborted_ || threads_[self].cancelled) {
        throw Abort{};
    }
}
void Scheduler::await(std::unique_lock<std::mutex>& lock, ThreadId self) {
    threads_[self].wake.wait(lock, [&] { return current_ == self; });
    check(self);
}
void Scheduler::dispatch() {
    auto unfinished = [&](ThreadId id) { return threads_[id].state != State::Finished; };
    if (aborted_) {
        // Unwind the entry thread first; it shuts down the rest in order.
        for (ThreadId id = 0; id < threads_.size(); ++id) {
            if (unfinished(id)) {
                hand(id);
                return;
            }
        }
        return;
    }
    if (runnable_.empty()) {
        std::optional<ThreadId> earliest;
        for (ThreadId id = 0; id < threads_.size(); ++id) {
            const auto& thread = threads_[id];
            if (thread.state == State::Blocked && thread.deadline &&
                (!earliest || *thread.deadline < *threads_[*earliest].deadline)) {
                earliest = id;
            }
        }
        // Queued IO waits do not monopolize the baton while a program thread
        // could produce readiness. Once idle, poll one queue under the baton;
        // multiple queues alternate with a bounded kernel-wait quantum.
        while (!io_.empty() && threads_[io_.front()].state != State::IoBlocked) {
            io_.pop_front();
        }
        if (!io_.empty() && (!earliest || *threads_[*earliest].deadline > clock_)) {
            auto id = io_.front();
            io_.pop_front();
            auto& waiting = threads_[id];
            auto budget = waiting.io_timeout;
            bool other = std::any_of(io_.begin(), io_.end(), [&](ThreadId next) {
                return threads_[next].state == State::IoBlocked;
            });
            if (other) {
                budget = std::min(budget, uint64_t{1000000});
            }
            if (earliest) {
                budget = std::min(budget, *threads_[*earliest].deadline - clock_);
            }
            waiting.io_timeout = budget;
            waiting.state = State::Runnable;
            hand(id);
            return;
        }
        if (!earliest) {
            failure_ = "deadlock: every interpreter thread is blocked and none can wake it";
            aborted_ = true;
            dispatch();
            return;
        }
        auto& thread = threads_[*earliest];
        clock_ = std::max(clock_, *thread.deadline);
        thread.deadline.reset();
        thread.timed_out = true;
        thread.state = State::Runnable;
        runnable_.push_back(*earliest);
    }
    auto next = runnable_.front();
    runnable_.pop_front();
    hand(next);
}
void Scheduler::yield() {
    std::unique_lock lock(mutex_);
    auto self = current_;
    check(self);
    runnable_.push_back(self);
    dispatch();
    await(lock, self);
}
bool Scheduler::block(std::optional<uint64_t> deadline) {
    std::unique_lock lock(mutex_);
    auto self = current_;
    check(self);
    threads_[self].state = State::Blocked;
    threads_[self].deadline = deadline;
    threads_[self].timed_out = false;
    dispatch();
    await(lock, self);
    bool expired = threads_[self].timed_out;
    threads_[self].timed_out = false;
    return expired;
}
uint64_t Scheduler::park_io(uint64_t timeout) {
    if (!timeout) {
        return 0;
    }
    std::unique_lock lock(mutex_);
    auto self = current_;
    check(self);
    threads_[self].state = State::IoBlocked;
    threads_[self].io_timeout = timeout;
    io_.push_back(self);
    dispatch();
    await(lock, self);
    return threads_[self].io_timeout;
}
void Scheduler::wake(ThreadId id) {
    std::unique_lock lock(mutex_);
    auto& thread = threads_.at(id);
    if (thread.state == State::Blocked) {
        thread.state = State::Runnable;
        thread.deadline.reset();
        runnable_.push_back(id);
    }
}
bool Scheduler::finished(ThreadId id) const {
    return threads_.at(id).state == State::Finished;
}
void Scheduler::cancel(ThreadId id) {
    std::unique_lock lock(mutex_);
    auto& thread = threads_.at(id);
    if (thread.state == State::Finished) {
        return;
    }
    thread.cancelled = true;
    if (thread.state == State::Blocked || thread.state == State::IoBlocked) {
        if (thread.state == State::IoBlocked) {
            std::erase(io_, id);
        }
        thread.state = State::Runnable;
        thread.deadline.reset();
        runnable_.push_back(id);
    }
}
void Scheduler::reap(ThreadId id) {
    std::unique_lock lock(mutex_);
    auto& thread = threads_.at(id);
    if (thread.state == State::Finished && thread.recyclable && thread.hosted && !thread.pooled) {
        thread.pooled = true;
        pool_.push_back(id);
    }
}
void Scheduler::shutdown() {
    std::unique_lock lock(mutex_);
    auto self = current_;
    aborted_ = true;
    shutdown_owner_ = self;
    for (ThreadId id = 0; id < threads_.size(); ++id) {
        if (id == self || !threads_[id].hosted || threads_[id].state == State::Finished) {
            continue;
        }
        hand(id);
        threads_[self].wake.wait(lock, [&] { return current_ == self; });
    }
    stopping_ = true;
    for (auto& thread : threads_) {
        if (thread.hosted && thread.recyclable) {
            thread.wake.notify_one();
        }
    }
    lock.unlock();
    for (auto& thread : threads_) {
        if (thread.hosted) {
            pthread_join(thread.host, nullptr);
            thread.hosted = false;
        }
    }
}
void Scheduler::abort() {
    std::unique_lock lock(mutex_);
    aborted_ = true;
}
}
