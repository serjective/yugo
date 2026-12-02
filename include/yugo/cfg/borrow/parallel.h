#ifndef YUGO_CFG_BORROW_PARALLEL_H
#define YUGO_CFG_BORROW_PARALLEL_H
#include "yugo/cfg/borrow/engine.h"
#include "yugo/threads.h"
#include <condition_variable>
#include <deque>
#include <exception>
#include <memory>
#include <mutex>

namespace yugo::cfg::borrow {
// Call-graph components can run independently once callee summaries settle. Parallel
// checking reports only a completely clean proof; any diagnostic, budget exhaustion
// or mutating query falls back to sequential checking, which owns diagnostics.
// Cancellation and other exceptions still propagate.
template <class Program>
bool settled_in_parallel(const Program& module, const std::vector<AccessSummary>& accesses,
                         const std::vector<bool>& recursive, const std::vector<uint32_t>& order,
                         const std::vector<std::vector<uint32_t>>& callees, const Limits& limits,
                         size_t points, const WarningOptions& warnings, unsigned jobs) {
    using Engine = borrow::Engine<Program>;
    const auto count = module.functions.size();
    constexpr uint32_t none = UINT32_MAX;
    std::vector<uint32_t> position(count, none), component(count, none);
    for (uint32_t i = 0; i < order.size(); ++i) {
        position[order[i]] = i;
    }
    std::vector<std::vector<uint32_t>> members;
    {
        std::vector<uint32_t> index(count, 0), low(count, 0), stack;
        std::vector<uint8_t> on_stack(count, 0);
        std::vector<std::pair<uint32_t, size_t>> frames;
        uint32_t next = 1;
        auto enter = [&](uint32_t function) {
            index[function] = low[function] = next++;
            stack.push_back(function);
            on_stack[function] = 1;
            frames.push_back({function, 0});
        };
        for (auto root : order) {
            if (index[root]) {
                continue;
            }
            enter(root);
            while (!frames.empty()) {
                auto function = frames.back().first;
                if (frames.back().second < callees[function].size()) {
                    auto callee = callees[function][frames.back().second++];
                    if (position[callee] == none) {
                        continue;
                    }
                    if (!index[callee]) {
                        enter(callee);
                    } else if (on_stack[callee]) {
                        low[function] = std::min(low[function], index[callee]);
                    }
                    continue;
                }
                frames.pop_back();
                if (!frames.empty()) {
                    auto caller = frames.back().first;
                    low[caller] = std::min(low[caller], low[function]);
                }
                if (low[function] == index[function]) {
                    members.emplace_back();
                    uint32_t member;
                    do {
                        member = stack.back();
                        stack.pop_back();
                        on_stack[member] = 0;
                        component[member] = static_cast<uint32_t>(members.size() - 1);
                        members.back().push_back(member);
                    } while (member != function);
                    std::sort(members.back().begin(), members.back().end(),
                              [&](uint32_t a, uint32_t b) { return position[a] < position[b]; });
                }
            }
        }
    }
    std::vector<std::vector<uint32_t>> dependents(members.size());
    std::vector<uint32_t> pending(members.size(), 0);
    for (uint32_t k = 0; k < members.size(); ++k) {
        std::vector<uint32_t> needs;
        for (auto function : members[k]) {
            for (auto callee : callees[function]) {
                if (position[callee] != none && component[callee] != k) {
                    needs.push_back(component[callee]);
                }
            }
        }
        canonical(needs);
        pending[k] = static_cast<uint32_t>(needs.size());
        for (auto need : needs) {
            dependents[need].push_back(k);
        }
    }
    struct Shared {
        std::mutex mutex;
        std::condition_variable changed;
        std::vector<uint32_t> ready;
        size_t remaining = 0;
        bool failed = false;
        std::exception_ptr error;
        size_t work = 0, cells = 0, builds = 0;
    } shared;
    shared.remaining = members.size();
    for (uint32_t k = static_cast<uint32_t>(members.size()); k-- > 0;) {
        if (!pending[k]) {
            shared.ready.push_back(k);
        }
    }
    // Each entry is written by its component's thread and read only by components that
    // start after it is done.
    std::vector<Summary> summaries(count);
    std::vector<RetentionSummary> retentions(count);
    auto worker = [&](unsigned) {
        TypeCache<Program> types(module);
        Report counters;
        size_t builds = 0;
        auto settle = [&](const std::vector<uint32_t>& group) {
            std::vector<std::unique_ptr<Engine>> engines(group.size());
            std::deque<uint32_t> work;
            std::vector<uint8_t> queued(group.size(), 1);
            for (uint32_t i = 0; i < group.size(); ++i) {
                work.push_back(i);
            }
            while (!work.empty()) {
                auto at = work.front();
                work.pop_front();
                queued[at] = 0;
                auto function = group[at];
                ++builds;
                engines[at].reset();
                auto engine = std::make_unique<Engine>(module, module.functions[function],
                                                       summaries, accesses, retentions, limits,
                                                       counters, FunctionId{function}, types);
                try {
                    engine->build();
                } catch (const Exhausted& exhausted) {
                    if (exhausted.resource != Resource::States &&
                        exhausted.resource != Resource::Facts) {
                        throw;
                    }
                    // As in the sequential scheduler, one bounded retry may lose
                    // facts but never loans. Any inconclusive proof returns to the
                    // sequential scheduler, which preserves the precise diagnostic.
                    ++counters.precision_retries;
                    engine.reset();
                    engine = std::make_unique<Engine>(module, module.functions[function], summaries,
                                                      accesses, retentions, limits, counters,
                                                      FunctionId{function}, types, true);
                    engine->build();
                }
                auto summary = engine->summary();
                auto retention =
                    recursive[function] ? RetentionSummary{} : engine->retention_summary();
                engines[at] = std::move(engine);
                if (summary != summaries[function] || retention != retentions[function]) {
                    retentions[function] = std::move(retention);
                    summaries[function] = std::move(summary);
                    for (uint32_t i = 0; i < group.size(); ++i) {
                        const auto& calls = callees[group[i]];
                        if (!queued[i] &&
                            std::find(calls.begin(), calls.end(), function) != calls.end()) {
                            queued[i] = 1;
                            work.push_back(i);
                        }
                    }
                }
            }
            for (auto& engine : engines) {
                Diagnostics found;
                found.configure(warnings);
                if (!engine->check(found)) {
                    return false;
                }
                found.publish_warnings();
                if (!found.all().empty()) {
                    return false;
                }
                engine.reset();
            }
            return true;
        };
        for (;;) {
            uint32_t k = 0;
            {
                std::unique_lock lock(shared.mutex);
                shared.changed.wait(lock, [&] {
                    return shared.failed || !shared.ready.empty() || shared.remaining == 0;
                });
                if (shared.failed || shared.ready.empty()) {
                    break;
                }
                k = shared.ready.back();
                shared.ready.pop_back();
            }
            bool clean = false;
            std::exception_ptr error;
            try {
                clean = settle(members[k]);
            } catch (const Exhausted&) {
            } catch (const Unshared&) {
            } catch (...) {
                error = std::current_exception();
            }
            std::lock_guard lock(shared.mutex);
            if (!clean) {
                shared.failed = true;
                if (error && !shared.error) {
                    shared.error = error;
                }
            } else {
                --shared.remaining;
                for (auto dependent : dependents[k]) {
                    if (--pending[dependent] == 0) {
                        shared.ready.push_back(dependent);
                    }
                }
            }
            shared.changed.notify_all();
        }
        std::lock_guard lock(shared.mutex);
        shared.work = budget_sum(shared.work, counters.work);
        shared.cells = budget_sum(shared.cells, counters.cells);
        shared.builds = budget_sum(shared.builds, builds);
    };
    jobs = std::min<unsigned>(jobs, static_cast<unsigned>(members.size()));
    if (jobs <= 1) {
        worker(0);
    } else {
        run_workers(jobs, worker);
    }
    if (shared.error) {
        std::rethrow_exception(shared.error);
    }
    return !shared.failed && shared.remaining == 0 && shared.builds <= limits.summary_iterations &&
           shared.work <=
               std::max(limits.total_work, budget_product(limits.work_per_point, points)) &&
           shared.cells <=
               std::max(limits.total_cells, budget_product(limits.cells_per_point, points));
}
} // namespace yugo::cfg::borrow
#endif
