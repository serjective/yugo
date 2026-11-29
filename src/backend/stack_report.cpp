#include "yugo/stack_report.h"
#include <algorithm>
#include <numeric>

namespace yugo::stack {
namespace {
std::vector<std::vector<uint32_t>> components(const std::vector<Function>& functions) {
    const auto count = static_cast<uint32_t>(functions.size());
    constexpr uint32_t unvisited = UINT32_MAX;
    std::vector<uint32_t> index(count, unvisited), low(count, 0);
    std::vector<uint8_t> on_stack(count, 0);
    std::vector<uint32_t> stack;
    std::vector<std::vector<uint32_t>> result;
    struct Frame {
        uint32_t node;
        size_t edge;
    };
    std::vector<Frame> work;
    uint32_t next = 0;
    for (uint32_t root = 0; root < count; ++root) {
        if (index[root] != unvisited) {
            continue;
        }
        work.push_back({root, 0});
        index[root] = low[root] = next++;
        stack.push_back(root);
        on_stack[root] = 1;
        while (!work.empty()) {
            auto& frame = work.back();
            const auto& calls = functions[frame.node].calls;
            const auto& tails = functions[frame.node].tail_calls;
            if (frame.edge < calls.size() + tails.size()) {
                auto callee = frame.edge < calls.size() ? calls[frame.edge]
                                                        : tails[frame.edge - calls.size()];
                ++frame.edge;
                if (callee >= count) {
                    continue;
                }
                if (index[callee] == unvisited) {
                    index[callee] = low[callee] = next++;
                    stack.push_back(callee);
                    on_stack[callee] = 1;
                    work.push_back({callee, 0});
                } else if (on_stack[callee]) {
                    low[frame.node] = std::min(low[frame.node], index[callee]);
                }
                continue;
            }
            auto node = frame.node;
            work.pop_back();
            if (!work.empty()) {
                low[work.back().node] = std::min(low[work.back().node], low[node]);
            }
            if (low[node] == index[node]) {
                std::vector<uint32_t> component;
                uint32_t member;
                do {
                    member = stack.back();
                    stack.pop_back();
                    on_stack[member] = 0;
                    component.push_back(member);
                } while (member != node);
                result.push_back(std::move(component));
            }
        }
    }
    return result;
}
std::string display(const Function& function) {
    return function.name.empty() ? function.symbol : function.name;
}
}

// Tail calls reuse the caller frame. A component is unbounded recursion only
// when an ordinary call stays inside it; tail-only cycles need the largest
// member frame plus its deepest external call.
std::vector<Estimate> estimate(const std::vector<Function>& functions) {
    std::vector<Estimate> result(functions.size());
    constexpr uint32_t outside = UINT32_MAX;
    std::vector<uint32_t> component_of(functions.size(), outside);
    uint32_t number = 0;
    for (const auto& component : components(functions)) {
        const uint32_t current = number++;
        for (auto member : component) {
            component_of[member] = current;
        }
        auto inside = [&](uint32_t callee) {
            return callee < functions.size() && component_of[callee] == current;
        };
        bool recursive = false;
        for (auto member : component) {
            for (auto callee : functions[member].calls) {
                recursive |= inside(callee);
            }
        }
        if (recursive) {
            for (auto member : component) {
                result[member].cause = Cause::Recursion;
                result[member].culprit = member;
            }
            continue;
        }
        std::vector<Estimate> own(component.size());
        for (size_t m = 0; m < component.size(); ++m) {
            auto node = component[m];
            const auto& function = functions[node];
            auto& estimate = own[m];
            if (!function.frame) {
                estimate.cause = Cause::Unmeasured;
            } else if (function.dynamic) {
                estimate.cause = Cause::Dynamic;
            } else if (function.indirect) {
                estimate.cause = Cause::Indirect;
            }
            estimate.culprit = node;
            uint64_t deepest = 0;
            for (auto callee : function.calls) {
                if (callee >= functions.size()) {
                    continue;
                }
                const auto& below = result[callee];
                if (estimate.cause != Cause::None) {
                    break;
                }
                if (below.cause != Cause::None) {
                    estimate.cause = below.cause;
                    estimate.culprit = below.culprit;
                    estimate.next = callee;
                    break;
                }
                if (!estimate.next || *below.stack > deepest) {
                    deepest = *below.stack;
                    estimate.next = callee;
                }
            }
            if (estimate.cause != Cause::None) {
                continue;
            }
            uint64_t need = *function.frame + deepest;
            for (auto callee : function.tail_calls) {
                if (callee >= functions.size() || inside(callee)) {
                    continue;
                }
                const auto& below = result[callee];
                if (below.cause != Cause::None) {
                    estimate.cause = below.cause;
                    estimate.culprit = below.culprit;
                    estimate.next = callee;
                    break;
                }
                if (*below.stack > need) {
                    need = *below.stack;
                    estimate.next = callee;
                }
            }
            if (estimate.cause == Cause::None) {
                estimate.stack = need;
            }
        }
        // Joined by tail calls, the members share the first cause or the largest need.
        size_t chosen = 0;
        for (size_t m = 0; m < component.size(); ++m) {
            if (own[m].cause != Cause::None) {
                chosen = m;
                break;
            }
            if (*own[m].stack > *own[chosen].stack) {
                chosen = m;
            }
        }
        for (size_t m = 0; m < component.size(); ++m) {
            auto& estimate = result[component[m]];
            estimate = own[m];
            if (m != chosen) {
                estimate.cause = own[chosen].cause;
                estimate.culprit = own[chosen].culprit;
                estimate.stack = own[chosen].stack;
            }
        }
    }
    return result;
}
std::vector<uint32_t> path(const std::vector<Estimate>& estimates, uint32_t from) {
    std::vector<uint32_t> result;
    std::optional<uint32_t> at = from;
    while (at && *at < estimates.size() && result.size() < estimates.size()) {
        result.push_back(*at);
        at = estimates[*at].next;
    }
    return result;
}
std::string describe(const std::vector<Function>& functions, const Estimate& estimate) {
    if (estimate.cause == Cause::None || estimate.culprit >= functions.size()) {
        return {};
    }
    auto name = "'" + display(functions[estimate.culprit]) + "'";
    switch (estimate.cause) {
    case Cause::Recursion:
        return "recursion through " + name;
    case Cause::Indirect:
        return "an indirect call in " + name;
    case Cause::Dynamic:
        return "a dynamic frame in " + name;
    case Cause::Unmeasured:
        return "no measured frame for " + name;
    case Cause::None:
        break;
    }
    return {};
}
json::Value report(const Header& header, const std::vector<Function>& functions,
                   const std::vector<Estimate>& estimates) {
    std::vector<uint32_t> order(functions.size());
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(),
              [&](uint32_t a, uint32_t b) { return functions[a].symbol < functions[b].symbol; });
    auto symbols = [&](std::vector<std::string> names) {
        std::sort(names.begin(), names.end());
        names.erase(std::unique(names.begin(), names.end()), names.end());
        auto array = json::Value::array();
        for (auto& name : names) {
            array.push(std::move(name));
        }
        return array;
    };
    auto list = json::Value::array();
    for (auto i : order) {
        const auto& function = functions[i];
        const auto& estimate = estimates[i];
        auto entry = json::Value::object();
        entry.set("symbol", function.symbol);
        entry.set("name", function.name.empty() ? json::Value() : json::Value(function.name));
        if (function.location) {
            auto location = json::Value::object();
            location.set("file", function.location->file);
            location.set("line", function.location->line);
            location.set("column", function.location->column);
            entry.set("location", std::move(location));
        } else {
            entry.set("location", nullptr);
        }
        entry.set("frame", function.frame ? json::Value(*function.frame) : json::Value());
        entry.set("dynamic", function.dynamic);
        std::vector<std::string> calls;
        for (auto callee : function.calls) {
            if (callee < functions.size()) {
                calls.push_back(functions[callee].symbol);
            }
        }
        entry.set("calls", symbols(std::move(calls)));
        std::vector<std::string> tails;
        for (auto callee : function.tail_calls) {
            if (callee < functions.size()) {
                tails.push_back(functions[callee].symbol);
            }
        }
        entry.set("tail_calls", symbols(std::move(tails)));
        entry.set("external", symbols(function.external));
        entry.set("indirect", function.indirect);
        entry.set("stack", estimate.stack ? json::Value(*estimate.stack) : json::Value());
        auto cause = describe(functions, estimate);
        entry.set("unknown", cause.empty() ? json::Value() : json::Value(cause));
        auto steps = json::Value::array();
        for (auto step : path(estimates, i)) {
            steps.push(functions[step].symbol);
        }
        entry.set("path", std::move(steps));
        list.push(std::move(entry));
    }
    auto document = json::Value::object();
    document.set("version", 1);
    document.set("target", header.target);
    document.set("optimization", header.optimization);
    document.set("limit", header.limit ? json::Value(header.limit) : json::Value());
    document.set("functions", std::move(list));
    return document;
}
}
