#ifndef YUGO_DEVICE_GRAPH_H
#define YUGO_DEVICE_GRAPH_H
#include "yugo/mir.h"
#include <cstdint>
#include <vector>

// Block 0 is never executable, so reversed graphs can use it as a virtual exit.
namespace yugo::device::graph {
using Graph = std::vector<std::vector<uint32_t>>;

inline Graph blocks(const mir::Function& function) {
    Graph graph(function.blocks.size());
    for (uint32_t block = 1; block < function.blocks.size(); ++block) {
        const auto& terminator = function.blocks[block].terminator;
        if (terminator.kind == mir::TermKind::Jump) {
            graph[block] = {terminator.first.value};
        } else if (terminator.kind == mir::TermKind::Branch) {
            graph[block] = {terminator.first.value, terminator.second.value};
        }
    }
    return graph;
}
struct Order {
    std::vector<uint32_t> number;
    std::vector<uint32_t> postorder;
};
inline Order order(const Graph& graph, uint32_t entry) {
    Order result;
    auto count = graph.size();
    result.number.assign(count, 0);
    std::vector<uint8_t> state(count, 0);
    std::vector<std::pair<uint32_t, size_t>> stack{{entry, 0}};
    state[entry] = 1;
    while (!stack.empty()) {
        auto& [node, next] = stack.back();
        const auto& targets = graph[node];
        if (next < targets.size()) {
            auto target = targets[next++];
            if (target < count && !state[target]) {
                state[target] = 1;
                stack.push_back({target, 0});
            }
            continue;
        }
        result.postorder.push_back(node);
        stack.pop_back();
    }
    for (size_t i = 0; i < result.postorder.size(); ++i) {
        result.number[result.postorder[i]] = static_cast<uint32_t>(result.postorder.size() - i);
    }
    return result;
}
inline std::vector<uint32_t> dominators(const Graph& graph, uint32_t entry, const Order& order) {
    auto count = graph.size();
    std::vector<uint32_t> dominator(count, 0);
    std::vector<bool> known(count, false);
    dominator[entry] = entry;
    known[entry] = true;
    Graph predecessors(count);
    for (uint32_t node = 0; node < count; ++node) {
        if (!order.number[node]) {
            continue;
        }
        for (auto target : graph[node]) {
            predecessors[target].push_back(node);
        }
    }
    auto intersect = [&](uint32_t a, uint32_t b) {
        while (a != b) {
            while (order.number[a] > order.number[b]) {
                a = dominator[a];
            }
            while (order.number[b] > order.number[a]) {
                b = dominator[b];
            }
        }
        return a;
    };
    for (bool changed = true; changed;) {
        changed = false;
        for (auto it = order.postorder.rbegin(); it != order.postorder.rend(); ++it) {
            auto node = *it;
            if (node == entry) {
                continue;
            }
            uint32_t chosen = 0;
            bool found = false;
            for (auto predecessor : predecessors[node]) {
                if (known[predecessor]) {
                    chosen = found ? intersect(predecessor, chosen) : predecessor;
                    found = true;
                }
            }
            if (found && (!known[node] || chosen != dominator[node])) {
                dominator[node] = chosen;
                known[node] = true;
                changed = true;
            }
        }
    }
    return dominator;
}
}
#endif
