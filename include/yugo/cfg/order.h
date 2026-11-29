#ifndef YUGO_CFG_ORDER_H
#define YUGO_CFG_ORDER_H
#include <cstdint>
#include <functional>
#include <queue>
#include <vector>

namespace yugo::cfg {
struct BlockOrder {
    std::vector<uint32_t> blocks;
    std::vector<uint32_t> rank;
    std::vector<bool> reachable;
    std::vector<std::vector<uint32_t>> predecessors;
};
template <class Successors> BlockOrder block_order(size_t count, Successors&& successors) {
    BlockOrder order;
    order.rank.assign(count, 0);
    order.reachable.assign(count, false);
    order.predecessors.resize(count);
    if (count < 2) {
        return order;
    }
    struct Frame {
        uint32_t block;
        std::vector<uint32_t> targets;
        size_t next = 0;
    };
    std::vector<Frame> stack;
    std::vector<uint32_t> postorder;
    order.reachable[1] = true;
    stack.push_back({1, successors(1)});
    while (!stack.empty()) {
        auto& frame = stack.back();
        if (frame.next == frame.targets.size()) {
            postorder.push_back(frame.block);
            stack.pop_back();
            continue;
        }
        auto block = frame.block, target = frame.targets[frame.next++];
        order.predecessors[target].push_back(block);
        if (!order.reachable[target]) {
            order.reachable[target] = true;
            stack.push_back({target, successors(target)});
        }
    }
    order.blocks.assign(postorder.rbegin(), postorder.rend());
    for (size_t i = 0; i < order.blocks.size(); ++i) {
        order.rank[order.blocks[i]] = static_cast<uint32_t>(i);
    }
    return order;
}
class BlockWorklist {
    const BlockOrder& order_;
    std::vector<bool> queued_;
    std::priority_queue<uint32_t, std::vector<uint32_t>, std::greater<>> ranks_;

  public:
    explicit BlockWorklist(const BlockOrder& order) : order_(order), queued_(order.reachable) {
        for (uint32_t i = 0; i < order.blocks.size(); ++i) {
            ranks_.push(i);
        }
    }
    bool empty() const {
        return ranks_.empty();
    }
    uint32_t pop() {
        auto block = order_.blocks[ranks_.top()];
        ranks_.pop();
        queued_[block] = false;
        return block;
    }
    void push(uint32_t block) {
        if (!queued_[block]) {
            queued_[block] = true;
            ranks_.push(order_.rank[block]);
        }
    }
};
}
#endif
