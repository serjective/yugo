#include "graph.h"
#include "yugo/device.h"
#include <algorithm>
#include <span>

namespace yugo::device {
namespace {
class Structurer {
    const mir::Function& function_;
    std::vector<uint32_t> order_; // Reverse postorder number + 1; 0 for unreachable blocks.
    std::vector<BlockId> postorder_;
    std::vector<uint32_t> dominator_; // Immediate dominator (block index); entry: itself.
    std::vector<std::vector<uint32_t>> children_;
    std::vector<bool> merge_, header_;
    struct Frame {
        enum class Kind { Loop, Block, If } kind;
        uint32_t block = 0;
    };
    std::vector<Frame> context_;

    std::vector<uint32_t> successors(uint32_t block) const {
        const auto& terminator = function_.blocks[block].terminator;
        switch (terminator.kind) {
        case mir::TermKind::Jump:
            return {terminator.first.value};
        case mir::TermKind::Branch:
            return {terminator.first.value, terminator.second.value};
        default:
            return {};
        }
    }
    void number() {
        auto ordered = graph::order(graph::blocks(function_), 1);
        order_ = std::move(ordered.number);
        for (auto block : ordered.postorder) {
            postorder_.push_back(BlockId{block});
        }
    }
    void dominate() {
        auto count = function_.blocks.size();
        graph::Order ordered{order_, {}};
        for (auto block : postorder_) {
            ordered.postorder.push_back(block.value);
        }
        dominator_ = graph::dominators(graph::blocks(function_), 1, ordered);
        children_.assign(count, {});
        merge_.assign(count, false);
        header_.assign(count, false);
        std::vector<uint32_t> forward(count, 0);
        for (uint32_t block = 1; block < count; ++block) {
            if (!order_[block]) {
                continue;
            }
            if (block != 1) {
                children_[dominator_[block]].push_back(block);
            }
            for (auto target : successors(block)) {
                if (order_[target] <= order_[block]) {
                    header_[target] = true;
                } else {
                    ++forward[target];
                }
            }
        }
        for (uint32_t block = 1; block < count; ++block) {
            merge_[block] = forward[block] >= 2;
            std::sort(children_[block].begin(), children_[block].end(),
                      [&](uint32_t a, uint32_t b) { return order_[a] < order_[b]; });
        }
    }
    bool dominates(uint32_t a, uint32_t b) const {
        while (true) {
            if (a == b) {
                return true;
            }
            if (b == 1) {
                return false;
            }
            b = dominator_[b];
        }
    }
    // Every back edge targets a dominator of its source.
    bool reducible() const {
        for (uint32_t block = 1; block < function_.blocks.size(); ++block) {
            if (!order_[block]) {
                continue;
            }
            for (auto target : successors(block)) {
                if (order_[target] <= order_[block] && !dominates(target, block)) {
                    return false;
                }
            }
        }
        return true;
    }
    uint32_t depth_of(Frame::Kind kind, uint32_t block) const {
        uint32_t depth = 0;
        for (auto it = context_.rbegin(); it != context_.rend(); ++it) {
            if (it->kind == Frame::Kind::If) {
                continue;
            }
            if (it->kind == kind && it->block == block) {
                return depth;
            }
            ++depth;
        }
        return depth;
    }
    void branch(uint32_t source, uint32_t target, std::vector<Structured>& out) {
        if (order_[target] <= order_[source]) {
            out.push_back({Structured::Kind::Continue,
                           BlockId{target},
                           depth_of(Frame::Kind::Loop, target),
                           {},
                           {}});
        } else if (merge_[target]) {
            out.push_back({Structured::Kind::Break,
                           BlockId{target},
                           depth_of(Frame::Kind::Block, target),
                           {},
                           {}});
        } else {
            tree(target, out);
        }
    }
    void within(uint32_t block, std::span<const uint32_t> merges, std::vector<Structured>& out) {
        if (merges.empty()) {
            out.push_back({Structured::Kind::Code, BlockId{block}, 0, {}, {}});
            const auto& terminator = function_.blocks[block].terminator;
            switch (terminator.kind) {
            case mir::TermKind::Jump:
                branch(block, terminator.first.value, out);
                break;
            case mir::TermKind::Branch: {
                Structured choice{Structured::Kind::If, BlockId{block}, 0, {}, {}};
                context_.push_back({Frame::Kind::If, block});
                branch(block, terminator.first.value, choice.body);
                branch(block, terminator.second.value, choice.otherwise);
                context_.pop_back();
                out.push_back(std::move(choice));
                break;
            }
            case mir::TermKind::Return:
                out.push_back({Structured::Kind::Return, BlockId{block}, 0, {}, {}});
                break;
            default:
                out.push_back({Structured::Kind::Unreachable, BlockId{block}, 0, {}, {}});
                break;
            }
            return;
        }
        auto follower = merges.back();
        Structured construct{Structured::Kind::Block, BlockId{follower}, 0, {}, {}};
        context_.push_back({Frame::Kind::Block, follower});
        within(block, merges.first(merges.size() - 1), construct.body);
        context_.pop_back();
        out.push_back(std::move(construct));
        tree(follower, out);
    }
    void tree(uint32_t block, std::vector<Structured>& out) {
        std::vector<uint32_t> merges;
        for (auto child : children_[block]) {
            if (merge_[child]) {
                merges.push_back(child);
            }
        }
        if (header_[block]) {
            Structured loop{Structured::Kind::Loop, BlockId{block}, 0, {}, {}};
            context_.push_back({Frame::Kind::Loop, block});
            within(block, merges, loop.body);
            context_.pop_back();
            out.push_back(std::move(loop));
        } else {
            within(block, merges, out);
        }
    }

  public:
    explicit Structurer(const mir::Function& function) : function_(function) {}
    Structured run(std::string& error) {
        Structured root{Structured::Kind::Block, BlockId{}, 0, {}, {}};
        if (function_.blocks.size() < 2) {
            error = "a device function has no body";
            return {};
        }
        number();
        dominate();
        if (!reducible()) {
            error = "irreducible control flow in device function " + function_.name;
            return {};
        }
        tree(1, root.body);
        return root;
    }
};
}
Structured structure(const mir::Function& function, std::string& error) {
    return Structurer(function).run(error);
}
}
