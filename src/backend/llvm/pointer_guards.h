#ifndef YUGO_LLVM_POINTER_GUARDS_H
#define YUGO_LLVM_POINTER_GUARDS_H
#include "yugo/mir.h"
#include <algorithm>
#include <cstdint>
#include <vector>

namespace yugo {
// Must-nonnull facts for raw pointer values in local slots whose addresses never
// escape. Pointee fields, globals, borrowed slots and coroutine frames are not
// tracked. Copies transfer a fact; every assignment replaces it. Thus calls may
// mutate pointees without invalidating a fact about the pointer value itself.
// This only suppresses repeated diagnostic guards, not allocation/bounds checks.
class PointerGuards {
    using State = std::vector<uint64_t>;
    std::vector<int32_t> bits_;
    State entries_;
    State current_;

    bool known(const State& state, mir::LocalId local) const {
        if (!local || local.value >= bits_.size() || bits_[local.value] < 0) {
            return false;
        }
        auto bit = static_cast<uint32_t>(bits_[local.value]);
        return (state[bit / 64] >> (bit % 64)) & 1;
    }
    void set(State& state, mir::LocalId local, bool value) const {
        if (local && local.value < bits_.size() && bits_[local.value] >= 0) {
            auto bit = static_cast<uint32_t>(bits_[local.value]);
            auto mask = uint64_t{1} << (bit % 64);
            state[bit / 64] = value ? state[bit / 64] | mask : state[bit / 64] & ~mask;
        }
    }
    static bool accesses_place(mir::Op op) {
        return op == mir::Op::Load || op == mir::Op::Move || op == mir::Op::Store ||
               op == mir::Op::Address || op == mir::Op::PlaceTag;
    }
    void transfer(State& state, const mir::Instruction& in) const {
        auto base = in.place.base.local();
        bool whole = base && in.place.projections.empty();
        if (accesses_place(in.op) && base && !in.place.projections.empty() &&
            in.place.projections.front().kind == mir::ProjectionKind::Dereference) {
            // The first dereference checks the local's pointer value on every path
            // that reaches the remainder of this instruction.
            set(state, base, true);
        }
        bool result = false;
        if ((in.op == mir::Op::Load || in.op == mir::Op::Move) && whole) {
            result = known(state, base);
        } else if (in.op == mir::Op::Address) {
            result =
                whole || (!in.place.projections.empty() &&
                          in.place.projections.back().kind == mir::ProjectionKind::Dereference);
        } else if (in.op == mir::Op::Raw &&
                   (in.raw == cfg::RawOp::Cast || in.raw == cfg::RawOp::CastConst ||
                    in.raw == cfg::RawOp::AsConst)) {
            result = known(state, in.operands[0]);
        }
        if (whole && in.op == mir::Op::Store) {
            set(state, base, known(state, in.operands[0]));
        } else if (whole && (in.op == mir::Op::Move || in.op == mir::Op::Drop)) {
            set(state, base, false);
        }
        set(state, in.result, result);
        for (auto output : in.outputs) {
            set(state, output, false);
        }
        if (in.op == mir::Op::Asm) {
            std::fill(state.begin(), state.end(), 0);
        }
    }

  public:
    void reset(const mir::Types& types, const mir::Function& function,
               size_t limit = size_t{1} << 20) {
        bits_.clear();
        entries_.clear();
        current_.clear();
        if (function.coroutine || function.naked || function.blocks.size() <= 1 ||
            function.locals.size() > limit) {
            return;
        }
        std::vector<bool> eligible(function.locals.size(), false);
        for (size_t i = 1; i < eligible.size(); ++i) {
            const auto& local = function.locals[i];
            eligible[i] = types[local.type].kind == mir::TypeKind::Pointer &&
                          (!local.parameter || local.convention == mir::Convention::Owned);
        }
        size_t work = eligible.size();
        for (const auto& block : function.blocks) {
            if (block.instructions.size() > limit - work) {
                return;
            }
            work += block.instructions.size();
            for (const auto& in : block.instructions) {
                auto base = in.place.base.local();
                if (!base || in.op == mir::Op::Load || in.op == mir::Op::Move ||
                    in.op == mir::Op::Store || in.op == mir::Op::Drop ||
                    in.op == mir::Op::PlaceTag) {
                    continue;
                }
                if (in.place.projections.empty() ||
                    in.place.projections.front().kind != mir::ProjectionKind::Dereference) {
                    eligible[base.value] = false;
                }
            }
        }
        uint32_t count = 0;
        bits_.assign(eligible.size(), -1);
        for (size_t i = 1; i < eligible.size(); ++i) {
            if (eligible[i]) {
                bits_[i] = static_cast<int32_t>(count++);
            }
        }
        size_t words = (count + 63) / 64;
        auto abandon = [&] {
            bits_.clear();
            entries_.clear();
            current_.clear();
        };
        if (!words || function.blocks.size() > (limit - work) / words) {
            abandon();
            return;
        }
        entries_.assign(function.blocks.size() * words, 0);
        work += function.blocks.size() * words;
        std::vector<bool> seen(function.blocks.size(), false), queued(seen);
        std::vector<uint32_t> pending{1};
        seen[1] = queued[1] = true;
        State state(words, 0);
        while (!pending.empty()) {
            auto b = pending.back();
            pending.pop_back();
            queued[b] = false;
            const auto& block = function.blocks[b];
            auto cost = block.instructions.size() + 3 * words;
            if (cost > limit - work) {
                abandon();
                return;
            }
            work += cost;
            std::copy_n(entries_.begin() + b * words, words, state.begin());
            for (const auto& in : block.instructions) {
                transfer(state, in);
            }
            auto merge = [&](uint32_t next) {
                // Entry always includes the initial invocation with no facts.
                if (next == 1) {
                    return;
                }
                bool changed = !seen[next];
                for (size_t w = 0; w < words; ++w) {
                    auto& entry = entries_[next * words + w];
                    auto merged = seen[next] ? entry & state[w] : state[w];
                    changed |= merged != entry;
                    entry = merged;
                }
                seen[next] = true;
                if (changed && !queued[next]) {
                    queued[next] = true;
                    pending.push_back(next);
                }
            };
            if (block.terminator.kind == mir::TermKind::Jump ||
                block.terminator.kind == mir::TermKind::Branch) {
                merge(block.terminator.first.value);
            }
            if (block.terminator.kind == mir::TermKind::Branch) {
                merge(block.terminator.second.value);
            }
        }
        current_.assign(words, 0);
    }
    void begin(uint32_t block) {
        if (!entries_.empty()) {
            auto words = current_.size();
            std::copy_n(entries_.begin() + block * words, words, current_.begin());
        }
    }
    bool checked(mir::LocalId local) {
        bool result = known(current_, local);
        set(current_, local, true);
        return result;
    }
    void advance(const mir::Instruction& in) {
        if (!entries_.empty()) {
            transfer(current_, in);
        }
    }
};
} // namespace yugo
#endif
