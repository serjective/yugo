#ifndef YUGO_CFG_COROUTINE_H
#define YUGO_CFG_COROUTINE_H
#include "yugo/cfg/availability.h"
#include <optional>

namespace yugo::cfg {
// Parameters are always resident. Other locals need frame storage if live across
// suspension and later read, dropped or addressed. Semantic residency must contain
// concrete residency. Co-live or escaping-address locals cannot share frame bytes.
template <class Program> class CoroutineAnalysis {
    using Bits = std::vector<bool>;
    const Program& module_;
    const typename Program::Function& function_;
    size_t blocks_ = 0, locals_ = 0;
    size_t budget_ = 64000000;
    std::vector<uint32_t> order_;
    std::vector<std::vector<uint32_t>> predecessors_;
    Bits addressed_, escaping_, parameters_;
    std::vector<Bits> initialized_, live_;
    bool valid_ = false;

    std::vector<uint32_t> successors(uint32_t b) const {
        const auto& term = function_.blocks[b].terminator;
        std::vector<uint32_t> result;
        if (term.kind == TermKind::Jump || term.kind == TermKind::Branch ||
            term.kind == TermKind::Suspend) {
            result.push_back(term.first.value);
        }
        if (term.kind == TermKind::Branch || term.kind == TermKind::Suspend) {
            result.push_back(term.second.value);
        }
        return result;
    }
    bool spend(size_t cost) {
        if (cost > budget_) {
            return false;
        }
        budget_ -= cost;
        return true;
    }
    static bool whole_store(const Instruction& in) {
        return (in.op == Op::Store || in.op == Op::OutCommit) && in.place.base.is_local() &&
               in.place.projections.empty();
    }
    void transfer(Bits& state, const Instruction& in) const {
        for (auto consumed : consumed_operands(module_, function_, in)) {
            state[consumed.value] = false;
        }
        if ((in.op == Op::Move || in.op == Op::Drop) && in.place.base.is_local() &&
            in.place.projections.empty()) {
            state[in.place.base.value] = false;
        }
        if (in.result) {
            state[in.result.value] = true;
        }
        for (auto output : in.outputs) {
            state[output.value] = true;
        }
        if (whole_store(in)) {
            state[in.place.base.value] = true;
        }
    }
    Bits entry_state(uint32_t b) const {
        Bits state = b == 1 ? parameters_ : Bits(locals_);
        for (auto pred : predecessors_[b]) {
            for (size_t l = 1; l < locals_; ++l) {
                state[l] = state[l] || initialized_[pred][l];
            }
        }
        return state;
    }
    bool analyze() {
        if (blocks_ < 2 || (locals_ && blocks_ > 4000000 / locals_)) {
            return false;
        }
        predecessors_.assign(blocks_, {});
        std::vector<bool> reachable(blocks_);
        order_ = {1};
        reachable[1] = true;
        for (size_t i = 0; i < order_.size(); ++i) {
            for (auto target : successors(order_[i])) {
                if (!target || target >= blocks_) {
                    return false;
                }
                predecessors_[target].push_back(order_[i]);
                if (!reachable[target]) {
                    reachable[target] = true;
                    order_.push_back(target);
                }
            }
        }
        addressed_.assign(locals_, false);
        escaping_.assign(locals_, false);
        parameters_.assign(locals_, false);
        for (size_t l = 1; l < locals_; ++l) {
            parameters_[l] = function_.locals[l].parameter;
        }
        for (auto b : order_) {
            for (const auto& in : function_.blocks[b].instructions) {
                if (in.place.base.is_local() && in.op != Op::Load && in.op != Op::Store &&
                    in.op != Op::Move && in.op != Op::Drop && in.op != Op::PlaceTag) {
                    addressed_[in.place.base.value] = true;
                    escaping_[in.place.base.value] =
                        escaping_[in.place.base.value] || in.op != Op::CoroutinePoll;
                }
            }
        }
        initialized_.assign(blocks_, Bits(locals_));
        std::vector<uint32_t> work(order_.rbegin(), order_.rend());
        std::vector<bool> queued(blocks_);
        for (auto b : order_) {
            queued[b] = true;
        }
        while (!work.empty()) {
            auto b = work.back();
            work.pop_back();
            queued[b] = false;
            if (!spend(locals_ * (predecessors_[b].size() + 1) +
                       function_.blocks[b].instructions.size())) {
                return false;
            }
            Bits state = entry_state(b);
            for (const auto& in : function_.blocks[b].instructions) {
                transfer(state, in);
            }
            if (state != initialized_[b]) {
                initialized_[b] = std::move(state);
                for (auto target : successors(b)) {
                    if (!queued[target]) {
                        queued[target] = true;
                        work.push_back(target);
                    }
                }
            }
        }
        live_.assign(blocks_, Bits(locals_));
        work.assign(order_.begin(), order_.end());
        for (auto b : order_) {
            queued[b] = true;
        }
        while (!work.empty()) {
            auto b = work.back();
            work.pop_back();
            queued[b] = false;
            if (!spend(locals_ * 3 + function_.blocks[b].instructions.size())) {
                return false;
            }
            Bits state(locals_);
            for (auto target : successors(b)) {
                for (size_t l = 1; l < locals_; ++l) {
                    state[l] = state[l] || live_[target][l];
                }
            }
            const auto& block = function_.blocks[b];
            if (block.terminator.value) {
                state[block.terminator.value.value] = true;
            }
            for (auto it = block.instructions.rbegin(); it != block.instructions.rend(); ++it) {
                const auto& in = *it;
                if (in.result) {
                    state[in.result.value] = false;
                }
                for (auto output : in.outputs) {
                    state[output.value] = false;
                }
                // Dropping a drop-free value reads nothing; cancellation drops of view
                // temporaries must not make them resident.
                bool inert = in.op == Op::Drop && in.place.base.is_local() &&
                             !module_.types.needs_drop(function_.locals[in.place.base.value].type);
                if (whole_store(in)) {
                    state[in.place.base.value] = false;
                } else if (in.place.base.is_local() && !inert) {
                    state[in.place.base.value] = true;
                }
                for (const auto& projection : in.place.projections) {
                    if (projection.index) {
                        state[projection.index.value] = true;
                    }
                }
                for (auto operand : in.operands) {
                    state[operand.value] = true;
                }
            }
            if (state != live_[b]) {
                live_[b] = std::move(state);
                for (auto pred : predecessors_[b]) {
                    if (!queued[pred]) {
                        queued[pred] = true;
                        work.push_back(pred);
                    }
                }
            }
        }
        return true;
    }

  public:
    CoroutineAnalysis(const Program& module, const typename Program::Function& function)
        : module_(module), function_(function), blocks_(function.blocks.size()),
          locals_(function.locals.size()) {
        valid_ = analyze();
    }
    bool valid() const {
        return valid_;
    }
    std::vector<LocalId> residents() const {
        Bits resident = parameters_;
        for (auto b : order_) {
            const auto& term = function_.blocks[b].terminator;
            if (term.kind != TermKind::Suspend) {
                continue;
            }
            for (size_t l = 1; l < locals_; ++l) {
                const auto& local = function_.locals[l];
                resident[l] = resident[l] || (initialized_[b][l] &&
                                              (live_[term.first.value][l] ||
                                               live_[term.second.value][l] || addressed_[l] ||
                                               (local.convention == Convention::Owned &&
                                                module_.types.needs_drop(local.type))));
            }
        }
        std::vector<LocalId> result;
        for (uint32_t l = 1; l < locals_; ++l) {
            if (resident[l]) {
                result.push_back(LocalId{l});
            }
        }
        return result;
    }
    std::optional<std::vector<Bits>> conflicts(const std::vector<LocalId>& residents) {
        auto count = residents.size();
        std::vector<int64_t> index(locals_, -1);
        for (size_t k = 0; k < count; ++k) {
            index[residents[k].value] = static_cast<int64_t>(k);
        }
        std::vector<Bits> result(count, Bits(count));
        for (size_t k = 0; k < count; ++k) {
            if (escaping_[residents[k].value] || parameters_[residents[k].value]) {
                for (size_t j = 0; j < count; ++j) {
                    result[k][j] = result[j][k] = true;
                }
            }
        }
        auto record = [&](const Bits& state) {
            std::vector<size_t> occupied;
            for (size_t k = 0; k < count; ++k) {
                if (state[residents[k].value]) {
                    occupied.push_back(k);
                }
            }
            if (!spend(occupied.size() * occupied.size() + count)) {
                return false;
            }
            for (auto a : occupied) {
                for (auto b : occupied) {
                    result[a][b] = true;
                }
            }
            return true;
        };
        for (auto b : order_) {
            Bits state = entry_state(b);
            if (!record(state)) {
                return std::nullopt;
            }
            for (const auto& in : function_.blocks[b].instructions) {
                Bits before = state;
                transfer(state, in);
                for (size_t l = 1; l < locals_; ++l) {
                    before[l] = before[l] || state[l];
                }
                if (!record(before)) {
                    return std::nullopt;
                }
            }
        }
        return result;
    }
};
template <class Program>
std::optional<std::vector<LocalId>>
coroutine_residents(const Program& module, const typename Program::Function& function) {
    CoroutineAnalysis<Program> analysis(module, function);
    if (!analysis.valid()) {
        return std::nullopt;
    }
    return analysis.residents();
}
}
#endif
