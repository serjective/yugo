#ifndef YUGO_CFG_AVAILABILITY_H
#define YUGO_CFG_AVAILABILITY_H
#include "yugo/cfg.h"
#include "yugo/cfg/order.h"
#include "yugo/cfg/raw.h"
#include "yugo/property_memo.h"
#include <bit>
#include <deque>
namespace yugo::cfg {
// is_resource must answer needs_drop(type) || !copyable(type); a fixed type graph
// permits callers to reuse those answers without repeating its recursive walks.
template <class Program, class ResourceQuery>
std::vector<LocalId>
consumed_operands(const Program& module, const typename Program::Function& function,
                  const Instruction& instruction, const ResourceQuery& is_resource) {
    std::vector<LocalId> result;
    for (size_t i = 0; i < instruction.operands.size(); ++i) {
        auto local = instruction.operands[i];
        auto type = function.locals[local.value].type;
        // Validated C variadic tails are owned values without fixed parameter entries.
        bool owned =
            (instruction.op == Op::Raw && raw_consumes(instruction.raw, i)) ||
            instruction.op == Op::Store || instruction.op == Op::GlobalInit ||
            instruction.op == Op::Construct || instruction.op == Op::Variant ||
            instruction.op == Op::ExtractPayload || instruction.op == Op::Unpack ||
            instruction.op == Op::SpanSplit || instruction.op == Op::SpanReadOnly ||
            instruction.op == Op::DynamicBorrow || instruction.op == Op::DynamicErase ||
            instruction.op == Op::DynamicUpcast || instruction.op == Op::CoroutineYield ||
            instruction.op == Op::CoroutineRequest || instruction.op == Op::CoroutinePoll ||
            (instruction.op == Op::StorageAppend && i == 1) ||
            ((instruction.op == Op::ThreadSpawn || instruction.op == Op::GpuSubmit) && i == 1) ||
            instruction.op == Op::ThreadJoin || instruction.op == Op::OwnerExtract ||
            ((instruction.op == Op::OwnerAllocate || instruction.op == Op::OwnerShare ||
              instruction.op == Op::OwnerTakeUnique) &&
             i == 0) ||
            (instruction.op == Op::IndirectCall && i > 0 &&
             module.types.function(function.locals[instruction.operands[0].value].type)
                     .convention(i - 1) == Convention::Owned) ||
            ((instruction.op == Op::Call || instruction.op == Op::DynamicCall ||
              instruction.op == Op::CallableConsume) &&
             (i >= module.functions[instruction.callee.value].parameters.size() ||
              module.functions[instruction.callee.value].parameters[i].convention ==
                  Convention::Owned));
        if (owned && is_resource(type)) {
            result.push_back(local);
        }
    }
    return result;
}
template <class Program>
std::vector<LocalId> consumed_operands(const Program& module,
                                       const typename Program::Function& function,
                                       const Instruction& instruction) {
    return consumed_operands(module, function, instruction, [&](auto type) {
        return module.types.needs_drop(type) || !module.types.copyable(type);
    });
}
// Bounds of the initialization dataflow: bitset words per block summed over blocks, and
// work units (words per predecessor visit). Exhaustion is E0900.
struct AvailabilityLimits {
    size_t words = size_t{1} << 20;
    size_t work = 64000000;
};
template <class Program> class AvailabilityChecker {
    const Program& module_;
    AvailabilityLimits limits_;
    Diagnostics& diagnostics_;
    const typename Program::Function* function_;
    std::vector<LocalId> symbolic_inputs_;
    bool valid_ = true;
    void reject(SourceSpan span, std::string message) {
        valid_ = false;
        diagnostics_.error("E0901", span, "invalid control-flow graph: " + message);
    }
    std::vector<uint32_t> successors(const Block& block) {
        const auto& term = block.terminator;
        if (term.kind == TermKind::Jump) {
            return {term.first.value};
        }
        if (term.kind == TermKind::Branch || term.kind == TermKind::Suspend) {
            return {term.first.value, term.second.value};
        }
        return {};
    }
    // Must-live rejects reads after moves; may-live detects lost ownership. Both checks
    // are mandatory. Block-local temporaries need global dataflow only when they may
    // leave their block live and cleanup or single initialization depends on it.
    void initialization() {
        size_t blocks = function_->blocks.size(), locals = function_->locals.size();
        // This run reads a fixed CFG and type properties. Cache complete top-level
        // queries; depth and cycle handling stay local to each recursive walk. Semantic
        // queries may lazily expand types, but do not change these properties during
        // initialization. Discard all facts before the next run:
        // embedding clients and later compiler passes may change the type graph.
        PropertyMemo drop_facts, resource_facts;
        auto needs_drop = [&](auto type) {
            if (auto* found = drop_facts.find(type.value)) {
                return found->second;
            }
            auto result = module_.types.needs_drop(type);
            drop_facts[type.value] = result;
            return result;
        };
        auto is_resource = [&](auto type) {
            if (auto* found = resource_facts.find(type.value)) {
                return found->second;
            }
            bool result = needs_drop(type) || !module_.types.copyable(type);
            resource_facts[type.value] = result;
            return result;
        };
        auto consumed_operands = [&](const Instruction& in) {
            return cfg::consumed_operands(module_, *function_, in, is_resource);
        };
        auto order =
            block_order(blocks, [&](uint32_t b) { return successors(function_->blocks[b]); });
        const auto& reachable = order.reachable;
        const auto& predecessors = order.predecessors;
        constexpr uint8_t may_live = 1, must_live = 2, live = may_live | must_live;
        std::vector<uint8_t> entry(locals, 0);
        std::vector<bool> needs_cleanup(locals, false);
        for (size_t l = 1; l < locals; ++l) {
            const auto& local = function_->locals[l];
            entry[l] = local.parameter ? live : 0;
            needs_cleanup[l] = local.convention == Convention::Owned && needs_drop(local.type);
        }
        for (auto input : symbolic_inputs_) {
            entry[input.value] = live;
        }
        constexpr uint32_t unused = 0, several = UINT32_MAX;
        std::vector<uint32_t> home(locals, unused), seen(locals, unused);
        std::vector<std::vector<uint32_t>> uses(blocks);
        auto use = [&](uint32_t b, LocalId id) {
            auto l = id.value;
            if (seen[l] != b) {
                seen[l] = b;
                uses[b].push_back(l);
            }
            home[l] = home[l] == unused || home[l] == b ? b : several;
        };
        for (uint32_t b = 1; b < blocks; ++b) {
            if (!reachable[b]) {
                continue;
            }
            for (const auto& in : function_->blocks[b].instructions) {
                for (auto operand : in.operands) {
                    use(b, operand);
                }
                if (in.result) {
                    use(b, in.result);
                }
                for (auto output : in.outputs) {
                    use(b, output);
                }
                if (in.place.base.is_local()) {
                    use(b, in.place.base.local());
                }
                for (auto projection : in.place.projections) {
                    if (projection.kind == ProjectionKind::Index ||
                        projection.kind == ProjectionKind::SpanIndex) {
                        use(b, projection.index);
                    }
                }
            }
            if (function_->blocks[b].terminator.value) {
                use(b, function_->blocks[b].terminator.value);
            }
        }
        std::vector<bool> out_filled(locals, false);
        for (uint32_t b = 1; b < blocks; ++b) {
            for (const auto& in : function_->blocks[b].instructions) {
                if (in.op == Op::OutCommit && in.place.base.is_local() &&
                    in.place.projections.empty()) {
                    out_filled[in.place.base.value] = true;
                }
            }
        }
        // Out parameters stay available as a whole; slot initialization is checked separately.
        auto out_parameter = [&](const Place& place) {
            return place.base.is_local() &&
                   function_->locals[place.base.value].convention == Convention::Out;
        };
        auto defines = [&](const Instruction& in) {
            return (in.op == Op::Store || in.op == Op::OutCommit) && in.place.base.is_local() &&
                   in.place.projections.empty();
        };
        auto transfer = [&](std::vector<uint8_t>& state, const Instruction& in) {
            for (auto consumed : consumed_operands(in)) {
                state[consumed.value] = 0;
            }
            if ((in.op == Op::Move || in.op == Op::Drop) && !out_parameter(in.place)) {
                state[in.place.base.value] = 0;
            }
            if (in.result) {
                state[in.result.value] = live;
            }
            for (auto output : in.outputs) {
                state[output.value] = live;
            }
            if (defines(in)) {
                state[in.place.base.value] = live;
            }
        };
        constexpr uint32_t local_only = UINT32_MAX;
        std::vector<uint32_t> dense(locals, local_only);
        std::vector<uint32_t> dense_locals;
        auto promote = [&](size_t l) {
            if (dense[l] == local_only) {
                dense[l] = static_cast<uint32_t>(dense_locals.size());
                dense_locals.push_back(static_cast<uint32_t>(l));
            }
        };
        for (size_t l = 1; l < locals; ++l) {
            if (entry[l] || home[l] == several) {
                promote(l);
            }
        }
        std::vector<uint8_t> state(locals, 0);
        for (uint32_t b = 1; b < blocks; ++b) {
            if (!reachable[b]) {
                continue;
            }
            for (auto l : uses[b]) {
                state[l] = 0;
            }
            for (const auto& in : function_->blocks[b].instructions) {
                transfer(state, in);
            }
            for (auto l : uses[b]) {
                if (dense[l] == local_only && (state[l] & may_live) &&
                    (needs_cleanup[l] || function_->locals[l].single_initialization)) {
                    promote(l);
                }
            }
        }
        size_t words = (dense_locals.size() + 63) / 64;
        if (words && blocks > limits_.words / words) {
            valid_ = false;
            diagnostics_.error("E0900", function_->span,
                               "initialization analysis exceeds its budget");
            return;
        }
        using Bits = std::vector<uint64_t>;
        auto bit = [](Bits& bits, size_t at, uint32_t index, bool value) {
            auto mask = uint64_t{1} << (index % 64);
            auto& word = bits[at + index / 64];
            word = value ? word | mask : word & ~mask;
        };
        auto test = [](const Bits& bits, size_t at, uint32_t index) {
            return (bits[at + index / 64] >> (index % 64)) & 1;
        };
        Bits gen(blocks * words, 0), kill(blocks * words, 0);
        for (uint32_t b = 1; b < blocks; ++b) {
            if (!reachable[b]) {
                continue;
            }
            // The last change in the block decides: 1 live, 2 dead.
            for (auto l : uses[b]) {
                state[l] = 0;
            }
            for (const auto& in : function_->blocks[b].instructions) {
                std::vector<uint8_t>& changes = state;
                for (auto consumed : consumed_operands(in)) {
                    changes[consumed.value] = 2;
                }
                if ((in.op == Op::Move || in.op == Op::Drop) && !out_parameter(in.place)) {
                    changes[in.place.base.value] = 2;
                }
                if (in.result) {
                    changes[in.result.value] = 1;
                }
                for (auto output : in.outputs) {
                    changes[output.value] = 1;
                }
                if (defines(in)) {
                    changes[in.place.base.value] = 1;
                }
            }
            for (auto l : uses[b]) {
                if (dense[l] != local_only && state[l]) {
                    bit(state[l] == 1 ? gen : kill, b * words, dense[l], true);
                }
            }
        }
        Bits must_bits(blocks * words, ~uint64_t{0}), may_bits(blocks * words, 0);
        Bits entry_must(words, 0), entry_may(words, 0);
        for (uint32_t d = 0; d < dense_locals.size(); ++d) {
            if (entry[dense_locals[d]]) {
                bit(entry_must, 0, d, true);
                bit(entry_may, 0, d, true);
            }
        }
        Bits in_must(words), in_may(words);
        auto incoming = [&](uint32_t b) {
            if (b == 1) {
                in_must = entry_must;
                in_may = entry_may;
            } else {
                std::fill(in_must.begin(), in_must.end(), ~uint64_t{0});
                std::fill(in_may.begin(), in_may.end(), 0);
            }
            for (auto pred : predecessors[b]) {
                for (size_t w = 0; w < words; ++w) {
                    in_must[w] &= must_bits[pred * words + w];
                    in_may[w] |= may_bits[pred * words + w];
                }
            }
        };
        BlockWorklist work(order);
        size_t budget = limits_.work;
        while (!work.empty()) {
            auto b = work.pop();
            auto cost = (words + 1) * (predecessors[b].size() + 1);
            if (cost > budget) {
                valid_ = false;
                diagnostics_.error("E0900", function_->span,
                                   "ownership dataflow exceeds its work budget");
                return;
            }
            budget -= cost;
            incoming(b);
            bool changed = false;
            for (size_t w = 0; w < words; ++w) {
                auto at = b * words + w;
                auto must = (in_must[w] & ~kill[at]) | gen[at];
                auto may = (in_may[w] & ~kill[at]) | gen[at];
                changed |= must != must_bits[at] || may != may_bits[at];
                must_bits[at] = must;
                may_bits[at] = may;
            }
            if (changed) {
                for (auto target : successors(function_->blocks[b])) {
                    work.push(target);
                }
            }
        }
        Bits cleanup(words, 0);
        for (uint32_t d = 0; d < dense_locals.size(); ++d) {
            if (needs_cleanup[dense_locals[d]]) {
                bit(cleanup, 0, d, true);
            }
        }
        for (uint32_t b = 1; b < blocks; ++b) {
            if (!reachable[b]) {
                continue;
            }
            incoming(b);
            for (auto l : uses[b]) {
                seen[l] = b;
                state[l] = dense[l] == local_only
                               ? 0
                               : static_cast<uint8_t>((test(in_may, 0, dense[l]) ? may_live : 0) |
                                                      (test(in_must, 0, dense[l]) ? must_live : 0));
            }
            auto read = [&](LocalId id, SourceSpan span) {
                if (!(state[id.value] & must_live)) {
                    const auto& local = function_->locals[id.value];
                    if (local.name.empty()) {
                        reject(span,
                               "local %" + std::to_string(id.value) + " may be uninitialized");
                    } else if (out_filled[id.value]) {
                        valid_ = false;
                        diagnostics_.emit(
                            {Severity::Error,
                             "E0847",
                             "'" + local.name + "' may not have been filled by its out call",
                             span,
                             {{local.span, "binding is declared here"}},
                             {"a fallible call fills its out argument where its success is "
                              "matched: '?', a 'switch' on the call, 'if case .ok(_) =' or "
                              "'guard case .ok(_) ='"},
                             {}});
                    } else {
                        valid_ = false;
                        diagnostics_.emit(
                            {Severity::Error,
                             "E0221",
                             "'" + local.name + "' is not available on every path",
                             span,
                             {{local.span, "binding is declared here"}},
                             {"a previous consume or drop may have ended its lifetime",
                              "initialize mutable storage again before using it"},
                             {}});
                    }
                }
            };
            for (const auto& in : function_->blocks[b].instructions) {
                for (auto operand : in.operands) {
                    read(operand, in.span);
                }
                if (in.op == Op::Load || in.op == Op::Move || in.op == Op::Address ||
                    in.op == Op::PlaceTag || in.op == Op::SpanCount || in.op == Op::SpanReborrow ||
                    in.op == Op::CoroutinePoll ||
                    (in.op == Op::Drop && in.drop_mode == DropMode::RequireLive) ||
                    (in.op == Op::Store && !in.place.projections.empty()) ||
                    (in.op == Op::OutAddress && !in.place.projections.empty() &&
                     !out_parameter(in.place))) {
                    if (in.place.base.is_local()) {
                        read(in.place.base.local(), in.span);
                    }
                }
                // An out argument naming a whole local needs it to hold nothing.
                if ((in.op == Op::OutAddress || in.op == Op::OutCommit) &&
                    in.place.base.is_local() && in.place.projections.empty() &&
                    !out_parameter(in.place) && (state[in.place.base.value] & may_live)) {
                    const auto& local = function_->locals[in.place.base.value];
                    if (in.op == Op::OutCommit || local.name.empty()) {
                        reject(in.span, "out storage may already hold a value");
                    } else {
                        valid_ = false;
                        diagnostics_.emit(
                            {Severity::Error,
                             "E0847",
                             "out storage '" + local.name + "' may already hold a value",
                             in.span,
                             {{local.span, "binding is declared here"}},
                             {"an out argument needs storage that holds nothing: declare it "
                              "without a value, consume it first, or pass '&" +
                              local.name + "' to an inout parameter"},
                             {}});
                    }
                    return;
                }
                for (auto projection : in.place.projections) {
                    if (projection.kind == ProjectionKind::Index ||
                        projection.kind == ProjectionKind::SpanIndex) {
                        read(projection.index, in.span);
                    }
                }
                if (!valid_) {
                    return;
                }
                if (in.op == Op::Store && in.place.base.is_local() &&
                    in.place.projections.empty() &&
                    function_->locals[in.place.base.value].single_initialization &&
                    (state[in.place.base.value] & may_live)) {
                    valid_ = false;
                    const auto& name = function_->locals[in.place.base.value].name;
                    diagnostics_.error("E0355", in.span,
                                       name.find('.') != std::string::npos
                                           ? "immutable builder field may already be initialized"
                                           : "'" + name +
                                                 "' is a 'let' and may already be initialized");
                    return;
                }
                for (auto consumed : consumed_operands(in)) {
                    if (!(state[consumed.value] & must_live)) {
                        reject(in.span, "ownership operand is unavailable or transferred twice");
                    }
                    if (function_->locals[consumed.value].convention != Convention::Owned) {
                        reject(in.span, "ownership transfer consumes a borrowed parameter");
                    }
                    if (in.op == Op::Store && consumed == in.place.base) {
                        reject(in.span, "store cannot consume its own destination");
                    }
                    state[consumed.value] = 0;
                }
                if (in.op == Op::Move || in.op == Op::Drop) {
                    state[in.place.base.value] = 0;
                }
                if (in.result && needs_cleanup[in.result.value] &&
                    (state[in.result.value] & may_live)) {
                    reject(in.span, "instruction overwrites a live owner without cleanup");
                }
                transfer(state, in);
                if (diagnostics_.full()) {
                    return;
                }
            }
            auto term = function_->blocks[b].terminator;
            if (term.value) {
                read(term.value, term.span);
            }
            if (term.kind == TermKind::Return || term.kind == TermKind::Cancel) {
                bool leaked = false;
                for (auto l : uses[b]) {
                    leaked |= needs_cleanup[l] && (state[l] & may_live) && l != term.value.value;
                }
                for (size_t w = 0; w < words && !leaked; ++w) {
                    auto owners = may_bits[b * words + w] & cleanup[w];
                    while (owners && !leaked) {
                        auto d = static_cast<uint32_t>(w * 64 + std::countr_zero(owners));
                        owners &= owners - 1;
                        auto l = dense_locals[d];
                        leaked = l != term.value.value && seen[l] != b;
                    }
                }
                if (leaked) {
                    reject(term.span, term.kind == TermKind::Return
                                          ? "return leaves a live owner without cleanup"
                                          : "cancellation leaves a live owner without cleanup");
                }
                if (term.value &&
                    function_->locals[term.value.value].convention != Convention::Owned &&
                    is_resource(function_->result)) {
                    reject(term.span, "return transfers ownership of a borrowed parameter");
                }
            }
        }
    }

  public:
    AvailabilityChecker(const Program& module, const typename Program::Function& function,
                        Diagnostics& diagnostics, std::vector<LocalId> symbolic_inputs = {},
                        AvailabilityLimits limits = {})
        : module_(module), limits_(limits), diagnostics_(diagnostics), function_(&function),
          symbolic_inputs_(std::move(symbolic_inputs)) {}
    bool run() {
        initialization();
        return valid_;
    }
};
}
#endif
