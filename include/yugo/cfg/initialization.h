#ifndef YUGO_CFG_INITIALIZATION_H
#define YUGO_CFG_INITIALIZATION_H
#include "yugo/cfg.h"
#include "yugo/cfg/availability.h"
#include "yugo/cfg/order.h"
#include <cstdint>
#include <deque>
#include <optional>

// An out slot is a direct record/tuple field, or the whole value for every other type.
// Lowering, initialization checking and runtimes must agree on this partition.
namespace yugo::cfg {
template <class Types, class TypeId> uint32_t out_fields(Types&& types, TypeId type) {
    auto kind = types[type].kind;
    using Kind = decltype(kind);
    if (kind != Kind::Record && kind != Kind::Tuple) {
        return 0;
    }
    const auto& record = types.record(type);
    if (record.union_layout || record.simd) {
        return 0;
    }
    return static_cast<uint32_t>(record.fields.size());
}
template <class TypeId> bool has_out_parameters(const Function<TypeId>& function) {
    for (const auto& parameter : function.parameters) {
        if (parameter.convention == Convention::Out) {
            return true;
        }
    }
    return false;
}
inline bool same_place(const Place& a, const Place& b) {
    if (!(a.base == b.base) || a.projections.size() != b.projections.size()) {
        return false;
    }
    for (size_t i = 0; i < a.projections.size(); ++i) {
        const auto &x = a.projections[i], &y = b.projections[i];
        if (x.kind != y.kind || x.field != y.field || x.index != y.index) {
            return false;
        }
    }
    return true;
}
inline bool calls(Op op) {
    return op == Op::Call || op == Op::IndirectCall || op == Op::DynamicCall ||
           op == Op::CallableConsume || op == Op::Raw;
}

// Reads require definite initialization; out arguments and immutable fields require no
// possible initialization. Success requires every slot initialized. Fallible commits
// must follow a success-tag test; failure cleanup ends initialized slots.
template <class Program> class InitializationChecker {
    using Function = typename Program::Function;
    const Program& module_;
    const Function& function_;
    Diagnostics& diagnostics_;
    bool source_;
    AvailabilityLimits limits_;
    bool valid_ = true;
    struct Out {
        uint32_t local = 0, first = 0, count = 1;
        bool fields = false;
    };
    std::vector<Out> outs_;
    std::vector<int32_t> out_of_;
    uint32_t slots_ = 0;

    void reject(SourceSpan span, std::string message) {
        valid_ = false;
        diagnostics_.error("E0901", span, "invalid control-flow graph: " + message);
    }
    void problem(SourceSpan span, std::string message, std::vector<Label> labels = {},
                 std::vector<std::string> notes = {}) {
        if (!source_) {
            reject(span, message);
            return;
        }
        valid_ = false;
        diagnostics_.emit({Severity::Error,
                           "E0847",
                           std::move(message),
                           span,
                           std::move(labels),
                           std::move(notes),
                           {}});
    }
    std::vector<uint32_t> successors(const Block& block) const {
        const auto& term = block.terminator;
        if (term.kind == TermKind::Jump) {
            return {term.first.value};
        }
        if (term.kind == TermKind::Branch || term.kind == TermKind::Suspend) {
            return {term.first.value, term.second.value};
        }
        return {};
    }
    template <class TypeId> bool result_enum(TypeId type) const {
        auto kind = module_.types[type].kind;
        if (kind != decltype(kind)::Enum) {
            return false;
        }
        const auto& enumeration = module_.types.enumeration(type);
        return enumeration.family == decltype(enumeration.family)::Result;
    }
    bool result_type(LocalId local) const {
        return result_enum(function_.locals[local.value].type);
    }
    std::optional<Convention> operand_convention(const Instruction& in, size_t i) const {
        if (in.op == Op::IndirectCall) {
            if (i == 0) {
                return std::nullopt;
            }
            auto signature = module_.types.function(function_.locals[in.operands[0].value].type);
            return i - 1 < signature.parameters.size()
                       ? std::optional<Convention>(signature.convention(i - 1))
                       : std::nullopt;
        }
        if (in.op == Op::Raw) {
            return raw_out(in.raw, i) ? std::optional<Convention>(Convention::Out) : std::nullopt;
        }
        const auto& callee = module_.functions[in.callee.value];
        return i < callee.parameters.size()
                   ? std::optional<Convention>(callee.parameters[i].convention)
                   : std::nullopt;
    }
    const Out* out_place(const Place& place, uint32_t& first, uint32_t& count, bool& exact) const {
        if (!place.base.is_local() || !place.base || place.base.value >= out_of_.size() ||
            out_of_[place.base.value] < 0) {
            return nullptr;
        }
        const auto& out = outs_[out_of_[place.base.value]];
        exact = true;
        first = out.first;
        count = out.count;
        if (!place.projections.empty()) {
            if (out.fields && place.projections[0].kind == ProjectionKind::Field &&
                place.projections[0].field < out.count) {
                first = out.first + place.projections[0].field;
                count = 1;
            }
            exact = out.fields && place.projections.size() == 1 &&
                    place.projections[0].kind == ProjectionKind::Field;
        }
        return &out;
    }
    std::string slot_name(uint32_t slot) const {
        for (const auto& out : outs_) {
            if (slot >= out.first && slot < out.first + out.count) {
                const auto& local = function_.locals[out.local];
                if (!out.fields) {
                    return local.name;
                }
                const auto& record = module_.types.record(local.type);
                return local.name + "." + record.fields[slot - out.first].name;
            }
        }
        return "?";
    }
    bool immutable_slot(uint32_t slot) const {
        for (const auto& out : outs_) {
            if (out.fields && slot >= out.first && slot < out.first + out.count) {
                const auto& record = module_.types.record(function_.locals[out.local].type);
                return !record.fields[slot - out.first].mutable_field;
            }
        }
        return false;
    }

  public:
    InitializationChecker(const Program& module, const Function& function, Diagnostics& diagnostics,
                          bool source, AvailabilityLimits limits = {})
        : module_(module), function_(function), diagnostics_(diagnostics), source_(source),
          limits_(limits) {}
    bool run();
};

template <class Program> bool InitializationChecker<Program>::run() {
    const auto& blocks = function_.blocks;
    size_t locals = function_.locals.size();
    out_of_.assign(locals, -1);
    for (size_t p = 0; p < function_.parameters.size() && p + 1 < locals; ++p) {
        if (function_.parameters[p].convention != Convention::Out) {
            continue;
        }
        Out out;
        out.local = static_cast<uint32_t>(p + 1);
        auto fields = out_fields(module_.types, function_.locals[p + 1].type);
        out.fields = fields > 0;
        out.count = fields ? fields : 1;
        out.first = slots_;
        slots_ += out.count;
        out_of_[p + 1] = static_cast<int32_t>(outs_.size());
        outs_.push_back(out);
    }
    bool any = !outs_.empty();
    for (size_t b = 1; b < blocks.size() && !any; ++b) {
        for (const auto& in : blocks[b].instructions) {
            any = any || in.op == Op::OutAddress || in.op == Op::OutCommit;
            if (in.initializing) {
                reject(in.span, "only a store into an out slot can be initializing");
                return false;
            }
        }
    }
    if (!any) {
        return true;
    }
    if (function_.coroutine && !outs_.empty()) {
        reject(function_.span, "a coroutine body cannot take out parameters");
        return false;
    }
    constexpr uint32_t none = UINT32_MAX;
    std::vector<uint32_t> def_block(locals, none), def_index(locals, none), defs(locals, 0),
        uses(locals, 0);
    for (uint32_t b = 1; b < blocks.size(); ++b) {
        const auto& instructions = blocks[b].instructions;
        for (uint32_t i = 0; i < instructions.size(); ++i) {
            const auto& in = instructions[i];
            if (in.result) {
                ++defs[in.result.value];
                def_block[in.result.value] = b;
                def_index[in.result.value] = i;
            }
            for (auto operand : in.operands) {
                ++uses[operand.value];
            }
        }
        if (blocks[b].terminator.value) {
            ++uses[blocks[b].terminator.value.value];
        }
    }
    auto defining = [&](LocalId local) -> const Instruction* {
        if (!local || defs[local.value] != 1 || def_block[local.value] == none) {
            return nullptr;
        }
        return &blocks[def_block[local.value]].instructions[def_index[local.value]];
    };
    for (uint32_t b = 1; b < blocks.size(); ++b) {
        const auto& instructions = blocks[b].instructions;
        for (uint32_t i = 0; i < instructions.size(); ++i) {
            const auto& in = instructions[i];
            if (calls(in.op)) {
                for (size_t o = 0; o < in.operands.size(); ++o) {
                    auto convention = operand_convention(in, o);
                    auto source = defining(in.operands[o]);
                    bool from_out = source && source->op == Op::OutAddress;
                    if ((convention == Convention::Out) != from_out) {
                        reject(in.span, from_out ? "out address passed to a non-out parameter"
                                                 : "out operand is not an out address");
                    }
                }
            }
            if (in.op == Op::OutAddress) {
                bool ok = in.result && uses[in.result.value] == 1 && defs[in.result.value] == 1 &&
                          in.place.base.is_local() && in.place.base;
                if (ok) {
                    uint32_t first, count;
                    bool exact;
                    auto base = in.place.base.local();
                    auto kind = module_.types[function_.locals[base.value].type].kind;
                    using Kind = decltype(kind);
                    if (out_place(in.place, first, count, exact)) {
                        ok = exact;
                    } else if (in.place.projections.empty()) {
                        ok = function_.locals[base.value].convention == Convention::Owned;
                    } else {
                        ok = in.place.projections.size() == 1 &&
                             in.place.projections[0].kind == ProjectionKind::Dereference &&
                             kind == Kind::Pointer;
                    }
                }
                bool used = false;
                for (uint32_t j = i + 1; ok && j < instructions.size() && !used; ++j) {
                    used =
                        calls(instructions[j].op) &&
                        std::find(instructions[j].operands.begin(), instructions[j].operands.end(),
                                  in.result) != instructions[j].operands.end();
                }
                if (!ok || !used) {
                    reject(in.span, "out address must name uninitialized storage for one call");
                }
            }
            if (in.op == Op::OutCommit) {
                const Instruction* call = nullptr;
                if (in.operands.empty()) {
                    call = i ? &instructions[i - 1] : nullptr;
                    if (call && (!calls(call->op) || (call->result && result_type(call->result)))) {
                        call = nullptr;
                    }
                } else if (in.operands.size() == 1 && result_type(in.operands[0])) {
                    call = defining(in.operands[0]);
                    if (call && !calls(call->op)) {
                        call = nullptr;
                    }
                }
                bool named = false;
                for (size_t o = 0; call && o < call->operands.size() && !named; ++o) {
                    auto source = defining(call->operands[o]);
                    named = source && source->op == Op::OutAddress &&
                            same_place(source->place, in.place);
                }
                if (!named) {
                    reject(in.span, "out commit must follow the call that filled its place");
                }
            }
        }
        if (!valid_ || diagnostics_.full()) {
            return false;
        }
    }
    std::vector<int32_t> tracked(locals, -1);
    std::vector<uint32_t> tracked_locals;
    auto track = [&](LocalId local) {
        if (local && tracked[local.value] < 0 && result_type(local)) {
            tracked[local.value] = static_cast<int32_t>(tracked_locals.size());
            tracked_locals.push_back(local.value);
        }
    };
    bool fallible_function = !outs_.empty() && result_enum(function_.result);
    for (uint32_t b = 1; b < blocks.size(); ++b) {
        for (const auto& in : blocks[b].instructions) {
            if (in.op == Op::OutCommit && !in.operands.empty()) {
                track(in.operands[0]);
            }
        }
        if (fallible_function && blocks[b].terminator.kind == TermKind::Return) {
            track(blocks[b].terminator.value);
        }
    }
    size_t facts = tracked_locals.size() * 2, fact_words = (facts + 63) / 64;
    using Bits = std::vector<uint64_t>;
    auto bit = [](Bits& bits, size_t at, size_t index, bool value) {
        auto mask = uint64_t{1} << (index % 64);
        auto& word = bits[at + index / 64];
        word = value ? word | mask : word & ~mask;
    };
    auto test = [](const Bits& bits, size_t at, size_t index) {
        return (bits[at + index / 64] >> (index % 64)) & 1;
    };
    auto edge_facts = [&](uint32_t b, Bits& first, Bits& second) {
        const auto& term = blocks[b].terminator;
        if (term.kind != TermKind::Branch || !term.value) {
            return;
        }
        auto condition = defining(term.value);
        if (!condition || condition->op != Op::Binary ||
            (condition->binary != Binary::Equal && condition->binary != Binary::NotEqual) ||
            condition->operands.size() != 2) {
            return;
        }
        const Instruction* tag = nullptr;
        const Instruction* value = nullptr;
        for (auto operand : condition->operands) {
            auto source = defining(operand);
            if (source && (source->op == Op::Tag || source->op == Op::PlaceTag)) {
                tag = source;
            } else if (source && source->op == Op::Constant) {
                value = source;
            }
        }
        if (!tag || !value || value->integer > 1) {
            return;
        }
        LocalId subject;
        if (tag->op == Op::Tag && tag->operands.size() == 1) {
            subject = tag->operands[0];
        } else if (tag->op == Op::PlaceTag && tag->place.base.is_local() &&
                   tag->place.projections.empty()) {
            subject = tag->place.base.local();
        }
        if (!subject || tracked[subject.value] < 0 || defs[subject.value] != 1) {
            return;
        }
        auto k = static_cast<size_t>(tracked[subject.value]);
        bool equal = condition->binary == Binary::Equal;
        bool first_ok = (value->integer == 0) == equal;
        bit(first, 0, 2 * k + (first_ok ? 0 : 1), true);
        bit(second, 0, 2 * k + (first_ok ? 1 : 0), true);
    };
    Bits known(blocks.size() * fact_words, ~uint64_t{0});
    std::vector<bool> reached(blocks.size(), false);
    if (fact_words) {
        std::fill(known.begin() + fact_words, known.begin() + 2 * fact_words, 0);
        std::deque<uint32_t> work{1};
        reached[1] = true;
        size_t budget = limits_.work;
        while (!work.empty()) {
            auto b = work.front();
            work.pop_front();
            Bits first(fact_words, 0), second(fact_words, 0);
            edge_facts(b, first, second);
            auto targets = successors(blocks[b]);
            for (size_t e = 0; e < targets.size(); ++e) {
                auto target = targets[e];
                if (budget < fact_words + 1) {
                    valid_ = false;
                    diagnostics_.error("E0900", function_.span,
                                       "initialization analysis exceeds its work budget");
                    return false;
                }
                budget -= fact_words + 1;
                bool changed = !reached[target];
                for (size_t w = 0; w < fact_words; ++w) {
                    auto incoming = known[b * fact_words + w] | (e ? second[w] : first[w]);
                    auto merged =
                        reached[target] ? known[target * fact_words + w] & incoming : incoming;
                    changed |= merged != known[target * fact_words + w];
                    known[target * fact_words + w] = merged;
                }
                reached[target] = true;
                if (changed) {
                    work.push_back(target);
                }
            }
        }
    }
    // Whether local r is known to be the Result case `which` (0 ok, 1 err) in block b: by
    // the tag tests on the way, else by the Variant that built it. (A test contradicting
    // the Variant marks a block that never runs; its facts still decide.)
    auto known_case = [&](uint32_t b, LocalId r, uint32_t which) {
        if (fact_words && tracked[r.value] >= 0 && reached[b]) {
            if (test(known, b * fact_words, 2 * tracked[r.value] + which)) {
                return true;
            }
            if (test(known, b * fact_words, 2 * tracked[r.value] + (1 - which))) {
                return false;
            }
        }
        auto source = defining(r);
        return source && source->op == Op::Variant && source->variant == which;
    };
    for (uint32_t b = 1; b < blocks.size(); ++b) {
        for (const auto& in : blocks[b].instructions) {
            if (in.op == Op::OutCommit && !in.operands.empty() &&
                !known_case(b, in.operands[0], 0)) {
                reject(in.span, "out commit where its call is not known to succeed");
            }
        }
        const auto& term = blocks[b].terminator;
        if (fallible_function && term.kind == TermKind::Return && !known_case(b, term.value, 0) &&
            !known_case(b, term.value, 1)) {
            reject(term.span, "return of a function with out parameters needs a known outcome");
        }
    }
    if (!valid_ || outs_.empty()) {
        return valid_;
    }
    size_t words = (slots_ + 63) / 64;
    if (slots_ > 4096 || (words && blocks.size() > limits_.words / words)) {
        valid_ = false;
        diagnostics_.error("E0900", function_.span,
                           "out initialization analysis exceeds its budget");
        return false;
    }
    Bits gen(blocks.size() * words, 0), kill(blocks.size() * words, 0);
    auto change = [&](std::vector<int8_t>& state, const Instruction& in) {
        uint32_t first, count;
        bool exact;
        auto set = [&](int8_t value) {
            for (uint32_t s = first; s < first + count; ++s) {
                state[s] = value;
            }
        };
        if ((in.op == Op::Store || in.op == Op::OutCommit) &&
            out_place(in.place, first, count, exact) && exact) {
            set(1);
        } else if (in.op == Op::Drop && in.drop_mode == DropMode::IfLive &&
                   out_place(in.place, first, count, exact) && exact) {
            set(-1);
        }
        if (in.result && in.result.value < out_of_.size() && out_of_[in.result.value] >= 0) {
            const auto& out = outs_[out_of_[in.result.value]];
            first = out.first;
            count = out.count;
            set(1);
        }
    };
    std::vector<int8_t> scratch(slots_, 0);
    for (uint32_t b = 1; b < blocks.size(); ++b) {
        std::fill(scratch.begin(), scratch.end(), 0);
        for (const auto& in : blocks[b].instructions) {
            change(scratch, in);
        }
        for (uint32_t s = 0; s < slots_; ++s) {
            if (scratch[s]) {
                bit(scratch[s] > 0 ? gen : kill, b * words, s, true);
            }
        }
    }
    Bits must(blocks.size() * words, ~uint64_t{0}), may(blocks.size() * words, 0);
    auto order = block_order(blocks.size(), [&](uint32_t b) { return successors(blocks[b]); });
    const auto& predecessors = order.predecessors;
    const auto& reachable = order.reachable;
    Bits in_must(words), in_may(words);
    auto incoming = [&](uint32_t b) {
        std::fill(in_must.begin(), in_must.end(), b == 1 ? 0 : ~uint64_t{0});
        std::fill(in_may.begin(), in_may.end(), 0);
        for (auto pred : predecessors[b]) {
            for (size_t w = 0; w < words; ++w) {
                in_must[w] &= must[pred * words + w];
                in_may[w] |= may[pred * words + w];
            }
        }
    };
    {
        BlockWorklist work(order);
        size_t budget = limits_.work;
        while (!work.empty()) {
            auto b = work.pop();
            auto cost = (words + 1) * (predecessors[b].size() + 1);
            if (cost > budget) {
                valid_ = false;
                diagnostics_.error("E0900", function_.span,
                                   "out initialization analysis exceeds its work budget");
                return false;
            }
            budget -= cost;
            incoming(b);
            bool changed = false;
            for (size_t w = 0; w < words; ++w) {
                auto at = b * words + w;
                auto must_end = (in_must[w] & ~kill[at]) | gen[at];
                auto may_end = (in_may[w] & ~kill[at]) | gen[at];
                changed |= must_end != must[at] || may_end != may[at];
                must[at] = must_end;
                may[at] = may_end;
            }
            if (changed) {
                for (auto target : successors(blocks[b])) {
                    work.push(target);
                }
            }
        }
    }
    std::vector<uint8_t> state(slots_, 0); // bit 0 may, bit 1 must
    auto declared = [&](const Out& out) {
        return Label{function_.locals[out.local].span, "out parameter declared here"};
    };
    for (uint32_t b = 1; b < blocks.size() && valid_; ++b) {
        if (!reachable[b]) {
            continue;
        }
        incoming(b);
        for (uint32_t s = 0; s < slots_; ++s) {
            state[s] =
                static_cast<uint8_t>((test(in_may, 0, s) ? 1 : 0) | (test(in_must, 0, s) ? 2 : 0));
        }
        auto require = [&](uint32_t first, uint32_t count, SourceSpan span, const Out& out) {
            for (uint32_t s = first; s < first + count; ++s) {
                if (!(state[s] & 2)) {
                    problem(span, "'" + slot_name(s) + "' is read before it is initialized",
                            {declared(out)}, {"initialize it on every path before this use"});
                    return;
                }
            }
        };
        auto whole = [&](LocalId local, SourceSpan span) {
            if (local && local.value < out_of_.size() && out_of_[local.value] >= 0) {
                const auto& out = outs_[out_of_[local.value]];
                require(out.first, out.count, span, out);
            }
        };
        for (const auto& in : blocks[b].instructions) {
            for (auto operand : in.operands) {
                whole(operand, in.span);
            }
            uint32_t first = 0, count = 0;
            bool exact = false;
            if (in.initializing && !out_place(in.place, first, count, exact)) {
                reject(in.span, "only a store into an out slot can be initializing");
            }
            if (auto out = out_place(in.place, first, count, exact)) {
                if (in.initializing && (in.op != Op::Store || !exact)) {
                    reject(in.span, "only a store into an out slot can be initializing");
                }
                switch (in.op) {
                case Op::Store:
                    if (in.initializing) {
                        for (uint32_t s = first; s < first + count; ++s) {
                            if (state[s] & 1) {
                                reject(in.span, "initializing store over a slot that may hold "
                                                "a value");
                                break;
                            }
                        }
                    }
                    if (!exact) {
                        require(first, count, in.span, *out);
                    } else {
                        for (uint32_t s = first; s < first + count; ++s) {
                            if ((state[s] & 1) && immutable_slot(s)) {
                                problem(in.span,
                                        "immutable field '" + slot_name(s) +
                                            "' may already be initialized",
                                        {declared(*out)});
                                break;
                            }
                        }
                    }
                    break;
                case Op::OutAddress:
                    for (uint32_t s = first; s < first + count; ++s) {
                        if (state[s] & 1) {
                            problem(in.span,
                                    "out storage '" + slot_name(s) + "' may already hold a value",
                                    {declared(*out)},
                                    {"an out argument needs storage that holds nothing"});
                            break;
                        }
                    }
                    break;
                case Op::OutCommit:
                    break;
                case Op::Drop:
                    if (in.drop_mode != DropMode::IfLive || !exact) {
                        problem(in.span, "an out parameter cannot be consumed or dropped",
                                {declared(*out)});
                    }
                    break;
                case Op::Move:
                    problem(in.span, "an out parameter cannot be consumed or dropped",
                            {declared(*out)});
                    break;
                case Op::Address: {
                    // A raw address (`&slot.f` in unsafe code) does not read the storage.
                    auto type = function_.locals[in.result.value].type;
                    if (module_.types[type].kind != decltype(module_.types[type].kind)::Pointer) {
                        require(first, count, in.span, *out);
                    }
                    break;
                }
                default:
                    require(first, count, in.span, *out);
                    break;
                }
            }
            if (!valid_ || diagnostics_.full()) {
                return false;
            }
            std::vector<int8_t> changes(slots_, 0);
            change(changes, in);
            for (uint32_t s = 0; s < slots_; ++s) {
                if (changes[s] > 0) {
                    state[s] = 3;
                } else if (changes[s] < 0) {
                    state[s] = 0;
                }
            }
        }
        const auto& term = blocks[b].terminator;
        whole(term.value, term.span);
        if (term.kind == TermKind::Return && (!fallible_function || known_case(b, term.value, 0))) {
            for (const auto& out : outs_) {
                std::vector<std::string> missing;
                for (uint32_t s = out.first; s < out.first + out.count; ++s) {
                    if (!(state[s] & 2)) {
                        missing.push_back("'" + slot_name(s) + "' may be uninitialized");
                    }
                }
                if (!missing.empty()) {
                    missing.push_back(fallible_function
                                          ? "initialize every field before returning .ok, or "
                                            "return .err"
                                          : "initialize every field before returning");
                    problem(term.span,
                            "'" + function_.locals[out.local].name +
                                "' is not fully initialized when this returns successfully",
                            {declared(out)}, std::move(missing));
                    break;
                }
            }
        }
    }
    return valid_;
}
}
#endif
