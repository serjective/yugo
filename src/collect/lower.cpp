#include "analysis.h"
#include "borrow_types.h"
#include "collect.h"
#include "yugo/cfg/availability.h"
#include "yugo/cfg/initialization.h"
#include "yugo/cfg/lanes.h"
#include "yugo/cfg/loans.h"
#include "yugo/cfg/raw.h"
#include "yugo/cfg/scalar.h"
#include "yugo/cfg/tail.h"
#include "yugo/cfg/x86_asm.h"
#include "yugo/frontend.h"
#include "yugo/threads.h"
#include <algorithm>
#include <cassert>

namespace yugo {
namespace {
template <class Context> class Lowerer {
    using Program = typename Context::Program;
    using TypeId = typename Program::TypeId;
    using Function = typename Program::Function;
    Compilation& c_;
    const sem::Function& semantic_;
    Function& function_;
    Context& context_;
    Program& program_;
    static TypeId builtin(mir::Builtin type) {
        return TypeId{static_cast<uint32_t>(type)};
    }
    mir::LocalId c_variadic_operand(NodeId value) {
        auto operand = expression(value);
        auto input = function_.locals[operand.value].type;
        auto output = input;
        auto kind = program_.types[input].kind;
        if (kind == Program::TypeKind::Bool ||
            (kind == Program::TypeKind::Integer && program_.types.numeric(input).bits < 32)) {
            output = builtin(mir::Builtin::I32);
        } else if (input == builtin(mir::Builtin::F32)) {
            output = builtin(mir::Builtin::F64);
        }
        if (output != input) {
            mir::Instruction promotion;
            promotion.op = mir::Op::Cast;
            promotion.span = node(value).span;
            promotion.operands = {operand};
            promotion.result = temporary(output, promotion.span);
            return emit(std::move(promotion));
        }
        return operand;
    }
    mir::BlockId current_;
    struct Loop {
        mir::BlockId stop, next;
        size_t scope_depth;
        NodeId syntax;
    };
    std::vector<Loop> loops_;
    struct Cleanup {
        mir::LocalId local;
        NodeId deferred;
        Cleanup(mir::LocalId value) : local(value) {}
        Cleanup(NodeId value) : deferred(value) {}
    };
    std::vector<std::vector<Cleanup>> scopes_;
    std::vector<std::pair<size_t, NodeId>> exchanges_;
    std::vector<mir::ScopeId> scope_levels_;
    std::vector<mir::LocalId> temporaries_;
    struct PendingOut {
        mir::LocalId result;
        std::vector<mir::Place> places;
    };
    std::vector<mir::Place> out_places_;
    std::unordered_map<uint32_t, PendingOut> pending_out_;
    NodeId out_matched_;
    NodeId tail_call_;
    std::optional<mir::Instruction> tail_instruction_;
    // Borrowed computed values of the current statement, held in named hidden
    // locals (so their lifetime end is always visible) among temporaries_.
    std::vector<mir::LocalId> hidden_;
    uint32_t hidden_count_ = 0;
    // A symbolic row occupies one parameter local. Instantiation expands it into handler
    // slots and shifts every later local by the change in row width.
    uint32_t row_placeholder_ = 0, row_local_ = 0;
    std::vector<sem::ConcreteEvidence> row_slots_;
    mir::LocalId local(uint32_t semantic) const {
        if (!row_local_ || semantic < row_local_) {
            return mir::LocalId{semantic};
        }
        assert(semantic != row_local_ && "an effect variable's placeholder is never lowered");
        return mir::LocalId{static_cast<uint32_t>(semantic + row_slots_.size() - 1)};
    }
    std::unordered_map<uint32_t, mir::LocalId> prepared_;
    mir::ScopeId scope_;
    uint32_t statement_ = 0, statements_ = 0;

    const Node& node(NodeId id) const {
        return c_.ast[id];
    }
    const sem::NodeInfo& info(NodeId id) const {
        return c_.semantics.info[id.value];
    }
    TypeId type(NodeId id) const {
        return context_.type(info(id).type);
    }
    // Validate concrete instruction shapes before MIR: LLVM may abort on invalid operands.
    void architecture_instruction(const mir::Instruction& instruction, SourceSpan span) {
        auto architecture = c_.module.target.architecture;
        mir::TypeId t{instruction.element_type.value}, u{instruction.target_type.value};
        auto name = std::string(cfg::raw_contract(instruction.raw).name);
        bool x86 = cfg::raw_x86(instruction.raw);
        auto required = x86 ? Architecture::X86_64 : Architecture::Arm64;
        auto arch_name = std::string(architecture_info(required).name);
        if (architecture != required) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0833",
                                 "'" + name + "' is a " + arch_name +
                                     " instruction; this build targets " +
                                     std::string(architecture_info(architecture).name),
                                 span,
                                 {},
                                 {"select this code with `const if target.is_" + arch_name +
                                  "` or an architecture-tagged source file"},
                                 {}});
        } else if (auto problem =
                       x86 ? mir::x86_operation_problem(c_.module.types, instruction.raw, t)
                           : mir::arm64_operation_problem(c_.module.types, instruction.raw, t, u);
                   !problem.empty()) {
            c_.diagnostics.error("E0250", span, problem);
        } else if (auto feature = cfg::raw_cpu_feature(instruction.raw);
                   feature &&
                   !(c_.module.target.cpu_features | semantic_.cpu_features).contains(*feature)) {
            auto spelling = std::string(cpu_feature_info(*feature).name);
            c_.diagnostics.emit({Severity::Error,
                                 "E0831",
                                 "'" + name + "' needs the CPU feature ." + spelling +
                                     ", which this function does not enable",
                                 span,
                                 {},
                                 {"add @target_features(." + spelling + ") to the function"},
                                 {}});
        }
    }
    void asm_register_budget(const cfg::AsmBlock& block,
                             const std::vector<AsmRegisterClass>& classes, SourceSpan span,
                             cfg::AsmRegisterDemand limit) {
        auto demand = cfg::asm_register_demand(block, classes);
        auto report = [&](unsigned used, unsigned limit, std::string_view kind) {
            if (used > limit) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0820",
                     "this assembly holds " + std::to_string(used) + " " + std::string(kind) +
                         " registers at once; at most " + std::to_string(limit) + " are available",
                     span,
                     {},
                     {"each register operand and each clobber holds one register for the whole "
                      "block"},
                     {}});
            }
        };
        report(demand.general, limit.general, "general");
        report(demand.vector, limit.vector, "vector");
    }
    mir::LocalId gpu_native_value(NodeId id) {
        auto found = c_.semantics.gpu_native_blocks.find(id.value);
        if (found == c_.semantics.gpu_native_blocks.end()) {
            return {};
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::GpuNative;
        instruction.span = node(id).span;
        for (auto child : c_.ast.children(id)) {
            bool input = c_.atoms.get(node(child).label) == "in";
            auto value = input ? node(child).operand() : id;
            if constexpr (!Context::symbolic) {
                auto scalar = type(value);
                if (scalar != builtin(mir::Builtin::I32) && scalar != builtin(mir::Builtin::U32) &&
                    scalar != builtin(mir::Builtin::F32)) {
                    error_at(node(child).span, "E0616",
                             "a GPU operand must specialize to i32, u32 or f32");
                    return {};
                }
            }
            if (input) {
                instruction.operands.push_back(expression(value));
            }
        }
        instruction.result = temporary(type(id), instruction.span);
        instruction.integer = function_.gpu_native_blocks.size();
        function_.gpu_native_blocks.push_back(found->second);
        c_.module.device_operations = true;
        return emit(std::move(instruction));
    }
    mir::LocalId asm_value(NodeId id) {
        const auto syntax = node(id);
        auto found = c_.semantics.asm_blocks.find(id.value);
        if (found == c_.semantics.asm_blocks.end()) {
            return {};
        }
        auto block = found->second;
        mir::Instruction instruction;
        instruction.op = mir::Op::Asm;
        instruction.span = syntax.span;
        std::vector<NodeId> operands;
        for (auto child : c_.ast.children(id)) {
            if (node(child).kind == NodeKind::AsmOperand) {
                operands.push_back(child);
            }
        }
        std::vector<TypeId> outputs;
        std::vector<size_t> user_outputs;
        std::vector<std::pair<mir::Place, size_t>> writebacks;
        std::vector<AsmRegisterClass> classes;
        std::vector<bool> wide_operands;
        auto architecture = c_.module.target.architecture;
        auto features = c_.module.target.cpu_features | semantic_.cpu_features;
        if (block.uses_ymm && !features.contains(CpuFeature::Avx)) {
            error_at(
                syntax.span, "E0831",
                "YMM assembly requires AVX; enable @target_features(.avx) or --cpu-features=+avx");
        }
        // A structured block lowers from its source table; a template from its operand nodes.
        const std::vector<sem::Module::AsmSource>* sources = nullptr;
        if (auto listed = c_.semantics.asm_sources.find(id.value);
            listed != c_.semantics.asm_sources.end()) {
            sources = &listed->second;
        }
        for (size_t i = 0; i < (sources ? block.operands.size() : operands.size()); ++i) {
            struct {
                SourceSpan span;
            } operand{sources ? syntax.span : node(operands[i]).span};
            auto written = sources ? NodeId{} : node(operands[i]).operand();
            TypeId value;
            switch (block.operands[i].direction) {
            case cfg::AsmDirection::Scratch:
                classes.push_back(block.operands[i].scratch);
                wide_operands.push_back(block.operands[i].wide);
                continue;
            case cfg::AsmDirection::In: {
                auto source = sources ? (*sources)[i].value : written;
                if (c_.semantics.types[info(source).type].kind == sem::TypeKind::Span) {
                    // A span is borrowed for the block, as `inout span[..]` borrows it for a
                    // call: the caller keeps it, and the borrow checker sees the access.
                    mir::Instruction reborrow;
                    reborrow.op = mir::Op::SpanReborrow;
                    reborrow.span = node(source).span;
                    reborrow.place = place(source);
                    reborrow.result = temporary(type(source), node(source).span);
                    instruction.operands.push_back(emit(std::move(reborrow)));
                } else {
                    instruction.operands.push_back(expression(source));
                }
                value = function_.locals[instruction.operands.back().value].type;
                break;
            }
            case cfg::AsmDirection::Sym:
                instruction.operands.push_back(expression(written));
                break;
            case cfg::AsmDirection::InOut: {
                if (sources) {
                    // An initialised register: the value it ends with is dropped.
                    instruction.operands.push_back(expression((*sources)[i].value));
                    value = function_.locals[instruction.operands.back().value].type;
                    outputs.push_back(value);
                    break;
                }
                auto target = place(node(written).operand());
                instruction.operands.push_back(load(target, operand.span));
                value = type(operands[i]);
                writebacks.push_back({std::move(target), outputs.size()});
                outputs.push_back(value);
                break;
            }
            case cfg::AsmDirection::Out:
            case cfg::AsmDirection::LateOut:
                value = sources ? context_.type((*sources)[i].type) : type(operands[i]);
                user_outputs.push_back(outputs.size());
                outputs.push_back(value);
                break;
            }
            classes.push_back(AsmRegisterClass::None);
            wide_operands.push_back(false);
            if constexpr (std::is_same_v<Program, mir::Module>) {
                if (block.operands[i].direction == cfg::AsmDirection::Sym) {
                    continue;
                }
                auto kind = mir::asm_operand_class(program_.types, mir::TypeId{value.value},
                                                   architecture, features);
                classes.back() = kind;
                if (cfg::asm_writes(block.operands[i].direction) &&
                    mir::TypeId{value.value} == mir::builtin(mir::Builtin::Bool)) {
                    error_at(operand.span, "E0822",
                             "assembly cannot write a Bool: it is an input only, passed as 0 or 1");
                }
                if (cfg::asm_writes(block.operands[i].direction) &&
                    program_.types[value].kind == mir::TypeKind::Span) {
                    error_at(operand.span, "E0822",
                             "a span is an input only: assembly reads the address of its first "
                             "element and cannot replace the span");
                }
                wide_operands.back() = kind == AsmRegisterClass::Vector &&
                                       program_.types.layout(value, c_.module.target)->size == 32;
                auto reg = block.operands[i].reg;
                if (kind == AsmRegisterClass::None) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0822",
                         "an asm operand of type '" + program_.types[value].name +
                             "' fits no register",
                         operand.span,
                         {},
                         {"general registers hold 8- to 64-bit integers and raw pointers; vector "
                          "registers hold f16, f32, f64 and 8- or 16-byte simd.Vector values; "
                          "32-byte vectors require x86-64 with @target_features(.avx) or "
                          "--cpu-features=+avx"},
                         {}});
                } else if (reg.kind != AsmRegisterClass::None && reg.kind != kind) {
                    error_at(operand.span, "E0822",
                             "register " + asm_register_name(reg, c_.module.target.architecture) +
                                 " cannot hold this " +
                                 (kind == AsmRegisterClass::General ? "general" : "vector") +
                                 " operand of type '" + program_.types[value].name + "'");
                }
            }
        }
        if constexpr (std::is_same_v<Program, mir::Module>) {
            if (auto limit = cfg::asm_block_limit(architecture, block)) {
                asm_register_budget(block, classes, syntax.span, *limit);
            }
            for (const auto& segment : block.segments) {
                if (segment.operand == cfg::asm_no_operand || !segment.modifier) {
                    continue;
                }
                auto kind = classes[segment.operand];
                bool general =
                    std::string_view(is_x86(c_.module.target.architecture) ? "bwdq" : "wx")
                        .find(segment.modifier) != std::string_view::npos;
                if (kind != AsmRegisterClass::None &&
                    general != (kind == AsmRegisterClass::General)) {
                    error_at(cfg::asm_source_span(block, segment.offset, segment.offset + 1),
                             "E0821",
                             std::string("modifier '") + segment.modifier + "' does not fit a " +
                                 (kind == AsmRegisterClass::General ? "general" : "vector") +
                                 " register");
                }
                if (is_x86(architecture) && kind == AsmRegisterClass::Vector &&
                    (segment.modifier == 'x' || segment.modifier == 'y') &&
                    !(sources && segment.modifier == 'x') &&
                    segment.modifier != (wide_operands[segment.operand] ? 'y' : 'x')) {
                    error_at(cfg::asm_source_span(block, segment.offset, segment.offset + 1),
                             "E0821",
                             "the x view requires at most 16 bytes; y requires a 32-byte vector");
                }
            }
        }
        bool no_return = block.has(cfg::AsmNoReturn);
        function_.asm_blocks.push_back(std::move(block));
        instruction.integer = function_.asm_blocks.size() - 1;
        if (!outputs.empty()) {
            instruction.result = temporary(
                outputs.size() == 1 ? outputs[0] : program_.types.tuple(outputs), syntax.span);
        }
        auto result = emit(std::move(instruction));
        if (no_return || !open()) {
            return {};
        }
        auto output = [&](size_t index) {
            if (outputs.size() == 1) {
                return result;
            }
            return load(
                {result,
                 {mir::Projection{mir::ProjectionKind::Field, static_cast<uint32_t>(index), {}}}},
                syntax.span);
        };
        for (auto& [target, index] : writebacks) {
            store(std::move(target), output(index), syntax.span);
        }
        // Written-back places and dropped registers are outputs the expression does not yield.
        if (user_outputs.size() == outputs.size()) {
            return result;
        }
        if (user_outputs.empty()) {
            return mir::LocalId{};
        }
        if (user_outputs.size() == 1) {
            return output(user_outputs[0]);
        }
        mir::Instruction tuple;
        tuple.op = mir::Op::Construct;
        tuple.span = syntax.span;
        tuple.result = temporary(type(id), syntax.span);
        for (auto index : user_outputs) {
            tuple.operands.push_back(output(index));
        }
        return emit(std::move(tuple));
    }
    void error_at(SourceSpan span, std::string code, std::string message) {
        c_.diagnostics.error(std::move(code), span, std::move(message));
    }
    mir::LocalId temporary(TypeId type, SourceSpan span) {
        if (!open() || type == builtin(mir::Builtin::Void) ||
            type == builtin(mir::Builtin::Never)) {
            return {};
        }
        mir::LocalId id{static_cast<uint32_t>(function_.locals.size())};
        function_.locals.push_back({"", type, span});
        temporaries_.push_back(id);
        return id;
    }
    mir::BlockId new_block() {
        mir::BlockId id{static_cast<uint32_t>(function_.blocks.size())};
        function_.blocks.emplace_back();
        return id;
    }
    bool open() const {
        return function_.blocks[current_.value].terminator.kind == mir::TermKind::None;
    }
    void terminate(mir::Terminator terminator) {
        assert(open());
        terminator.scope = scope_;
        terminator.statement = statement_;
        cover(scope_, terminator.span);
        function_.blocks[current_.value].terminator = terminator;
    }
    void cover(mir::ScopeId scope, SourceSpan span) {
        for (auto id = scope; id && span.file; id = function_.scopes[id.value].parent) {
            auto& region = function_.scopes[id.value].span;
            if (!region.file) {
                region = span;
                continue;
            }
            if (region.file != span.file ||
                (region.begin <= span.begin && span.end <= region.end)) {
                return;
            }
            region = joined(region, span);
        }
    }
    mir::ScopeId open_scope(SourceSpan span) {
        mir::ScopeId id{static_cast<uint32_t>(function_.scopes.size())};
        function_.scopes.push_back({scope_, span});
        cover(scope_, span);
        scope_ = id;
        return id;
    }
    void push_scope(SourceSpan span) {
        scopes_.emplace_back();
        scope_levels_.push_back(open_scope(span));
    }
    void pop_scope() {
        while (!exchanges_.empty() && exchanges_.back().first == scopes_.size()) {
            exchanges_.pop_back();
        }
        scope_ = function_.scopes[scope_levels_.back().value].parent;
        scope_levels_.pop_back();
        scopes_.pop_back();
    }
    void bind(mir::LocalId local) {
        std::erase(temporaries_, local);
        scopes_.back().push_back(local);
        function_.locals[local.value].scope = scope_;
    }
    // Cleanup at the end of a braced region belongs to its closing brace, so
    // stepping does not return to the opening line.
    SourceSpan closing(SourceSpan span) const {
        if (span.file && span.end > span.begin &&
            c_.sources.text({span.file, span.end - 1, span.end}) == "}") {
            return {span.file, span.end - 1, span.end};
        }
        return span;
    }
    void cleanup_statement(size_t depth, SourceSpan span) {
        auto outer = statement_;
        statement_ = ++statements_;
        cleanup(depth, span);
        statement_ = outer;
    }
    void jump(mir::BlockId target, SourceSpan span) {
        if (open()) {
            terminate({mir::TermKind::Jump, span, {}, target, {}});
        }
    }
    mir::LocalId emit(mir::Instruction instruction) {
        if (!open()) {
            return {};
        }
        bool stops = instruction.op == mir::Op::Trap;
        if (instruction.op == mir::Op::Call || instruction.op == mir::Op::DynamicCall ||
            instruction.op == mir::Op::CallableConsume) {
            stops |=
                program_.functions[instruction.callee.value].result == builtin(mir::Builtin::Never);
        } else if (instruction.op == mir::Op::IndirectCall) {
            auto signature = function_.locals[instruction.operands[0].value].type;
            stops |= program_.types.function(signature).result == builtin(mir::Builtin::Never);
        } else if (instruction.op == mir::Op::Asm) {
            stops |= function_.asm_blocks[instruction.integer].has(cfg::AsmNoReturn);
        }
        if (semantic_.const_function || semantic_.has_static_regions ||
            semantic_.dependent_metadata) {
            auto& state = c_.metaprogramming;
            if (state.report.instructions >= state.limits.instructions) {
                throw meta::Failure(instruction.span, "generated instruction limit exceeded");
            }
            ++state.report.instructions;
        }
        auto result = instruction.result;
        instruction.scope = scope_;
        instruction.statement = statement_;
        cover(scope_, instruction.span);
        auto span = instruction.span;
        function_.blocks[current_.value].instructions.push_back(std::move(instruction));
        if (stops) {
            terminate({mir::TermKind::Unreachable, span, {}, {}, {}});
        }
        return result;
    }
    void drop(mir::LocalId local, SourceSpan span, mir::DropMode mode = mir::DropMode::IfLive) {
        auto type = function_.locals[local.value].type;
        if (mode == mir::DropMode::IfLive && function_.locals[local.value].name.empty() &&
            program_.types.copyable(type) && !program_.types.needs_drop(type)) {
            return;
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::Drop;
        instruction.span = span;
        instruction.place = {local, {}};
        instruction.drop_mode = mode;
        emit(std::move(instruction));
    }
    bool hidden(mir::LocalId local) const {
        return function_.locals[local.value].name.starts_with("$borrow");
    }
    // Reverse creation order, except that borrowed temporaries (conceptually declared
    // before their statement) end after every value that may borrow them.
    void drop_range(size_t mark, SourceSpan span, mir::LocalId except) {
        if (!open()) {
            return;
        }
        for (bool hidden_pass : {false, true}) {
            for (size_t i = temporaries_.size(); i > mark; --i) {
                auto local = temporaries_[i - 1];
                if (local != except && hidden(local) == hidden_pass) {
                    drop(local, span);
                }
            }
        }
    }
    void drop_temporaries(SourceSpan span, mir::LocalId except = {}) {
        drop_range(0, span, except);
        temporaries_.clear();
    }
    void cleanup(size_t depth, SourceSpan span) {
        auto current = scope_;
        for (size_t i = scopes_.size(); i > depth; --i) {
            // Deferred blocks may grow scopes_; keep this exit's actions stable.
            auto actions = scopes_[i - 1];
            // Each level's cleanup, including deferred blocks, is lexically in its scope.
            scope_ = scope_levels_[i - 1];
            for (auto it = actions.rbegin(); it != actions.rend() && open(); ++it) {
                if (it->deferred) {
                    block(node(it->deferred).body());
                } else {
                    drop(it->local, span);
                }
            }
        }
        scope_ = current;
    }
    void store(mir::Place place, mir::LocalId value, SourceSpan span) {
        if (!open()) {
            return;
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::Store;
        instruction.span = span;
        instruction.place = std::move(place);
        instruction.operands = {value};
        emit(std::move(instruction));
    }
    mir::LocalId load(mir::Place place, SourceSpan span) {
        if (!open()) {
            return {};
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::Load;
        instruction.span = span;
        instruction.result = temporary(cfg::place_type(program_, function_, place), span);
        instruction.place = std::move(place);
        return emit(std::move(instruction));
    }
    mir::LocalId index_operand(NodeId id) {
        if (auto found = prepared_.find(id.value); found != prepared_.end()) {
            auto index = found->second;
            prepared_.erase(found);
            return index;
        }
        return index_value(id);
    }
    mir::LocalId index_value(NodeId id) {
        auto index = expression(node(id).rhs());
        if (!c_.semantics.branded_indexes.contains(id.value) || !index) {
            return index;
        }
        return load(projected({index, {}}, mir::ProjectionKind::Field, 0), node(id).span);
    }
    mir::LocalId extent_make(NodeId id) {
        auto span = node(id).span;
        mir::LocalId count;
        if (node(id).kind == NodeKind::Member) {
            auto base = node(id).base();
            mir::Instruction read;
            read.op = mir::Op::SpanCount;
            read.span = span;
            read.result = temporary(program_.types.named("Int"), span);
            read.place = info(base).place ? place(base) : mir::Place{expression(base), {}};
            count = emit(std::move(read));
        } else {
            count = expression(node(*c_.ast.children(id).begin()).operand());
        }
        if (!count) {
            return {};
        }
        if (c_.semantics.extent_makes.at(id.value)) {
            auto integer = program_.types.named("Int");
            auto zero = constant(integer, 0, span);
            mir::Instruction check;
            check.op = mir::Op::Assert;
            check.span = span;
            check.binary = mir::Binary::GreaterEqual;
            check.operands = {binary(mir::Binary::GreaterEqual, count, zero,
                                     builtin(mir::Builtin::Bool), span, true),
                              count, zero};
            check.text = "extent " + std::string(c_.sources.text(span)) + ": count >= 0";
            emit(std::move(check));
        }
        mir::Instruction make;
        make.op = mir::Op::Construct;
        make.span = span;
        make.operands = {count, unit_value(span)};
        make.result = temporary(type(id), span);
        return emit(std::move(make));
    }
    mir::LocalId extent_view(NodeId id) {
        const auto& view = c_.semantics.extent_views.at(id.value);
        auto span = node(id).span;
        auto result_type = type(id);
        bool writable = program_.types.span(result_type).writable;
        auto argument = view.argument;
        mir::LocalId whole;
        auto kind = c_.semantics.types[info(argument).type].kind;
        if (info(id).target) {
            mir::Instruction call;
            call.op = mir::Op::Call;
            call.span = span;
            call.callee = context_.callee(id);
            call.operands = {address(argument, writable)};
            call.result = temporary(result_type, span);
            whole = emit(std::move(call));
        } else if (kind == sem::TypeKind::Array) {
            mir::Instruction from;
            from.op = mir::Op::SpanFromArray;
            from.span = span;
            from.operands = {address(argument, writable)};
            from.result = temporary(result_type, span);
            whole = emit(std::move(from));
        } else if (info(argument).place &&
                   (writable || c_.semantics.types.span(info(argument).type).writable)) {
            mir::Instruction reborrow;
            reborrow.op = mir::Op::SpanReborrow;
            reborrow.span = span;
            reborrow.place = place(argument);
            reborrow.result = temporary(result_type, span);
            whole = emit(std::move(reborrow));
        } else {
            whole = expression(argument);
        }
        if (!whole || !view.extent) {
            return whole;
        }
        auto integer = program_.types.named("Int");
        mir::Instruction count;
        count.op = mir::Op::SpanCount;
        count.span = span;
        count.place = {whole, {}};
        count.result = temporary(integer, span);
        auto have = emit(std::move(count));
        auto extent = expression(view.extent);
        auto want = load(projected({extent, {}}, mir::ProjectionKind::Field, 0), span);
        mir::Instruction check;
        check.op = mir::Op::Assert;
        check.span = span;
        check.binary = mir::Binary::Equal;
        check.operands = {
            binary(mir::Binary::Equal, have, want, builtin(mir::Builtin::Bool), span, true), have,
            want};
        check.text = view.text;
        emit(std::move(check));
        return whole;
    }
    // A mutating receiver that can be addressed after the call's arguments: a local or
    // capture reached through fields and indexing, never through a dereference (whose
    // pointer is snapshotted where it appears).
    bool late_receiver(NodeId id) {
        while (node(id).kind == NodeKind::Member || node(id).kind == NodeKind::Index) {
            auto resolution = info(id).resolution;
            if (resolution != sem::Resolution::Field && resolution != sem::Resolution::Subscript &&
                resolution != sem::Resolution::Lane &&
                !(node(id).kind == NodeKind::Index && resolution == sem::Resolution::None)) {
                return false;
            }
            id = node(id).base();
        }
        return node(id).kind == NodeKind::Name && (info(id).resolution == sem::Resolution::Local ||
                                                   info(id).resolution == sem::Resolution::Capture);
    }
    void return_value(NodeId operand, SourceSpan span) {
        auto value = operand          ? matched_expression(operand)
                     : unit_closure() ? unit_value(span)
                                      : mir::LocalId{};
        auto pending = operand ? take_out(operand) : std::nullopt;
        if (!open()) {
            return;
        }
        if (out_function() && fallible_result() && value) {
            out_return(value, pending, span);
            return;
        }
        if (pending) {
            commit_unmatched(*pending, span);
        }
        drop_temporaries(span, value);
        cleanup(0, span);
        if (open()) {
            terminate({mir::TermKind::Return, span, value, {}, {}});
        }
    }
    // Capture operands before cleanup, then end caller scopes before the tail transfer.
    // Operand temporaries must survive cleanup until the callee takes them.
    void tail_return(NodeId operand, SourceSpan span) {
        auto saved = std::exchange(tail_call_, operand);
        tail_instruction_.reset();
        auto value = expression(operand);
        tail_call_ = saved;
        if (!open()) {
            return;
        }
        if (!tail_instruction_) {
            c_.diagnostics.error("E0901", span,
                                 "invalid control-flow graph: 'become' did not lower to a call");
            return;
        }
        auto instruction = std::move(*tail_instruction_);
        tail_instruction_.reset();
        std::unordered_set<uint32_t> kept{value.value};
        std::unordered_set<uint32_t> temporaries;
        for (auto local : temporaries_) {
            temporaries.insert(local.value);
        }
        for (auto& local : instruction.operands) {
            if (local && !temporaries.contains(local.value)) {
                auto type = function_.locals[local.value].type;
                mir::Instruction moved;
                moved.op = program_.types.copyable(type) ? mir::Op::Load : mir::Op::Move;
                moved.span = span;
                moved.place = {local, {}};
                moved.result = temporary(type, span);
                local = emit(std::move(moved));
            }
            kept.insert(local.value);
        }
        for (bool hidden_pass : {false, true}) {
            for (size_t i = temporaries_.size(); i > 0 && open(); --i) {
                auto local = temporaries_[i - 1];
                if (!kept.contains(local.value) && hidden(local) == hidden_pass) {
                    drop(local, span);
                }
            }
        }
        temporaries_.clear();
        cleanup(0, span);
        if (!open()) {
            return;
        }
        instruction.tail = true;
        emit(std::move(instruction));
        if (open()) {
            terminate({mir::TermKind::Return, span, value, {}, {}});
        }
    }
    mir::LocalId finish_call(NodeId id, mir::Instruction instruction) {
        if (id == tail_call_ &&
            (instruction.op == mir::Op::Call || instruction.op == mir::Op::IndirectCall) &&
            open()) {
            auto result = instruction.result;
            tail_instruction_ = std::move(instruction);
            return result;
        }
        return emit(std::move(instruction));
    }
    // A successful fallible return leaves every Out slot filled; failure destroys
    // filled slots. Returned calls commit their Out arguments only on success.
    void out_return(mir::LocalId value, const std::optional<PendingOut>& pending, SourceSpan span) {
        if (!pending) {
            for (const auto& in : function_.blocks[current_.value].instructions) {
                if (in.result == value && in.op == mir::Op::Variant) {
                    // Read the case first: cleanup emits into this block and may move `in`.
                    bool failure = in.variant == 1;
                    drop_temporaries(span, value);
                    cleanup(0, span);
                    if (failure) {
                        out_failure_cleanup(span);
                    }
                    if (open()) {
                        terminate({mir::TermKind::Return, span, value, {}, {}});
                    }
                    return;
                }
            }
        }
        auto succeeded = binary(mir::Binary::Equal, tag(value, span),
                                constant(builtin(mir::Builtin::U32), 0, span),
                                builtin(mir::Builtin::Bool), span, false);
        auto success = new_block(), failure = new_block();
        terminate({mir::TermKind::Branch, span, succeeded, success, failure});
        auto saved = temporaries_;
        current_ = success;
        if (pending) {
            for (const auto& place : pending->places) {
                out_commit(place, pending->result, span);
            }
        }
        drop_temporaries(span, value);
        cleanup(0, span);
        if (open()) {
            terminate({mir::TermKind::Return, span, value, {}, {}});
        }
        temporaries_ = std::move(saved);
        current_ = failure;
        drop_temporaries(span, value);
        cleanup(0, span);
        out_failure_cleanup(span);
        if (open()) {
            terminate({mir::TermKind::Return, span, value, {}, {}});
        }
    }
    bool unit_closure() const {
        return semantic_.closure && !semantic_.coroutine() &&
               semantic_.result == c_.semantics.types.tuple({});
    }
    mir::LocalId unit_value(SourceSpan span) {
        mir::Instruction unit;
        unit.op = mir::Op::Construct;
        unit.span = span;
        unit.result = temporary(context_.type(c_.semantics.types.tuple({})), span);
        return emit(std::move(unit));
    }
    NodeId inout_value(NodeId value) const {
        const auto& syntax = node(value);
        return syntax.kind == NodeKind::Unary && syntax.op == TokenKind::Amp ? syntax.operand()
                                                                             : value;
    }
    bool late_access(NodeId id) {
        while (id && (node(id).kind == NodeKind::Member || node(id).kind == NodeKind::Index)) {
            if (info(id).resolution == sem::Resolution::Subscript) {
                return true;
            }
            auto row = info(id).resolution == sem::Resolution::ColumnRow ? id
                       : info(id).resolution == sem::Resolution::ColumnField &&
                               node(node(id).base()).kind == NodeKind::Name
                           ? NodeId{info(node(id).base()).target}
                           : NodeId{};
            if (row && node(row).kind == NodeKind::Index) {
                auto collection = info(node(row).base()).type;
                if (c_.semantics.types[collection].kind == sem::TypeKind::Record &&
                    c_.semantics.types.record(collection).growable_columns()) {
                    return true;
                }
            }
            if (info(id).resolution == sem::Resolution::Pointer) {
                return false;
            }
            id = node(id).base();
        }
        return false;
    }
    // Evaluate indices before the RHS, but delay exclusive collection access until
    // afterward so b[i] = b[j] does not overlap its own borrow.
    void prepare(NodeId id) {
        if (!open()) {
            return;
        }
        if (!id || (node(id).kind != NodeKind::Member && node(id).kind != NodeKind::Index) ||
            info(id).resolution == sem::Resolution::Pointer) {
            return;
        }
        prepare(node(id).base());
        if (node(id).kind == NodeKind::Index) {
            prepared_[id.value] = prepared_index(id);
        }
    }
    // Snapshot Copyable borrowed keys before exclusive collection access so
    // m[m[k]] += 1 reads its inner value first. Noncopyable keys must remain borrowed.
    mir::LocalId prepared_index(NodeId id) {
        auto key = node(id).rhs();
        if (info(id).resolution != sem::Resolution::Subscript ||
            subscript_convention(id) == mir::Convention::Owned) {
            return info(id).resolution == sem::Resolution::Subscript ? expression(key)
                                                                     : index_value(id);
        }
        if (!program_.types.copyable(type(key))) {
            return address(key, false);
        }
        return borrow_local(materialize(key), node(key).span);
    }
    mir::Convention subscript_convention(NodeId id) {
        return program_.functions[context_.callee(id).value].parameters[1].convention;
    }
    mir::Place subscript_place(NodeId id) {
        auto syntax = node(id);
        auto callee = context_.callee(id);
        const auto parameters = program_.functions[callee.value].parameters;
        const auto result = program_.functions[callee.value].result;
        auto index = prepared_.contains(id.value)
                         ? index_operand(id)
                         : argument_operand(syntax.rhs(), parameters[1].convention);
        if (parameters[1].convention == mir::Convention::Owned &&
            parameters[1].type == program_.types.named("Int") &&
            type(syntax.rhs()) != program_.types.named("Int")) {
            mir::Instruction cast;
            cast.op = mir::Op::Cast;
            cast.span = node(syntax.rhs()).span;
            cast.result = temporary(program_.types.named("Int"), cast.span);
            cast.operands = {index};
            index = emit(std::move(cast));
        }
        mir::Instruction call;
        call.op = mir::Op::Call;
        call.span = syntax.span;
        call.callee = callee;
        call.operands = {address(syntax.base(), parameters[0].convention == mir::Convention::Inout),
                         index};
        call.result = temporary(result, syntax.span);
        return {emit(std::move(call)), {{mir::ProjectionKind::Dereference, 0, {}}}};
    }
    void subscript_assignment(NodeId id, mir::LocalId supplied = {}, NodeId supplied_target = {}) {
        const auto& syntax = node(id);
        auto target = supplied_target ? supplied_target : syntax.lhs();
        auto base = node(target).base();
        auto callee = context_.callee(target);
        const auto parameters = program_.functions[callee.value].parameters;
        const auto result = program_.functions[callee.value].result;
        prepare(base);
        auto key = argument_operand(node(target).rhs(), parameters[1].convention);
        auto value = supplied ? supplied : argument_operand(syntax.rhs(), parameters[2].convention);
        if (supplied && parameters[2].convention != mir::Convention::Owned) {
            value = borrow_local(supplied, syntax.span,
                                 parameters[2].convention == mir::Convention::Inout);
        }
        mir::Instruction call;
        call.op = mir::Op::Call;
        call.span = syntax.span;
        call.callee = callee;
        call.operands = {address(base, parameters[0].convention == mir::Convention::Inout), key,
                         value};
        call.result = temporary(result, syntax.span);
        emit(std::move(call));
    }
    mir::Place raw_pointer_place(NodeId id, NodeId base) {
        auto syntax = node(id);
        // Snapshot the raw address before the index or assignment RHS can rebind it.
        // This copies only the pointer, never its pointee or an owning handle.
        auto pointer = expression(base);
        if (syntax.kind == NodeKind::Index) {
            auto index = expression(syntax.rhs());
            if (type(syntax.rhs()) != program_.types.named("Int")) {
                mir::Instruction cast;
                cast.op = mir::Op::Cast;
                cast.span = node(syntax.rhs()).span;
                cast.result = temporary(program_.types.named("Int"), cast.span);
                cast.operands = {index};
                index = emit(std::move(cast));
            }
            mir::Instruction offset;
            offset.op = mir::Op::Raw;
            offset.raw = program_.types.pointer(type(base)).writable ? cfg::RawOp::Offset
                                                                     : cfg::RawOp::OffsetConst;
            offset.span = syntax.span;
            offset.element_type = {type(id).value};
            offset.result = temporary(type(base), syntax.span);
            offset.operands = {pointer, index};
            pointer = emit(std::move(offset));
        }
        return {pointer, {{mir::ProjectionKind::Dereference, 0, {}}}};
    }
    void evidence_arguments(NodeId call, mir::Instruction& instruction) {
        if (auto found = c_.semantics.evidence_arguments.find(call.value);
            found != c_.semantics.evidence_arguments.end()) {
            for (auto argument : found->second) {
                instruction.operands.push_back(expression(argument));
            }
        }
    }
    sem::Substitution instance_substitutions() const {
        if constexpr (Context::symbolic) {
            return {};
        } else {
            return context_.instance.substitutions;
        }
    }
    std::vector<sem::ProtocolId> named_row_slots(NodeId call) {
        auto& semantics = c_.semantics;
        const auto& callee = semantics.functions[info(call).target];
        const auto substitutions = instance_substitutions();
        const auto& arguments = info(call).arguments;
        sem::Substitution bindings;
        for (size_t i = 0; i < callee.generics.size() && i < arguments.size(); ++i) {
            bindings[callee.generics[i].value] =
                semantics.types.substitute(arguments[i], substitutions);
        }
        std::vector<sem::ProtocolId> slots;
        for (const auto& slot : sem::concrete_evidence(semantics, callee, bindings)) {
            if (slot.row_member || (!slot.effect && !slot.region)) {
                slots.push_back(slot.effect);
            }
        }
        return slots;
    }
    std::vector<sem::ProtocolId> value_row_slots(sem::TypeId signature) {
        auto& types = c_.semantics.types;
        const auto function = types.function(types.substitute(signature, instance_substitutions()));
        std::vector<sem::ProtocolId> slots;
        for (auto i = function.parameters.size() - function.evidence;
             i < function.parameters.size(); ++i) {
            slots.push_back(types.dynamic(function.parameters[i]).protocol);
        }
        return slots;
    }
    void row_arguments(NodeId call, const std::vector<sem::ProtocolId>& slots,
                       mir::Instruction& instruction) {
        const auto& known = c_.semantics.row_arguments.at(call.value).known;
        const auto span = node(call).span;
        for (auto effect : slots) {
            auto found = std::find_if(known.begin(), known.end(),
                                      [&](const auto& entry) { return entry.first == effect; });
            if (effect && found != known.end()) {
                instruction.operands.push_back(expression(found->second));
                continue;
            }
            mir::LocalId source{row_placeholder_};
            if (effect) {
                size_t k = 0;
                while (k < row_slots_.size() && row_slots_[k].effect != effect) {
                    ++k;
                }
                assert(k < row_slots_.size() && "a forwarded effect is one this function has");
                source = mir::LocalId{static_cast<uint32_t>(row_local_ + k)};
            }
            auto held_type = function_.locals[source.value].type;
            bool writable = function_.locals[source.value].convention == mir::Convention::Inout;
            mir::Instruction handler;
            handler.op = mir::Op::Address;
            handler.span = span;
            handler.place = {source, {}};
            handler.result = temporary(program_.types.pointer(held_type, writable, true), span);
            instruction.operands.push_back(emit(std::move(handler)));
        }
    }
    mir::Place evidence_holder(const sem::EvidenceSource& source) {
        if (source.kind == sem::EvidenceSource::Kind::Expression) {
            return {materialize(source.place), {}};
        }
        return source.kind == sem::EvidenceSource::Kind::Place ? place(source.place)
               : source.kind == sem::EvidenceSource::Kind::Field
                   ? mir::Place{mir::LocalId{1}, {{mir::ProjectionKind::Field, source.local, {}}}}
                   : mir::Place{this->local(source.local), {}};
    }
    mir::Place evidence_place(const sem::EvidenceSource& source) {
        auto result = evidence_holder(source);
        if (source.through != sem::EvidenceSource::Through::None) {
            result.projections.push_back({source.through == sem::EvidenceSource::Through::Owner
                                              ? mir::ProjectionKind::OwnerPayload
                                              : mir::ProjectionKind::Dereference,
                                          0,
                                          {}});
        }
        return result;
    }
    mir::Place place(NodeId id) {
        if (!open()) {
            return {};
        }
        auto syntax = node(id);
        assert(info(id).resolution != sem::Resolution::SubscriptSet);
        if (info(id).resolution == sem::Resolution::Evidence) {
            return evidence_place(c_.semantics.evidence.at(id.value).front());
        }
        if (info(id).resolution == sem::Resolution::Subscript) {
            return subscript_place(id);
        }
        if (info(id).resolution == sem::Resolution::BuilderField) {
            auto builder = c_.metaprogramming.builder_uses.at(id.value);
            load({c_.metaprogramming.builders.at(builder.value).lifetime, {}}, syntax.span);
            return {this->local(info(id).target), {}};
        }
        if (info(id).resolution == sem::Resolution::Capture) {
            return {mir::LocalId{1}, {{mir::ProjectionKind::Field, info(id).target, {}}}};
        }
        if (info(id).resolution == sem::Resolution::Global) {
            return {mir::GlobalId{info(id).target}, {}};
        }
        if (syntax.kind == NodeKind::Name || info(id).resolution == sem::Resolution::Local) {
            return {this->local(info(id).target), {}};
        }
        if (info(id).resolution == sem::Resolution::Pointer) {
            auto base = syntax.kind == NodeKind::Unary ? syntax.operand() : syntax.base();
            if (c_.semantics.types[info(base).type].kind == sem::TypeKind::Pointer) {
                return raw_pointer_place(id, base);
            }
        }
        if ((syntax.kind == NodeKind::Member || syntax.kind == NodeKind::Unary) &&
            (info(id).resolution == sem::Resolution::Pointer ||
             info(id).resolution == sem::Resolution::OwnerPayload ||
             info(id).resolution == sem::Resolution::GuardPayload)) {
            auto pointer = borrowed_place(syntax.base());
            pointer.projections.push_back({info(id).resolution == sem::Resolution::OwnerPayload
                                               ? mir::ProjectionKind::OwnerPayload
                                           : info(id).resolution == sem::Resolution::GuardPayload
                                               ? mir::ProjectionKind::GuardPayload
                                               : mir::ProjectionKind::Dereference,
                                           0,
                                           {}});
            return pointer;
        }
        if (info(id).resolution == sem::Resolution::ColumnField) {
            return column_place(id);
        }
        auto result =
            info(syntax.base()).place ? place(syntax.base()) : computed_place(syntax.base(), false);
        if (info(id).resolution == sem::Resolution::Lane) {
            auto lane = syntax.kind == NodeKind::Index
                            ? index_operand(id)
                            : constant(program_.types.named("Int"), info(id).target, syntax.span);
            return lane_place(std::move(result), lane);
        }
        project(result, id);
        return result;
    }
    void project(mir::Place& result, NodeId id) {
        if (node(id).kind == NodeKind::Member) {
            result.projections.push_back({mir::ProjectionKind::Field, info(id).target, {}});
            return;
        }
        assert(node(id).kind == NodeKind::Index);
        auto index = index_operand(id);
        auto projection = c_.semantics.types[info(node(id).base()).type].kind == sem::TypeKind::Span
                              ? mir::ProjectionKind::SpanIndex
                              : mir::ProjectionKind::Index;
        result.projections.push_back(
            {projection, 0, index, c_.semantics.in_range_indexes.contains(id.value)});
    }
    mir::Place borrowed_place(NodeId id) {
        return info(id).place ? place(id) : computed_place(id, true);
    }
    // Noncopyable fields of computed aggregates must stay projected in place: MIR
    // loads cannot copy them. Keep the aggregate alive and destroy it whole.
    mir::Place computed_place(NodeId id, bool held) {
        auto syntax = node(id);
        bool part =
            (syntax.kind == NodeKind::Member && info(id).resolution == sem::Resolution::Field) ||
            (syntax.kind == NodeKind::Index && info(id).resolution == sem::Resolution::None);
        if (!part || program_.types.copyable(type(id))) {
            return {held ? materialize(id) : expression(id), {}};
        }
        auto result =
            info(syntax.base()).place ? place(syntax.base()) : computed_place(syntax.base(), held);
        project(result, id);
        return result;
    }
    static uint64_t known_count(uint64_t count) {
        return count;
    }
    static uint64_t known_count(sem::Size count) {
        return count.value;
    }
    struct LocatedRow {
        mir::Place base;
        mir::LocalId index;
        bool in_range = false;
        TypeId collection;
        bool growable = false;
        mir::LocalId view;
    };
    LocatedRow column_base(NodeId row) {
        if (node(row).kind == NodeKind::Name) {
            row = NodeId{info(row).target};
        }
        auto collection = node(row).base();
        auto semantic = info(collection).type;
        bool growable = c_.semantics.types[semantic].kind == sem::TypeKind::Record &&
                        c_.semantics.types.record(semantic).growable_columns();
        // A growable collection is addressed once per field, so a computed one is held.
        auto base =
            info(collection).place ? place(collection) : computed_place(collection, growable);
        mir::LocalId view;
        if constexpr (!Context::symbolic) {
            if (auto cached = c_.semantics.column_iteration_views.find(row.value);
                cached != c_.semantics.column_iteration_views.end() && cached->second.enabled) {
                view = local(info(cached->second.binding).target);
            }
        }
        return {
            std::move(base),  index_operand(row), c_.semantics.in_range_indexes.contains(row.value),
            type(collection), growable,           view};
    }
    mir::LocalId column_span(mir::FunctionId callee, mir::LocalId collection, uint32_t field,
                             SourceSpan span) {
        const auto& helper = program_.functions[callee.value];
        mir::Instruction descriptor;
        descriptor.op = mir::Op::Call;
        descriptor.span = span;
        descriptor.callee = callee;
        descriptor.operands = {collection};
        if (helper.parameters.size() == 2) {
            descriptor.operands.push_back(constant(program_.types.named("Int"), field, span));
        }
        descriptor.result = temporary(helper.result, span);
        return emit(std::move(descriptor));
    }
    mir::Place growable_field(const LocatedRow& row, NodeId call, bool writes, uint32_t field,
                              SourceSpan span) {
        if (row.view) {
            return {row.view,
                    {{mir::ProjectionKind::Field, field, {}},
                     {mir::ProjectionKind::SpanIndex, 0, row.index, row.in_range}}};
        }
        if constexpr (!Context::symbolic) {
            if (auto found = context_.instance.column_span_calls.find(call.value);
                found != context_.instance.column_span_calls.end()) {
                // Canonical checking retains the original field loan. Materialize only
                // this access's descriptor: it cannot outlive a resize/replacement. LLVM
                // may hoist its loads when it proves the collection metadata stable.
                mir::Instruction address;
                address.op = mir::Op::Address;
                address.span = span;
                address.place = row.base;
                address.result =
                    temporary(program_.types.pointer(row.collection, writes, !writes), span);
                auto collection = emit(std::move(address));
                return {column_span(found->second, collection, field, span),
                        {{mir::ProjectionKind::SpanIndex, 0, row.index, row.in_range}}};
            }
        }
        mir::Instruction borrow;
        borrow.op = mir::Op::Address;
        borrow.span = span;
        borrow.place = row.base;
        borrow.result = temporary(program_.types.pointer(row.collection, writes, true), span);
        auto collection = emit(std::move(borrow));
        auto callee = context_.callee(call);
        mir::Instruction instruction;
        instruction.op = mir::Op::Call;
        instruction.span = span;
        instruction.callee = callee;
        instruction.operands = {collection, constant(program_.types.named("Int"), field, span),
                                row.index};
        instruction.result = temporary(program_.functions[callee.value].result, span);
        return {emit(std::move(instruction)), {{mir::ProjectionKind::Dereference, 0, {}}}};
    }
    mir::Place column_element(const LocatedRow& row, uint32_t field) {
        auto base = row.base;
        if constexpr (Context::symbolic) {
            base.projections.push_back({mir::ProjectionKind::Field, 0, {}});
            base.projections.push_back({mir::ProjectionKind::Index, 0, row.index, row.in_range});
            base.projections.push_back({mir::ProjectionKind::Field, field, {}});
        } else {
            base.projections.push_back({mir::ProjectionKind::Field, field, {}});
            base.projections.push_back({mir::ProjectionKind::Index, 0, row.index, row.in_range});
        }
        return base;
    }
    mir::Place column_whole(const LocatedRow& row) {
        auto base = row.base;
        base.projections.push_back({mir::ProjectionKind::Field, 0, {}});
        base.projections.push_back({mir::ProjectionKind::Index, 0, row.index, row.in_range});
        return base;
    }
    mir::Place column_place(NodeId field) {
        auto row = column_base(node(field).base());
        if (row.growable) {
            auto [read, write] = c_.semantics.column_calls.at(field.value);
            bool writes = info(field).integer == 1;
            return growable_field(row, writes ? write : read, writes, info(field).target,
                                  node(field).span);
        }
        return column_element(row, info(field).target);
    }
    mir::LocalId column_gather(NodeId row) {
        auto span = node(row).span;
        auto located = column_base(row);
        if (located.growable) {
            const auto& reads = c_.semantics.column_row_reads.at(row.value);
            mir::Instruction construct;
            construct.op = mir::Op::Construct;
            construct.span = span;
            for (uint32_t k = 0; k < reads.size(); ++k) {
                construct.operands.push_back(
                    load(growable_field(located, reads[k], false, k, span), span));
            }
            if (!open()) {
                return {};
            }
            construct.result = temporary(type(row), span);
            return emit(std::move(construct));
        }
        if constexpr (Context::symbolic) {
            return load(column_whole(located), span);
        } else {
            auto element = type(row);
            mir::Instruction construct;
            construct.op = mir::Op::Construct;
            construct.span = span;
            auto fields = program_.types.record(element).fields.size();
            for (uint32_t k = 0; k < fields; ++k) {
                construct.operands.push_back(load(column_element(located, k), span));
            }
            if (!open()) {
                return {};
            }
            construct.result = temporary(element, span);
            return emit(std::move(construct));
        }
    }
    void column_scatter(NodeId row, NodeId value_node, SourceSpan span) {
        auto located = column_base(row);
        auto value = expression(value_node);
        if (!open()) {
            return;
        }
        if (Context::symbolic && !located.growable) {
            store(column_whole(located), value, span);
        } else {
            auto fields = program_.types.record(type(row)).fields;
            std::vector<mir::LocalId> parts;
            for (const auto& field : fields) {
                parts.push_back(temporary(field.type, span));
            }
            mir::Instruction unpack;
            unpack.op = mir::Op::Unpack;
            unpack.span = span;
            unpack.operands = {value};
            unpack.outputs = parts;
            emit(std::move(unpack));
            for (uint32_t k = 0; k < parts.size(); ++k) {
                store(located.growable
                          ? growable_field(located, c_.semantics.column_row_writes.at(row.value)[k],
                                           true, k, span)
                          : column_element(located, k),
                      parts[k], span);
            }
        }
    }
    mir::LocalId columns_construct(NodeId call, NodeId rows, mir::LocalId result, SourceSpan span) {
        auto storage = type(call);
        auto columns = program_.types.record(storage).fields;
        auto element = type(rows);
        element = program_.types.array(element).element;
        auto fields = program_.types.record(element).fields;
        auto unpack_row = [&](mir::LocalId row) {
            std::vector<mir::LocalId> parts;
            for (const auto& field : fields) {
                parts.push_back(temporary(field.type, span));
            }
            mir::Instruction unpack;
            unpack.op = mir::Op::Unpack;
            unpack.span = span;
            unpack.operands = {row};
            unpack.outputs = parts;
            emit(std::move(unpack));
            return parts;
        };
        mir::Instruction construct;
        construct.op = mir::Op::Construct;
        construct.span = span;
        if (node(rows).kind == NodeKind::ArrayRepeat &&
            info(rows).resolution != sem::Resolution::VectorLiteral) {
            auto parts = unpack_row(expression(node(rows).repeat_value()));
            for (uint32_t k = 0; k < parts.size() && open(); ++k) {
                mir::Instruction repeat;
                repeat.op = mir::Op::ArrayRepeat;
                repeat.span = span;
                repeat.result = temporary(columns[k].type, span);
                repeat.operands = {parts[k]};
                construct.operands.push_back(emit(std::move(repeat)));
            }
        } else {
            auto array = expression(rows);
            auto count = program_.types.array(type(rows)).count;
            std::vector<std::vector<mir::LocalId>> values(fields.size());
            for (uint64_t i = 0; i < count && open(); ++i) {
                auto row = load({array,
                                 {{mir::ProjectionKind::Index, 0,
                                   constant(program_.types.named("Int"), i, span)}}},
                                span);
                auto parts = unpack_row(row);
                for (uint32_t k = 0; k < parts.size(); ++k) {
                    values[k].push_back(parts[k]);
                }
            }
            for (uint32_t k = 0; k < fields.size() && open(); ++k) {
                mir::Instruction column;
                column.op = mir::Op::Construct;
                column.span = span;
                column.result = temporary(columns[k].type, span);
                column.operands = values[k];
                construct.operands.push_back(emit(std::move(column)));
            }
        }
        if (!open()) {
            return {};
        }
        construct.result = result;
        return emit(std::move(construct));
    }
    // Anchor a mutable columns view once to the whole collection. Separate exclusive
    // anchors for each span would overlap even though the columns are disjoint.
    mir::LocalId columns_view(NodeId call) {
        auto span = node(call).span;
        const auto& role = c_.semantics.column_views.at(call.value);
        bool writes = role.writes;
        auto argument = node(c_.ast.children(call)[0]).operand();
        if (node(argument).kind == NodeKind::Unary && node(argument).op == TokenKind::Amp) {
            argument = node(argument).operand();
        }
        auto collection_type = type(argument);
        auto view_type = type(call);
        const auto fields = program_.types.record(view_type).fields;
        auto collection = borrowed_place(argument);
        bool growable = role.growable();
        mir::Instruction construct;
        construct.op = mir::Op::Construct;
        construct.span = span;
        auto address_of = [&](bool writable, bool reference) {
            mir::Instruction address;
            address.op = mir::Op::Address;
            address.span = span;
            address.place = collection;
            address.result =
                temporary(program_.types.pointer(collection_type, writable, reference), span);
            return emit(std::move(address));
        };
        if (growable) {
            auto pointer = writes ? address_of(true, false) : mir::LocalId{};
            const auto& spans = context_.instance.view_calls.at(call.value);
            if (spans.size() != fields.size()) {
                c_.diagnostics.error("E0901", span,
                                     "internal: a columns view needs one span per field");
                return {};
            }
            for (uint32_t k = 0; k < spans.size() && open(); ++k) {
                auto value =
                    column_span(spans[k], writes ? pointer : address_of(false, true), k, span);
                // A let field's column in a write view is read-only.
                if (open() && function_.locals[value.value].type != fields[k].type) {
                    mir::Instruction narrow;
                    narrow.op = mir::Op::SpanReadOnly;
                    narrow.span = span;
                    narrow.operands = {value};
                    narrow.result = temporary(fields[k].type, span);
                    value = emit(std::move(narrow));
                }
                construct.operands.push_back(value);
            }
        } else {
            for (uint32_t k = 0; k < fields.size() && open(); ++k) {
                auto place = collection;
                place.projections.push_back({mir::ProjectionKind::Field, k, {}});
                bool writable = program_.types.span(fields[k].type).writable;
                mir::Instruction address;
                address.op = mir::Op::Address;
                address.span = span;
                address.place = std::move(place);
                address.result = temporary(
                    program_.types.pointer(program_.types.record(collection_type).fields[k].type,
                                           writable, true),
                    span);
                auto array = emit(std::move(address));
                mir::Instruction view;
                view.op = mir::Op::SpanFromArray;
                view.span = span;
                view.operands = {array};
                view.result = temporary(fields[k].type, span);
                construct.operands.push_back(emit(std::move(view)));
            }
        }
        if (!open()) {
            return {};
        }
        construct.result = temporary(view_type, span);
        auto view = emit(std::move(construct));
        if (!growable || !writes || !open()) {
            return view;
        }
        auto anchor = address_of(true, true);
        mir::Instruction anchored;
        anchored.op = mir::Op::Raw;
        anchored.raw = cfg::RawOp::Anchor;
        anchored.span = span;
        anchored.element_type = {view_type.value};
        anchored.target_type = {collection_type.value};
        anchored.operands = {view, anchor};
        anchored.result = temporary(view_type, span);
        return emit(std::move(anchored));
    }
    mir::Place lane_place(mir::Place vector, mir::LocalId lane) {
        vector.projections.push_back({mir::ProjectionKind::Field, 0, {}});
        vector.projections.push_back({mir::ProjectionKind::Index, 0, lane});
        return vector;
    }
    mir::LocalId construct_vector(TypeId vector, mir::LocalId lanes, SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::Construct;
        instruction.span = span;
        instruction.result = temporary(vector, span);
        instruction.operands = {lanes};
        return emit(std::move(instruction));
    }
    mir::LocalId vector_literal(NodeId id) {
        auto syntax = node(id);
        auto vector = type(id);
        mir::Instruction lanes;
        lanes.span = syntax.span;
        if (syntax.kind == NodeKind::ArrayRepeat) {
            lanes.op = mir::Op::ArrayRepeat;
            lanes.operands = {expression(syntax.repeat_value())};
        } else {
            lanes.op = mir::Op::Construct;
            for (auto element : c_.ast.children(id)) {
                lanes.operands.push_back(expression(element));
            }
        }
        lanes.result = temporary(program_.types.record(vector).fields[0].type, syntax.span);
        return construct_vector(vector, emit(std::move(lanes)), syntax.span);
    }
    std::vector<mir::LocalId> swizzle_lanes(NodeId id) {
        std::vector<mir::LocalId> lanes;
        for (uint64_t i = 0; i < info(id).integer; ++i) {
            lanes.push_back(constant(program_.types.named("Int"), (info(id).target >> (2 * i)) & 3,
                                     node(id).span));
        }
        return lanes;
    }
    mir::LocalId swizzle(NodeId id) {
        auto base = node(id).base();
        return swizzle_read(info(base).place ? place(base) : mir::Place{expression(base), {}}, id);
    }
    mir::LocalId swizzle_read(const mir::Place& vector, NodeId id) {
        auto result = type(id);
        auto span = node(id).span;
        mir::Instruction lanes;
        lanes.op = mir::Op::Construct;
        lanes.span = span;
        for (auto lane : swizzle_lanes(id)) {
            lanes.operands.push_back(load(lane_place(vector, lane), span));
        }
        lanes.result = temporary(program_.types.record(result).fields[0].type, span);
        return construct_vector(result, emit(std::move(lanes)), span);
    }
    void swizzle_write(const mir::Place& vector, NodeId id, mir::LocalId value) {
        auto span = node(id).span;
        auto lanes = swizzle_lanes(id);
        for (size_t i = 0; i < lanes.size(); ++i) {
            auto lane =
                load(lane_place({value, {}}, constant(program_.types.named("Int"), i, span)), span);
            store(lane_place(vector, lanes[i]), lane, span);
        }
    }
    mir::LocalId negation(mir::LocalId value, SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::Unary;
        instruction.unary = mir::Unary::Not;
        instruction.span = span;
        instruction.result = temporary(builtin(mir::Builtin::Bool), span);
        instruction.operands = {value};
        return emit(std::move(instruction));
    }
    mir::LocalId lanewise(TokenKind op, mir::LocalId lhs, mir::LocalId rhs, uint64_t shape,
                          TypeId vector, SourceSpan span) {
        auto lanes = program_.types.record(vector).fields[0].type;
        auto lane = program_.types.array(lanes).element;
        auto count = known_count(program_.types.array(lanes).count);
        auto boolean = builtin(mir::Builtin::Bool);
        op = yugo::compound_operator(op);
        bool checked = c_.module.overflow_checked && !wrapping_operator(op);
        bool equality = op == TokenKind::EqualEqual || op == TokenKind::BangEqual;
        if (!equality && cfg::lane_binary(program_.types, lane, binary_operator(op), checked)) {
            mir::Instruction instruction;
            instruction.op = mir::Op::LaneBinary;
            instruction.binary = binary_operator(op);
            instruction.span = span;
            instruction.result = temporary(vector, span);
            instruction.operands = {lhs, rhs};
            instruction.checked = false;
            instruction.overflow = !wrapping_operator(op);
            return emit(std::move(instruction));
        }
        auto read = [&](mir::LocalId value, bool scalar, uint64_t k) {
            return scalar ? value
                          : load(lane_place({value, {}},
                                            constant(program_.types.named("Int"), k, span)),
                                 span);
        };
        mir::LocalId all;
        mir::Instruction built;
        built.op = mir::Op::Construct;
        built.span = span;
        for (uint64_t k = 0; k < count; ++k) {
            auto a = read(lhs, shape == 2, k);
            auto b = read(rhs, shape == 1, k);
            if (equality) {
                auto equal = binary(mir::Binary::Equal, a, b, boolean, span, false);
                all = k ? binary(mir::Binary::Greater, all, negation(equal, span), boolean, span,
                                 false)
                        : equal;
            } else if (lane == boolean && op == TokenKind::Amp) {
                built.operands.push_back(
                    binary(mir::Binary::Greater, a, negation(b, span), boolean, span, false));
            } else if (lane == boolean && op == TokenKind::Pipe) {
                built.operands.push_back(negation(
                    binary(mir::Binary::Greater, negation(a, span), b, boolean, span, false),
                    span));
            } else if (lane == boolean && op == TokenKind::Caret) {
                built.operands.push_back(binary(mir::Binary::NotEqual, a, b, boolean, span, false));
            } else {
                built.operands.push_back(
                    binary(binary_operator(op), a, b, lane, span, checked, !wrapping_operator(op)));
            }
        }
        if (equality) {
            return op == TokenKind::BangEqual ? negation(all, span) : all;
        }
        built.result = temporary(lanes, span);
        return construct_vector(vector, emit(std::move(built)), span);
    }
    mir::LocalId lanewise_unary(NodeId id) {
        auto syntax = node(id);
        auto vector = type(id);
        auto operand = expression(syntax.operand());
        auto lanes = program_.types.record(vector).fields[0].type;
        auto lane = program_.types.array(lanes).element;
        auto unary = syntax.op == TokenKind::Bang    ? mir::Unary::Not
                     : syntax.op == TokenKind::Tilde ? mir::Unary::Complement
                                                     : mir::Unary::Negate;
        if (cfg::lane_unary(program_.types, lane, unary, c_.module.overflow_checked)) {
            mir::Instruction instruction;
            instruction.op = mir::Op::LaneUnary;
            instruction.unary = unary;
            instruction.span = syntax.span;
            instruction.result = temporary(vector, syntax.span);
            instruction.operands = {operand};
            instruction.checked = false;
            instruction.overflow = unary == mir::Unary::Negate;
            return emit(std::move(instruction));
        }
        mir::Instruction built;
        built.op = mir::Op::Construct;
        built.span = syntax.span;
        for (uint64_t k = 0; k < known_count(program_.types.array(lanes).count); ++k) {
            mir::Instruction instruction;
            instruction.op = mir::Op::Unary;
            instruction.span = syntax.span;
            instruction.unary = unary;
            instruction.checked = c_.module.overflow_checked;
            instruction.overflow = instruction.unary == mir::Unary::Negate;
            instruction.operands = {load(
                lane_place({operand, {}}, constant(program_.types.named("Int"), k, syntax.span)),
                syntax.span)};
            instruction.result = temporary(lane, syntax.span);
            built.operands.push_back(emit(std::move(instruction)));
        }
        built.result = temporary(lanes, syntax.span);
        return construct_vector(vector, emit(std::move(built)), syntax.span);
    }
    mir::LocalId materialize(NodeId id) {
        return hold(expression(id), node(id).span);
    }
    mir::LocalId hold(mir::LocalId value, SourceSpan span) {
        if (!open()) {
            return {};
        }
        mir::LocalId local{static_cast<uint32_t>(function_.locals.size())};
        function_.locals.push_back({"$borrow" + std::to_string(hidden_count_++),
                                    function_.locals[value.value].type, span});
        function_.locals.back().origin = cfg::LocalOrigin::Synthesized;
        function_.locals.back().scope = scope_;
        store({local, {}}, value, span);
        temporaries_.push_back(local);
        hidden_.push_back(local);
        return local;
    }
    mir::LocalId default_argument(uint32_t target, size_t parameter, mir::Convention convention,
                                  SourceSpan span) {
        if (!open()) {
            return {};
        }
        const auto& function = c_.semantics.functions[target];
        auto syntax = c_.ast.children(function.syntax);
        auto declared = syntax[parameter - (function.parameters.size() - syntax.size())];
        auto initializer = node(declared).initializer();
        auto found = c_.metaprogramming.resolved.find(initializer.value);
        auto value = found != c_.metaprogramming.resolved.end() ? materialize(found->second, span)
                                                                : expression(initializer);
        if (convention == mir::Convention::Owned) {
            return value;
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::Address;
        instruction.span = span;
        instruction.place = mir::Place{hold(value, span), {}};
        instruction.result = temporary(
            program_.types.pointer(function_.locals[value.value].type, false, true), span);
        return emit(std::move(instruction));
    }
    mir::LocalId address(NodeId id, bool writable) {
        if (!open()) {
            return {};
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::Address;
        instruction.span = node(id).span;
        instruction.place = borrowed_place(id);
        if (!open()) {
            return {};
        }
        instruction.result =
            temporary(program_.types.pointer(type(id), writable, true), node(id).span);
        return emit(std::move(instruction));
    }
    mir::LocalId constant(TypeId type, uint64_t value, SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::Constant;
        instruction.span = span;
        instruction.result = temporary(type, span);
        instruction.integer = value;
        return emit(std::move(instruction));
    }
    mir::LocalId tag(mir::LocalId subject, SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::Tag;
        instruction.span = span;
        instruction.result = temporary(builtin(mir::Builtin::U32), span);
        instruction.operands = {subject};
        return emit(std::move(instruction));
    }
    mir::LocalId place_tag(NodeId id, SourceSpan span) {
        if (!info(id).place) {
            return tag(expression(id), span);
        }
        return place_tag(place(id), span);
    }
    mir::LocalId place_tag(mir::Place source, SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::PlaceTag;
        instruction.span = span;
        instruction.place = std::move(source);
        instruction.result = temporary(builtin(mir::Builtin::U32), span);
        return emit(std::move(instruction));
    }
    mir::LocalId variant(TypeId type, uint32_t tag, std::vector<mir::LocalId> fields,
                         SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::Variant;
        instruction.span = span;
        instruction.result = temporary(type, span);
        instruction.variant = tag;
        instruction.operands = std::move(fields);
        return emit(std::move(instruction));
    }
    void unpack(mir::LocalId subject, uint32_t tag, const std::vector<mir::LocalId>& outputs,
                SourceSpan span) {
        auto payload_type =
            program_.types.enumeration(function_.locals[subject.value].type).variants[tag].payload;
        mir::Instruction extraction;
        extraction.op = mir::Op::ExtractPayload;
        extraction.span = span;
        extraction.result = temporary(payload_type, span);
        extraction.variant = tag;
        extraction.operands = {subject};
        auto payload = emit(std::move(extraction));
        mir::Instruction unpack;
        unpack.op = mir::Op::Unpack;
        unpack.span = span;
        unpack.operands = {payload};
        unpack.outputs = outputs;
        emit(std::move(unpack));
    }
    mir::LocalId propagate(NodeId id) {
        auto syntax = node(id);
        auto subject = matched_expression(syntax.operand());
        auto pending = take_out(syntax.operand());
        auto enumeration = program_.types.enumeration(type(syntax.operand()));
        uint32_t success = enumeration.family == mir::EnumFamily::Optional ? 1 : 0;
        auto selected = tag(subject, syntax.span);
        auto successful = binary(mir::Binary::Equal, selected,
                                 constant(builtin(mir::Builtin::U32), success, syntax.span),
                                 builtin(mir::Builtin::Bool), syntax.span, false);
        auto pass = new_block(), fail = new_block();
        terminate({mir::TermKind::Branch, syntax.span, successful, pass, fail});
        current_ = fail;
        uint32_t failure = 1 - success;
        auto fields = program_.types.record(enumeration.variants[failure].payload).fields;
        std::vector<mir::LocalId> values;
        for (auto field : fields) {
            values.push_back(temporary(field.type, syntax.span));
        }
        unpack(subject, failure, values, syntax.span);
        if (auto wrap = info(id).target) {
            auto result_enum = program_.types.enumeration(function_.result);
            auto error =
                program_.types.record(result_enum.variants[failure].payload).fields[0].type;
            values = {variant(error, wrap - 1, std::move(values), syntax.span)};
        }
        auto returned = variant(function_.result, failure, values, syntax.span);
        // Only this branch returns. Keep the compile-time temporary list for the
        // successful branch; runtime live flags track which values were transferred.
        auto saved = temporaries_;
        drop_temporaries(syntax.span, returned);
        cleanup(0, syntax.span);
        if (out_function() && failure == 1 && fallible_result()) {
            out_failure_cleanup(syntax.span);
        }
        if (open()) {
            terminate({mir::TermKind::Return, syntax.span, returned, {}, {}});
        }
        temporaries_ = std::move(saved);
        current_ = pass;
        if (pending) {
            for (const auto& place : pending->places) {
                out_commit(place, pending->result, syntax.span);
            }
        }
        auto result = temporary(type(id), syntax.span);
        unpack(subject, success, {result}, syntax.span);
        return result;
    }
    // Give contextual handlers back before suspension, innermost first; restore them
    // on resume or cancel, outermost first. Statement temporaries remain live.
    void exchange_contexts(bool leaving, SourceSpan span) {
        if (exchanges_.empty()) {
            return;
        }
        auto saved = std::move(temporaries_);
        temporaries_.clear();
        auto exchange = [&](NodeId deferred) {
            if (open()) {
                block(node(deferred).body(), span);
            }
        };
        if (leaving) {
            for (auto it = exchanges_.rbegin(); it != exchanges_.rend(); ++it) {
                exchange(it->second);
            }
        } else {
            for (const auto& entry : exchanges_) {
                exchange(entry.second);
            }
        }
        temporaries_ = std::move(saved);
    }
    // `left`: the caller already gave the contextual handlers back (a yield, whose element
    // must be the suspending block's last instruction).
    void suspend(mir::BlockId resume, SourceSpan span, bool left = false) {
        if (!left) {
            exchange_contexts(true, span);
        }
        auto resumed = exchanges_.empty() ? resume : new_block();
        auto cancel = new_block();
        terminate({mir::TermKind::Suspend, span, {}, resumed, cancel});
        if (resumed != resume) {
            current_ = resumed;
            exchange_contexts(false, span);
            jump(resume, span);
        }
        current_ = cancel;
        auto saved = temporaries_;
        exchange_contexts(false, span);
        drop_temporaries(span);
        cleanup(0, span);
        if (open()) {
            terminate({mir::TermKind::Cancel, span, {}, {}, {}});
        }
        temporaries_ = std::move(saved);
    }
    bool frame_type(TypeId type) const {
        if constexpr (Context::symbolic) {
            auto& types = c_.semantics.types;
            if (types[type].kind != sem::TypeKind::Record) {
                return false;
            }
            auto definition = types[type].definition ? types[type].definition : type;
            return bool(types.record(definition).coroutine);
        } else {
            return program_.types[type].kind == mir::TypeKind::Coroutine;
        }
    }
    mir::LocalId poll_once(NodeId expression, mir::LocalId future, sem::TypeId output,
                           SourceSpan span) {
        auto& semantics = c_.semantics;
        mir::Instruction context;
        context.op = mir::Op::CoroutineContext;
        context.span = span;
        context.result = temporary(
            context_.type(semantics.types.pointer(semantics.context_type, false, true)), span);
        auto reference = emit(std::move(context));
        auto poll_type =
            context_.type(semantics.types.apply(semantics.poll_type, {{poll_value(output), {}}}));
        mir::Instruction poll;
        poll.span = span;
        poll.result = temporary(poll_type, span);
        if (frame_type(function_.locals[future.value].type)) {
            poll.op = mir::Op::CoroutinePoll;
            poll.place = {future, {}};
            poll.operands = {reference};
        } else {
            mir::Instruction address;
            address.op = mir::Op::Address;
            address.span = span;
            address.place = {future, {}};
            address.result = temporary(
                program_.types.pointer(function_.locals[future.value].type, true, true), span);
            poll.op = mir::Op::Call;
            poll.callee = context_.callee(semantics.poll_calls.at(expression.value));
            poll.operands = {emit(std::move(address)), reference};
        }
        return emit(std::move(poll));
    }
    // Void bodies complete with `()`: Poll payloads must be storable.
    sem::TypeId poll_value(sem::TypeId output) {
        return output == sem::builtin(mir::Builtin::Void) ? c_.semantics.types.tuple({}) : output;
    }
    mir::LocalId is_ready(mir::LocalId polled, SourceSpan span) {
        return binary(mir::Binary::Equal, tag(polled, span),
                      constant(builtin(mir::Builtin::U32), 0, span), builtin(mir::Builtin::Bool),
                      span, false);
    }
    sem::TypeId step_value(const sem::Function& function,
                           const sem::Substitution& environment = {}) {
        auto& types = c_.semantics.types;
        auto bound = [&](sem::TypeId type) {
            return type ? types.substitute(type, environment) : type;
        };
        auto element = bound(function.element);
        auto request = bound(function.request);
        auto output = bound(function.output);
        return sem::step_value(c_.semantics, function.coroutine_kind(), output, element, request);
    }
    const sem::Function* yielding_callee(NodeId operand) {
        auto& types = c_.semantics.types;
        auto type = info(operand).type;
        if (!type || types[type].kind != sem::TypeKind::Record) {
            return nullptr;
        }
        auto definition = types[type].definition ? types[type].definition : type;
        auto coroutine = types.record(definition).coroutine;
        return coroutine && c_.semantics.functions[coroutine.value].yielding
                   ? &c_.semantics.functions[coroutine.value]
                   : nullptr;
    }
    mir::LocalId forward_yields(NodeId id, mir::LocalId frame, const sem::Function& callee) {
        auto syntax = node(id);
        auto& types = c_.semantics.types;
        auto environment = types.environment(info(syntax.operand()).type);
        auto loop = new_block();
        jump(loop, syntax.span);
        current_ = loop;
        mir::Instruction poll;
        poll.op = mir::Op::CoroutinePoll;
        poll.span = syntax.span;
        poll.place = {frame, {}};
        poll.result = temporary(context_.type(step_value(callee, environment)), syntax.span);
        auto polled = emit(std::move(poll));
        auto done = new_block(), yielded = new_block();
        terminate(
            {mir::TermKind::Branch, syntax.span, is_ready(polled, syntax.span), done, yielded});
        current_ = yielded;
        auto element =
            temporary(context_.type(types.substitute(callee.element, environment)), syntax.span);
        unpack(polled, cfg::step_tag(callee.coroutine_kind(), cfg::StepCase::Yielded), {element},
               syntax.span);
        exchange_contexts(true, syntax.span);
        mir::Instruction produce;
        produce.op = mir::Op::CoroutineYield;
        produce.span = syntax.span;
        produce.operands = {element};
        emit(std::move(produce));
        suspend(loop, syntax.span, true);
        current_ = done;
        if (info(id).type == sem::builtin(mir::Builtin::Void)) {
            drop(polled, syntax.span);
            drop(frame, syntax.span);
            return {};
        }
        auto result = temporary(type(id), syntax.span);
        unpack(polled, 0, {result}, syntax.span);
        drop(frame, syntax.span);
        return result;
    }
    mir::LocalId answer_of(NodeId id, uint32_t operation, SourceSpan span) {
        mir::Instruction take;
        take.op = mir::Op::CoroutineInput;
        take.span = span;
        take.result = temporary(context_.type(c_.semantics.types.optional(semantic_.answer)), span);
        auto input = emit(std::move(take));
        auto answer = temporary(context_.type(semantic_.answer), span);
        unpack(input, 1, {answer}, span);
        if (info(id).type == sem::builtin(mir::Builtin::Void)) {
            drop(answer, span);
            return {};
        }
        auto result = temporary(type(id), span);
        unpack(answer, operation, {result}, span);
        return result;
    }
    void request(mir::LocalId request, SourceSpan span) {
        exchange_contexts(true, span);
        mir::Instruction produce;
        produce.op = mir::Op::CoroutineRequest;
        produce.span = span;
        produce.operands = {request};
        emit(std::move(produce));
        auto resume = new_block();
        suspend(resume, span, true);
        current_ = resume;
    }
    mir::LocalId await_answer(mir::LocalId frame, sem::TypeId frame_type, SourceSpan span) {
        auto& types = c_.semantics.types;
        auto definition = types[frame_type].definition ? types[frame_type].definition : frame_type;
        const auto& method = c_.semantics.functions[types.record(definition).coroutine.value];
        auto output = types.substitute(method.output, types.environment(frame_type));
        auto loop = new_block();
        jump(loop, span);
        current_ = loop;
        auto polled = poll_once({}, frame, output, span);
        auto ready = new_block(), pending = new_block();
        terminate({mir::TermKind::Branch, span, is_ready(polled, span), ready, pending});
        current_ = pending;
        drop(polled, span);
        suspend(loop, span);
        current_ = ready;
        if (output == sem::builtin(mir::Builtin::Void)) {
            drop(polled, span);
            drop(frame, span);
            return {};
        }
        auto result = temporary(context_.type(output), span);
        unpack(polled, 0, {result}, span);
        drop(frame, span);
        return result;
    }
    mir::LocalId answer_call(const sem::Module::RequestRoute& route, uint32_t operation,
                             NodeId call_node, std::vector<mir::LocalId> arguments,
                             TypeId result_type, SourceSpan span) {
        mir::Instruction call;
        call.op = mir::Op::Call;
        call.span = span;
        call.callee = context_.callee(call_node);
        if constexpr (!Context::symbolic) {
            if (program_.functions[call.callee.value].dynamic_interface) {
                call.op = mir::Op::DynamicCall;
            }
        }
        const auto self = program_.functions[call.callee.value].parameters[0];
        mir::Instruction handler;
        handler.op = mir::Op::Address;
        handler.span = span;
        handler.place = evidence_place(route.handler);
        handler.result = temporary(
            program_.types.pointer(self.type, self.convention == mir::Convention::Inout, true),
            span);
        call.operands.push_back(emit(std::move(handler)));
        call.operands.insert(call.operands.end(), arguments.begin(), arguments.end());
        auto frame =
            operation < route.answer_frames.size() ? route.answer_frames[operation] : sem::TypeId{};
        if (!frame) {
            call.result = result_type ? temporary(result_type, span) : mir::LocalId{};
            return emit(std::move(call));
        }
        call.result = temporary(context_.type(frame), span);
        return await_answer(emit(std::move(call)), frame, span);
    }
    mir::LocalId perform_request(NodeId id, const sem::Module::RequestRoute& route) {
        auto syntax = node(id);
        if (!route.forward && (route.answer_frames.empty() || !route.answer_frames.front())) {
            return expression(syntax.operand());
        }
        if (!route.forward) {
            std::vector<mir::LocalId> arguments;
            for (auto argument : c_.ast.children(syntax.operand())) {
                arguments.push_back(expression(node(argument).operand()));
            }
            return answer_call(route, 0, syntax.operand(), std::move(arguments), type(id),
                               syntax.span);
        }
        std::vector<mir::LocalId> arguments;
        for (auto argument : c_.ast.children(syntax.operand())) {
            arguments.push_back(expression(node(argument).operand()));
        }
        auto made = variant(context_.type(semantic_.request), route.operation, std::move(arguments),
                            syntax.span);
        request(made, syntax.span);
        return answer_of(id, route.operation, syntax.span);
    }
    mir::LocalId drive_frame(NodeId id, const sem::Module::RequestRoute* route) {
        auto syntax = node(id);
        auto span = syntax.span;
        auto& types = c_.semantics.types;
        auto frame_type = info(syntax.operand()).type;
        auto definition = types[frame_type].definition ? types[frame_type].definition : frame_type;
        const auto& callee = c_.semantics.functions[types.record(definition).coroutine.value];
        auto environment = types.environment(frame_type);
        const bool step = syntax.op == TokenKind::For;
        mir::LocalId frame;
        mir::Place resumed;
        if (step) {
            resumed = place(syntax.operand());
        } else {
            frame = expression(syntax.operand());
            resumed = {frame, {}};
        }
        TypeId request_type, answer_type, input_type;
        mir::LocalId pending;
        if (route) {
            request_type = context_.type(types.substitute(callee.request, environment));
            answer_type = context_.type(types.substitute(callee.answer, environment));
            input_type =
                context_.type(types.optional(types.substitute(callee.answer, environment)));
            // None: the first resume answers nothing.
            pending = variant(input_type, 0, {}, span);
        }
        auto loop = new_block();
        jump(loop, span);
        current_ = loop;
        mir::Instruction poll;
        poll.op = mir::Op::CoroutinePoll;
        poll.span = span;
        poll.place = resumed;
        if (route) {
            poll.operands = {pending};
        }
        if (callee.async) {
            mir::Instruction context;
            context.op = mir::Op::CoroutineContext;
            context.span = span;
            context.result = temporary(
                context_.type(types.pointer(c_.semantics.context_type, false, true)), span);
            poll.operands.insert(poll.operands.begin(), emit(std::move(context)));
        }
        poll.result = temporary(context_.type(step_value(callee, environment)), span);
        auto polled = emit(std::move(poll));
        auto done = new_block(), requested = new_block();
        terminate({mir::TermKind::Branch, span, is_ready(polled, span), done, requested});
        current_ = requested;
        const auto kind = callee.coroutine_kind();
        auto is_case = [&](cfg::StepCase step) {
            return binary(mir::Binary::Equal, tag(polled, span),
                          constant(builtin(mir::Builtin::U32), cfg::step_tag(kind, step), span),
                          builtin(mir::Builtin::Bool), span, false);
        };
        if (callee.async) {
            auto waiting = new_block(), asked = new_block();
            auto pending_case = is_case(cfg::StepCase::Pending);
            terminate({mir::TermKind::Branch, span, pending_case, waiting, asked});
            current_ = waiting;
            drop(polled, span);
            if (route) {
                store({pending, {}}, variant(input_type, 0, {}, span), span);
            }
            suspend(loop, span);
            current_ = asked;
        }
        mir::LocalId stepped;
        mir::BlockId exit;
        if (step) {
            stepped = temporary(type(id), span);
            exit = new_block();
            auto yielded = new_block(), asked = new_block();
            auto yielded_case = is_case(cfg::StepCase::Yielded);
            terminate({mir::TermKind::Branch, span, yielded_case, yielded, asked});
            current_ = yielded;
            auto element =
                temporary(context_.type(types.substitute(callee.element, environment)), span);
            unpack(polled, cfg::step_tag(kind, cfg::StepCase::Yielded), {element}, span);
            store({stepped, {}}, variant(type(id), 1, {element}, span), span);
            jump(exit, span);
            current_ = asked;
        } else if (callee.yielding) {
            auto yielded = new_block(), asked = new_block();
            auto yielded_case = is_case(cfg::StepCase::Yielded);
            terminate({mir::TermKind::Branch, span, yielded_case, yielded, asked});
            current_ = yielded;
            auto element =
                temporary(context_.type(types.substitute(callee.element, environment)), span);
            unpack(polled, cfg::step_tag(kind, cfg::StepCase::Yielded), {element}, span);
            if (route) {
                store({pending, {}}, variant(input_type, 0, {}, span), span);
            }
            exchange_contexts(true, span);
            mir::Instruction produce;
            produce.op = mir::Op::CoroutineYield;
            produce.span = span;
            produce.operands = {element};
            emit(std::move(produce));
            suspend(loop, span, true);
            current_ = asked;
        }
        if (!route) {
            terminate({mir::TermKind::Unreachable, span, {}, {}, {}});
        } else if (route->forward) {
            auto made = temporary(request_type, span);
            unpack(polled, cfg::step_tag(kind, cfg::StepCase::Requested), {made}, span);
            request(made, span);
            mir::Instruction take;
            take.op = mir::Op::CoroutineInput;
            take.span = span;
            take.result =
                temporary(context_.type(c_.semantics.types.optional(semantic_.answer)), span);
            store({pending, {}}, emit(std::move(take)), span);
            jump(loop, span);
        } else {
            auto made = temporary(request_type, span);
            unpack(polled, cfg::step_tag(kind, cfg::StepCase::Requested), {made}, span);
            auto operation = tag(made, span);
            for (uint32_t i = 0; i < route->operations.size(); ++i) {
                auto matched = new_block(), next = new_block();
                auto equal = binary(mir::Binary::Equal, operation,
                                    constant(builtin(mir::Builtin::U32), i, span),
                                    builtin(mir::Builtin::Bool), span, false);
                terminate({mir::TermKind::Branch, span, equal, matched, next});
                current_ = matched;
                auto payload = program_.types.enumeration(request_type).variants[i].payload;
                auto answered = program_.types.enumeration(answer_type).variants[i].payload;
                std::vector<mir::LocalId> arguments;
                for (const auto& field : program_.types.record(payload).fields) {
                    arguments.push_back(temporary(field.type, span));
                }
                unpack(made, i, arguments, span);
                const auto& returned = program_.types.record(answered).fields;
                auto result =
                    answer_call(*route, i, route->operations[i], std::move(arguments),
                                returned.empty() ? TypeId{} : returned.front().type, span);
                auto answer = variant(
                    answer_type, i,
                    result ? std::vector<mir::LocalId>{result} : std::vector<mir::LocalId>{}, span);
                store({pending, {}}, variant(input_type, 1, {answer}, span), span);
                jump(loop, span);
                current_ = next;
            }
            terminate({mir::TermKind::Unreachable, span, {}, {}, {}});
        }
        current_ = done;
        if (step) {
            drop(polled, span);
            store({stepped, {}}, variant(type(id), 0, {}, span), span);
            jump(exit, span);
            current_ = exit;
            return stepped;
        }
        if (info(id).type == sem::builtin(mir::Builtin::Void)) {
            drop(polled, span);
            drop(frame, span);
            return {};
        }
        auto result = temporary(type(id), span);
        unpack(polled, 0, {result}, span);
        drop(frame, span);
        return result;
    }
    mir::LocalId await_expression(NodeId id) {
        auto syntax = node(id);
        if (node(syntax.operand()).kind == NodeKind::Tuple) {
            return join_await(id);
        }
        if (auto found = c_.semantics.request_routes.find(syntax.operand().value);
            found != c_.semantics.request_routes.end()) {
            return found->second.perform ? perform_request(id, found->second)
                                         : drive_frame(id, &found->second);
        }
        if (syntax.op == TokenKind::For) {
            return c_.semantics.poll_calls.contains(syntax.operand().value) ? next_element(id)
                                                                            : drive_frame(id, {});
        }
        auto future = expression(syntax.operand());
        if (const auto* callee = yielding_callee(syntax.operand())) {
            return forward_yields(id, future, *callee);
        }
        auto loop = new_block();
        jump(loop, syntax.span);
        current_ = loop;
        auto polled = poll_once(syntax.operand(), future, info(id).type, syntax.span);
        auto ready = new_block(), pending = new_block();
        terminate(
            {mir::TermKind::Branch, syntax.span, is_ready(polled, syntax.span), ready, pending});
        current_ = pending;
        drop(polled, syntax.span);
        suspend(loop, syntax.span);
        current_ = ready;
        if (info(id).type == sem::builtin(mir::Builtin::Void)) {
            drop(polled, syntax.span);
            drop(future, syntax.span);
            return {};
        }
        auto result = temporary(type(id), syntax.span);
        unpack(polled, 0, {result}, syntax.span);
        // A completed future ends here, releasing the storage it borrowed.
        drop(future, syntax.span);
        return result;
    }
    mir::LocalId next_element(NodeId id) {
        auto syntax = node(id);
        auto span = syntax.span;
        auto& semantics = c_.semantics;
        auto source = place(syntax.operand());
        auto call_node = semantics.poll_calls.at(syntax.operand().value);
        auto stepped = temporary(type(id), span);
        auto loop = new_block(), exit = new_block();
        jump(loop, span);
        current_ = loop;
        mir::Instruction context;
        context.op = mir::Op::CoroutineContext;
        context.span = span;
        context.result = temporary(
            context_.type(semantics.types.pointer(semantics.context_type, false, true)), span);
        auto reference = emit(std::move(context));
        mir::Instruction address;
        address.op = mir::Op::Address;
        address.span = span;
        address.place = source;
        address.result = temporary(
            program_.types.pointer(context_.type(info(syntax.operand()).type), true, true), span);
        mir::Instruction poll;
        poll.op = mir::Op::Call;
        poll.span = span;
        poll.callee = context_.callee(call_node);
        poll.operands = {emit(std::move(address)), reference};
        poll.result = temporary(context_.type(info(call_node).type), span);
        auto polled = emit(std::move(poll));
        // core.AsyncNext: done 0, pending 1, ready 2.
        auto finished = new_block(), waiting = new_block(), ready = new_block(),
             unfinished = new_block();
        auto is_tag = [&](uint32_t value) {
            return binary(mir::Binary::Equal, tag(polled, span),
                          constant(builtin(mir::Builtin::U32), value, span),
                          builtin(mir::Builtin::Bool), span, false);
        };
        terminate({mir::TermKind::Branch, span, is_tag(0), finished, unfinished});
        current_ = unfinished;
        terminate({mir::TermKind::Branch, span, is_tag(1), waiting, ready});
        current_ = waiting;
        drop(polled, span);
        suspend(loop, span);
        current_ = ready;
        auto element = temporary(
            program_.types.record(program_.types.enumeration(type(id)).variants[1].payload)
                .fields[0]
                .type,
            span);
        unpack(polled, 2, {element}, span);
        store({stepped, {}}, variant(type(id), 1, {element}, span), span);
        jump(exit, span);
        current_ = finished;
        drop(polled, span);
        store({stepped, {}}, variant(type(id), 0, {}, span), span);
        jump(exit, span);
        current_ = exit;
        return stepped;
    }
    mir::LocalId join_await(NodeId id) {
        auto syntax = node(id);
        auto& semantics = c_.semantics;
        auto elements = c_.ast.children(syntax.operand());
        auto outputs = semantics.types.record(info(id).type).fields;
        std::vector<mir::LocalId> futures, results;
        for (auto element : elements) {
            futures.push_back(expression(element));
        }
        for (size_t i = 0; i < elements.size(); ++i) {
            auto optional = context_.type(semantics.types.optional(outputs[i].type));
            results.push_back(variant(optional, 0, {}, syntax.span));
        }
        auto loop = new_block();
        jump(loop, syntax.span);
        current_ = loop;
        for (size_t i = 0; i < elements.size(); ++i) {
            auto waiting = binary(mir::Binary::Equal, tag(results[i], syntax.span),
                                  constant(builtin(mir::Builtin::U32), 0, syntax.span),
                                  builtin(mir::Builtin::Bool), syntax.span, false);
            auto poll = new_block(), next = new_block();
            terminate({mir::TermKind::Branch, syntax.span, waiting, poll, next});
            current_ = poll;
            auto polled = poll_once(elements[i], futures[i], outputs[i].type, syntax.span);
            auto take = new_block(), skip = new_block();
            terminate(
                {mir::TermKind::Branch, syntax.span, is_ready(polled, syntax.span), take, skip});
            current_ = skip;
            drop(polled, syntax.span);
            jump(next, syntax.span);
            current_ = take;
            auto value = temporary(context_.type(outputs[i].type), syntax.span);
            unpack(polled, 0, {value}, syntax.span);
            auto some = variant(function_.locals[results[i].value].type, 1, {value}, syntax.span);
            store({results[i], {}}, some, syntax.span);
            jump(next, syntax.span);
            current_ = next;
        }
        auto pending = new_block();
        for (auto result : results) {
            auto finished = binary(mir::Binary::Equal, tag(result, syntax.span),
                                   constant(builtin(mir::Builtin::U32), 1, syntax.span),
                                   builtin(mir::Builtin::Bool), syntax.span, false);
            auto next = new_block();
            terminate({mir::TermKind::Branch, syntax.span, finished, next, pending});
            current_ = next;
        }
        auto done = current_;
        current_ = pending;
        suspend(loop, syntax.span);
        current_ = done;
        mir::Instruction tuple;
        tuple.op = mir::Op::Construct;
        tuple.span = syntax.span;
        tuple.result = temporary(type(id), syntax.span);
        for (size_t i = 0; i < elements.size(); ++i) {
            auto value = temporary(context_.type(outputs[i].type), syntax.span);
            unpack(results[i], 1, {value}, syntax.span);
            tuple.operands.push_back(value);
        }
        for (auto it = futures.rbegin(); it != futures.rend(); ++it) {
            drop(*it, syntax.span);
        }
        return emit(std::move(tuple));
    }
    void select_statement(NodeId id) {
        auto syntax = node(id);
        auto arms = c_.ast.children(id);
        std::vector<mir::LocalId> futures;
        for (auto arm : arms) {
            futures.push_back(expression(node(arm).operand()));
        }
        auto loop = new_block(), end = new_block();
        jump(loop, syntax.span);
        current_ = loop;
        for (size_t i = 0; i < arms.size(); ++i) {
            auto arm = node(arms[i]);
            auto polled = poll_once(arm.operand(), futures[i], info(arms[i]).type, arm.span);
            auto win = new_block(), next = new_block();
            terminate({mir::TermKind::Branch, arm.span, is_ready(polled, arm.span), win, next});
            current_ = win;
            auto value = temporary(context_.type(info(arms[i]).type), arm.span);
            unpack(polled, 0, {value}, arm.span);
            for (size_t j = futures.size(); j > 0; --j) {
                drop(futures[j - 1], arm.span);
            }
            push_scope(node(arm.body()).span);
            if (info(arms[i]).target) {
                auto binding = this->local(info(arms[i]).target);
                store({binding, {}}, value, arm.span);
                bind(binding);
            } else {
                drop(value, arm.span);
            }
            block(arm.body());
            if (open()) {
                cleanup_statement(scopes_.size() - 1, closing(node(arm.body()).span));
                jump(end, arm.span);
            }
            pop_scope();
            current_ = next;
            drop(polled, arm.span);
        }
        suspend(loop, syntax.span);
        current_ = end;
    }
    static mir::Binary binary_operator(TokenKind kind) {
        switch (yugo::compound_operator(kind)) {
        case TokenKind::Plus:
        case TokenKind::WrapAdd:
        case TokenKind::AddAssign:
            return mir::Binary::Add;
        case TokenKind::Minus:
        case TokenKind::WrapSub:
        case TokenKind::SubAssign:
            return mir::Binary::Subtract;
        case TokenKind::Star:
        case TokenKind::WrapMul:
        case TokenKind::MulAssign:
            return mir::Binary::Multiply;
        case TokenKind::Slash:
        case TokenKind::DivAssign:
            return mir::Binary::Divide;
        case TokenKind::Percent:
        case TokenKind::RemAssign:
            return mir::Binary::Remainder;
        case TokenKind::EqualEqual:
            return mir::Binary::Equal;
        case TokenKind::BangEqual:
            return mir::Binary::NotEqual;
        case TokenKind::Less:
            return mir::Binary::Less;
        case TokenKind::LessEqual:
            return mir::Binary::LessEqual;
        case TokenKind::Greater:
            return mir::Binary::Greater;
        case TokenKind::GreaterEqual:
            return mir::Binary::GreaterEqual;
        case TokenKind::Amp:
            return mir::Binary::BitAnd;
        case TokenKind::Pipe:
            return mir::Binary::BitOr;
        case TokenKind::Caret:
            return mir::Binary::BitXor;
        case TokenKind::ShiftLeft:
            return mir::Binary::ShiftLeft;
        case TokenKind::ShiftRight:
            return mir::Binary::ShiftRight;
        default:
            assert(false && "operator must be resolved before lowering");
            return mir::Binary::Add;
        }
    }
    mir::LocalId argument_operand(NodeId value, mir::Convention convention) {
        if (convention == mir::Convention::Out) {
            return out_address(node(value).operand());
        }
        return convention == mir::Convention::Owned
                   ? expression(value)
                   : address(value, convention == mir::Convention::Inout);
    }
    mir::LocalId out_address(NodeId id) {
        if (!open()) {
            return {};
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::OutAddress;
        instruction.span = node(id).span;
        instruction.place = place(id);
        instruction.result = temporary(program_.types.pointer(type(id), true, true), node(id).span);
        out_places_.push_back(instruction.place);
        return emit(std::move(instruction));
    }
    void out_commit(const mir::Place& place, mir::LocalId result, SourceSpan span) {
        mir::Instruction instruction;
        instruction.op = mir::Op::OutCommit;
        instruction.span = span;
        instruction.place = place;
        if (result) {
            instruction.operands = {result};
        }
        emit(std::move(instruction));
    }
    bool fallible(mir::LocalId result) const {
        if (!result) {
            return false;
        }
        auto type = function_.locals[result.value].type;
        return program_.types[type].kind == Program::TypeKind::Enum &&
               program_.types.enumeration(type).family == mir::EnumFamily::Result;
    }
    void commit_unmatched(const PendingOut& pending, SourceSpan span) {
        if (!open()) {
            return;
        }
        auto succeeded = binary(mir::Binary::Equal, tag(pending.result, span),
                                constant(builtin(mir::Builtin::U32), 0, span),
                                builtin(mir::Builtin::Bool), span, false);
        auto ok = new_block(), join = new_block();
        terminate({mir::TermKind::Branch, span, succeeded, ok, join});
        current_ = ok;
        for (const auto& place : pending.places) {
            out_commit(place, pending.result, span);
        }
        jump(join, span);
        current_ = join;
    }
    void finish_out_call(NodeId id, mir::LocalId result, SourceSpan span) {
        auto places = std::move(out_places_);
        out_places_.clear();
        if (!open()) {
            return;
        }
        if (!fallible(result)) {
            for (const auto& place : places) {
                out_commit(place, {}, span);
            }
        } else if (out_matched_ == id) {
            pending_out_[id.value] = {result, std::move(places)};
        } else {
            commit_unmatched({result, std::move(places)}, span);
        }
    }
    std::optional<PendingOut> take_out(NodeId id) {
        auto found = pending_out_.find(id.value);
        if (found == pending_out_.end()) {
            return std::nullopt;
        }
        auto pending = std::move(found->second);
        pending_out_.erase(found);
        return pending;
    }
    mir::LocalId matched_expression(NodeId id) {
        auto saved = std::exchange(out_matched_, id);
        auto value = expression(id);
        out_matched_ = saved;
        return value;
    }
    // Failure destroys initialized out slots in reverse order, never the incomplete value's
    // own deinit.
    void out_failure_cleanup(SourceSpan span) {
        for (size_t p = function_.parameters.size(); p-- > 0;) {
            if (function_.parameters[p].convention != mir::Convention::Out) {
                continue;
            }
            mir::LocalId local{static_cast<uint32_t>(p + 1)};
            auto type = function_.parameters[p].type;
            auto fields = cfg::out_fields(program_.types, type);
            auto slot = [&](mir::Place place, TypeId slot_type) {
                if (program_.types.copyable(slot_type) && !program_.types.needs_drop(slot_type)) {
                    return;
                }
                mir::Instruction instruction;
                instruction.op = mir::Op::Drop;
                instruction.span = span;
                instruction.place = std::move(place);
                instruction.drop_mode = mir::DropMode::IfLive;
                emit(std::move(instruction));
            };
            if (!fields) {
                slot({local, {}}, type);
                continue;
            }
            const auto record = program_.types.record(type);
            for (uint32_t f = fields; f-- > 0;) {
                slot({local, {{mir::ProjectionKind::Field, f, {}}}}, record.fields[f].type);
            }
        }
    }
    bool out_function() const {
        return cfg::has_out_parameters(function_) && !function_.coroutine;
    }
    bool fallible_result() const {
        return program_.types[function_.result].kind == Program::TypeKind::Enum &&
               program_.types.enumeration(function_.result).family == mir::EnumFamily::Result;
    }
    // A commuted scalar operator passes the right operand as receiver but must still
    // evaluate the left operand first.
    mir::LocalId operator_call(NodeId id) {
        const auto& syntax = node(id);
        mir::Instruction instruction;
        instruction.op = mir::Op::Call;
        instruction.span = syntax.span;
        instruction.callee = context_.callee(id);
        // Copy the signature: creating reference types cannot invalidate it.
        const auto parameters = program_.functions[instruction.callee.value].parameters;
        const auto result = program_.functions[instruction.callee.value].result;
        bool binary_form = syntax.kind == NodeKind::Binary;
        if (info(id).resolution == sem::Resolution::CommutedOperator) {
            auto scalar = argument_operand(syntax.lhs(), parameters[1].convention);
            instruction.operands = {argument_operand(syntax.rhs(), parameters[0].convention),
                                    scalar};
        } else {
            instruction.operands.push_back(argument_operand(
                binary_form ? syntax.lhs() : syntax.operand(), parameters[0].convention));
            if (binary_form) {
                instruction.operands.push_back(
                    argument_operand(syntax.rhs(), parameters[1].convention));
            }
        }
        instruction.result = temporary(result, syntax.span);
        auto value = emit(std::move(instruction));
        auto boolean = builtin(mir::Builtin::Bool);
        switch (syntax.op) {
        case TokenKind::BangEqual: {
            mir::Instruction negation;
            negation.op = mir::Op::Unary;
            negation.unary = mir::Unary::Not;
            negation.span = syntax.span;
            negation.operands = {value};
            negation.result = temporary(boolean, syntax.span);
            return emit(std::move(negation));
        }
        case TokenKind::Less:
        case TokenKind::LessEqual:
        case TokenKind::Greater:
        case TokenKind::GreaterEqual: {
            auto order = tag(value, syntax.span);
            bool less = syntax.op == TokenKind::Less || syntax.op == TokenKind::GreaterEqual;
            auto reference = constant(builtin(mir::Builtin::U32), less ? 0 : 2, syntax.span);
            bool equal = syntax.op == TokenKind::Less || syntax.op == TokenKind::Greater;
            return binary(equal ? mir::Binary::Equal : mir::Binary::NotEqual, order, reference,
                          boolean, syntax.span, false);
        }
        default:
            return value;
        }
    }
    uint32_t root_local(NodeId id) {
        while ((node(id).kind == NodeKind::Member || node(id).kind == NodeKind::Index) &&
               info(id).resolution != sem::Resolution::Pointer && node(id).base()) {
            id = node(id).base();
        }
        return node(id).kind == NodeKind::Name && info(id).resolution == sem::Resolution::Local
                   ? info(id).target
                   : 0;
    }
    mir::LocalId borrow_local(mir::LocalId local, SourceSpan span, bool writable = false) {
        if (!open()) {
            return {};
        }
        mir::Instruction instruction;
        instruction.op = mir::Op::Address;
        instruction.span = span;
        instruction.place = mir::Place{local, {}};
        instruction.result = temporary(
            program_.types.pointer(function_.locals[local.value].type, writable, true), span);
        return emit(std::move(instruction));
    }
    // Copy an aliasing RHS before exclusive destination access so v += v does not
    // overlap its own borrow.
    void compound_operator(NodeId id) {
        const auto& syntax = node(id);
        auto callee = context_.callee(id);
        const auto parameters = program_.functions[callee.value].parameters;
        const auto result = program_.functions[callee.value].result;
        bool in_place = parameters[0].convention == mir::Convention::Inout;
        prepare(syntax.lhs());
        mir::LocalId other;
        auto shared_root = root_local(syntax.lhs());
        if (in_place && info(syntax.rhs()).place && shared_root &&
            root_local(syntax.rhs()) == shared_root &&
            program_.types.copyable(type(syntax.rhs()))) {
            other = borrow_local(hold(load(place(syntax.rhs()), syntax.span), syntax.span),
                                 syntax.span);
        } else {
            other = argument_operand(syntax.rhs(), parameters[1].convention);
        }
        mir::Instruction call;
        call.op = mir::Op::Call;
        call.span = syntax.span;
        call.callee = callee;
        if (in_place) {
            call.operands = {address(syntax.lhs(), true), other};
            call.result = temporary(result, syntax.span);
            emit(std::move(call));
            return;
        }
        auto destination = place(syntax.lhs());
        mir::Instruction borrow;
        borrow.op = mir::Op::Address;
        borrow.span = syntax.span;
        borrow.place = destination;
        borrow.result =
            temporary(program_.types.pointer(type(syntax.lhs()), false, true), syntax.span);
        call.operands = {emit(std::move(borrow)), other};
        call.result = temporary(result, syntax.span);
        store(std::move(destination), emit(std::move(call)), syntax.span);
    }
    mir::LocalId binary(mir::Binary op, mir::LocalId lhs, mir::LocalId rhs, TypeId result,
                        SourceSpan span, bool checked, bool overflow = false) {
        mir::Instruction instruction;
        instruction.op = mir::Op::Binary;
        instruction.binary = op;
        instruction.span = span;
        instruction.result = temporary(result, span);
        instruction.operands = {lhs, rhs};
        instruction.checked = checked;
        instruction.overflow = overflow;
        return emit(std::move(instruction));
    }
    mir::LocalId slice(NodeId index, TypeId result_type) {
        auto syntax = node(index);
        auto range = node(syntax.rhs());
        auto span = syntax.span;
        auto view = program_.types.span(result_type);
        auto integer = program_.types.named("Int");
        mir::LocalId whole;
        if (info(index).target) {
            mir::Instruction call;
            call.op = mir::Op::Call;
            call.span = span;
            call.callee = context_.callee(index);
            call.operands = {address(syntax.base(), view.writable)};
            call.result = temporary(result_type, span);
            whole = emit(std::move(call));
        } else if (c_.semantics.types[info(syntax.base()).type].kind == sem::TypeKind::Array) {
            mir::Instruction from;
            from.op = mir::Op::SpanFromArray;
            from.span = span;
            from.operands = {address(syntax.base(), view.writable)};
            from.result = temporary(result_type, span);
            whole = emit(std::move(from));
        } else {
            mir::Instruction reborrow;
            reborrow.op = mir::Op::SpanReborrow;
            reborrow.span = span;
            reborrow.place = place(syntax.base());
            reborrow.result = temporary(result_type, span);
            whole = emit(std::move(reborrow));
        }
        mir::LocalId lower, upper;
        auto stored = c_.semantics.range_slices.find(index.value);
        if (stored != c_.semantics.range_slices.end()) {
            auto bounds = expression(syntax.rhs());
            lower = load(projected({bounds, {}}, mir::ProjectionKind::Field, 0), span);
            upper = load(projected({bounds, {}}, mir::ProjectionKind::Field, 1), span);
            if (stored->second) {
                upper = binary(mir::Binary::Add, upper, constant(integer, 1, span), integer, span,
                               true);
            }
        } else if (range.rhs()) {
            lower = range.lhs() ? expression(range.lhs()) : constant(integer, 0, span);
            upper = expression(range.rhs());
            if (range.op == TokenKind::RangeClosed) {
                upper = binary(mir::Binary::Add, upper, constant(integer, 1, span), integer, span,
                               true);
            }
        } else {
            lower = range.lhs() ? expression(range.lhs()) : constant(integer, 0, span);
            mir::Instruction count;
            count.op = mir::Op::SpanCount;
            count.span = span;
            count.place = {whole, {}};
            count.result = temporary(integer, span);
            upper = emit(std::move(count));
        }
        // Wrapping: an inverted range becomes a huge count that the bounds check rejects.
        auto count = binary(mir::Binary::Subtract, upper, lower, integer, span, false);
        if (!view.writable) {
            mir::Instruction read;
            read.op = mir::Op::Raw;
            read.raw = cfg::RawOp::SliceRead;
            read.span = span;
            read.element_type = {view.element.value};
            read.operands = {whole, lower, count};
            read.result = temporary(result_type, span);
            return emit(std::move(read));
        }
        auto halves = program_.types.tuple({result_type, result_type});
        auto split = [&](mir::LocalId source, mir::LocalId at, bool keep_right) {
            mir::Instruction instruction;
            instruction.op = mir::Op::SpanSplit;
            instruction.span = span;
            instruction.operands = {source, at};
            instruction.result = temporary(halves, span);
            auto pair = emit(std::move(instruction));
            auto left = temporary(result_type, span), right = temporary(result_type, span);
            mir::Instruction unpacked;
            unpacked.op = mir::Op::Unpack;
            unpacked.span = span;
            unpacked.operands = {pair};
            unpacked.outputs = {left, right};
            emit(std::move(unpacked));
            return keep_right ? right : left;
        };
        return split(split(whole, lower, true), count, false);
    }
    mir::LocalId coalesce(NodeId id) {
        auto syntax = node(id);
        auto subject = expression(syntax.lhs());
        if (!open()) {
            return {};
        }
        auto result = temporary(type(id), syntax.span);
        auto present = binary(mir::Binary::Equal, tag(subject, syntax.span),
                              constant(builtin(mir::Builtin::U32), 1, syntax.span),
                              builtin(mir::Builtin::Bool), syntax.span, false);
        auto some = new_block(), none = new_block(), end = new_block();
        terminate({mir::TermKind::Branch, syntax.span, present, some, none});
        current_ = some;
        auto payload = temporary(type(id), syntax.span);
        unpack(subject, 1, {payload}, syntax.span);
        store({result, {}}, payload, syntax.span);
        jump(end, syntax.span);
        current_ = none;
        store({result, {}}, expression(syntax.rhs()), syntax.span);
        jump(end, syntax.span);
        current_ = end;
        return result;
    }
    // A branch that exits releases its statement temporaries only on that path;
    // other branches still own theirs.
    void branch_into(mir::LocalId result, NodeId branch) {
        if (node(branch).kind == NodeKind::IfExpression) {
            store({result, {}}, if_value(branch), node(branch).span);
            return;
        }
        auto statement = c_.ast.children(branch)[0];
        const auto syntax = node(statement);
        if (syntax.kind == NodeKind::ExpressionStatement) {
            auto value = syntax.operand();
            if (!info(value).no_completion) {
                store({result, {}}, expression(value), syntax.span);
                return;
            }
        }
        auto saved = temporaries_;
        auto saved_hidden = hidden_;
        statement_impl(statement);
        temporaries_ = std::move(saved);
        hidden_ = std::move(saved_hidden);
    }
    mir::LocalId if_value(NodeId id) {
        auto syntax = node(id);
        auto result = temporary(type(id), syntax.span);
        auto end = new_block(), second = new_block();
        if (node(syntax.condition()).kind == NodeKind::ConditionList) {
            auto fail = new_block();
            push_scope(joined(node(syntax.condition()).span, node(syntax.body()).span));
            conditions(syntax.condition(), fail);
            branch_into(result, syntax.body());
            // The value is stored before the condition's bindings end.
            if (open()) {
                cleanup_statement(scopes_.size() - 1, closing(node(syntax.body()).span));
                jump(end, syntax.span);
            }
            current_ = fail;
            cleanup(scopes_.size() - 1, syntax.span);
            jump(second, syntax.span);
            pop_scope();
        } else {
            auto mark = temporaries_.size();
            auto condition = expression(syntax.condition());
            if (!open()) {
                auto stopped = current_;
                current_ = end;
                terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
                current_ = second;
                terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
                current_ = stopped;
                return {};
            }
            drop_temporaries_since(mark, syntax.span, condition);
            auto first = new_block();
            terminate({mir::TermKind::Branch, syntax.span, condition, first, second});
            current_ = first;
            branch_into(result, syntax.body());
            jump(end, syntax.span);
        }
        current_ = second;
        branch_into(result, syntax.else_body());
        jump(end, syntax.span);
        current_ = end;
        if (info(id).no_completion) {
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
        }
        return result;
    }
    mir::LocalId logical(NodeId id) {
        auto syntax = node(id);
        auto lhs = expression(syntax.lhs());
        if (!open()) {
            return {};
        }
        auto rhs_block = new_block(), short_block = new_block(), end = new_block();
        bool conjunction = syntax.op == TokenKind::AndAnd;
        auto result = temporary(type(id), syntax.span);
        terminate({mir::TermKind::Branch, syntax.span, lhs, conjunction ? rhs_block : short_block,
                   conjunction ? short_block : rhs_block});
        current_ = short_block;
        store({result, {}}, constant(type(id), !conjunction, syntax.span), syntax.span);
        jump(end, syntax.span);
        current_ = rhs_block;
        store({result, {}}, expression(syntax.rhs()), syntax.span);
        jump(end, syntax.span);
        current_ = end;
        return result;
    }
    mir::LocalId call(NodeId id) {
        auto outer = std::exchange(out_places_, {});
        auto result = call_operation(id);
        if (!out_places_.empty()) {
            finish_out_call(id, result, node(id).span);
        }
        out_places_ = std::move(outer);
        return result;
    }
    mir::LocalId call_operation(NodeId id) {
        auto syntax = node(id);
        auto resolution = info(id).resolution;
        if constexpr (!Context::symbolic) {
            if (c_.semantics.column_views.contains(id.value)) {
                return columns_view(id);
            }
        }
        if (resolution == sem::Resolution::Primitive) {
            const auto& primitive = c_.semantics.functions[info(id).target];
            mir::Instruction instruction;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            using P = sem::Primitive;
            switch (primitive.primitive) {
            case P::Raw:
                instruction.op = mir::Op::Raw;
                instruction.raw = primitive.raw_primitive;
                c_.module.device_operations |= cfg::raw_device_only(instruction.raw);
                if (!info(id).arguments.empty()) {
                    instruction.element_type = {context_.type(info(id).arguments[0].type).value};
                }
                if (info(id).arguments.size() > 1) {
                    instruction.target_type = {context_.type(info(id).arguments[1].type).value};
                }
                if constexpr (std::is_same_v<Program, mir::Module>) {
                    // Unsafe user code may name any types; the verifier must never see them.
                    if (cfg::raw_texture(instruction.raw) &&
                        program_.types.texture_format(mir::TypeId{
                            instruction.element_type.value}) == cfg::TextureFormat::None) {
                        c_.diagnostics.error("E0250", syntax.span,
                                             "a texture operation requires gpu.TextureRead");
                    }
                    if (cfg::raw_matrix(instruction.raw)) {
                        auto problem = mir::matrix_operation_problem(
                            program_.types, instruction.raw,
                            mir::TypeId{instruction.element_type.value},
                            mir::TypeId{instruction.target_type.value});
                        if (!problem.empty()) {
                            c_.diagnostics.error("E0250", syntax.span, problem);
                        }
                    }
                    if (cfg::raw_arm64(instruction.raw) || cfg::raw_x86(instruction.raw)) {
                        architecture_instruction(instruction, syntax.span);
                    }
                }
                break;
            case P::SystemAllocator:
                instruction.op = mir::Op::SystemAllocator;
                break;
            case P::AllocatorCreate:
                instruction.op = mir::Op::AllocatorCreate;
                break;
            case P::TryShared:
            case P::AtomicTryShared:
            case P::TryUnique:
            case P::TryKutu:
            case P::TryMutex:
                instruction.op = mir::Op::OwnerAllocate;
                break;
            case P::TryReadKutu:
            case P::TryWriteKutu:
            case P::TryLockMutex:
            case P::LockMutex:
                instruction.op = mir::Op::GuardAcquire;
                instruction.checked = primitive.primitive == P::LockMutex;
                break;
            case P::Downgrade:
            case P::AtomicDowngrade:
                instruction.op = mir::Op::OwnerDowngrade;
                break;
            case P::Upgrade:
            case P::AtomicUpgrade:
                instruction.op = mir::Op::OwnerUpgrade;
                break;
            case P::ShareUnique:
            case P::AtomicShareUnique:
                instruction.op = mir::Op::OwnerShare;
                break;
            case P::TakeUnique:
            case P::AtomicTakeUnique:
                instruction.op = mir::Op::OwnerTakeUnique;
                break;
            case P::Trap:
            case P::TrapBytes:
                instruction.op = mir::Op::Trap;
                break;
            case P::ReadSpan:
            case P::WriteSpan:
                instruction.op = mir::Op::SpanFromArray;
                break;
            case P::SplitWrite:
                instruction.op = mir::Op::SpanSplit;
                break;
            case P::ReadOnly:
                instruction.op = mir::Op::SpanReadOnly;
                break;
            case P::StorageAllocate:
                instruction.op = mir::Op::StorageAllocate;
                break;
            case P::StorageAllocateZeroed:
                instruction.op = mir::Op::StorageAllocateZeroed;
                break;
            case P::StorageCount:
                instruction.op = mir::Op::StorageCount;
                break;
            case P::StorageCapacity:
                instruction.op = mir::Op::StorageCapacity;
                break;
            case P::StorageAllocator:
                instruction.op = mir::Op::StorageAllocator;
                break;
            case P::StorageAppend:
                instruction.op = mir::Op::StorageAppend;
                break;
            case P::StoragePop:
                instruction.op = mir::Op::StoragePop;
                break;
            case P::StoragePopFront:
                instruction.op = mir::Op::StoragePopFront;
                break;
            case P::StorageMove:
                instruction.op = mir::Op::StorageMove;
                break;
            case P::StorageTruncate:
                instruction.op = mir::Op::StorageTruncate;
                break;
            case P::StorageAppendBytes:
                instruction.op = mir::Op::StorageAppendBytes;
                break;
            case P::StorageExtendUninit:
                instruction.op = mir::Op::StorageExtendUninit;
                break;
            case P::StorageRead:
            case P::StorageWrite:
                instruction.op = mir::Op::StorageSpan;
                break;
            case P::ArenaCreate:
                instruction.op = mir::Op::ArenaCreate;
                break;
            case P::ArenaAllocator:
                instruction.op = mir::Op::ArenaAllocator;
                break;
            case P::ArenaReset:
                instruction.op = mir::Op::ArenaReset;
                break;
            case P::ThreadSpawn:
            case P::ThreadSpawnScoped:
                instruction.op = mir::Op::ThreadSpawn;
                break;
            case P::ThreadJoin:
            case P::ThreadJoinScoped:
                instruction.op = mir::Op::ThreadJoin;
                break;
            case P::GpuSubmit:
                instruction.op = mir::Op::GpuSubmit;
                break;
            case P::GpuPendingHandle:
                instruction.op = mir::Op::GpuHandle;
                break;
            case P::None:
                assert(false);
                break;
            }
            if (primitive.raw_primitive == cfg::RawOp::OffsetOf) {
                instruction.variant = static_cast<uint32_t>(info(id).integer);
                return emit(std::move(instruction));
            }
            bool container = cfg::raw_container(primitive.raw_primitive);
            if (container) {
                instruction.variant = static_cast<uint32_t>(info(id).integer);
            }
            auto arguments = c_.ast.children(id);
            for (size_t i = 0; i < arguments.size() && (!container || i == 0); ++i) {
                auto value = node(arguments[i]).operand();
                auto convention = primitive.parameters[i].convention;
                if (convention == mir::Convention::Inout) {
                    value = inout_value(value);
                }
                instruction.operands.push_back(argument_operand(value, convention));
            }
            auto result = emit(std::move(instruction));
            return result;
        }
        if (resolution == sem::Resolution::IndirectCall) {
            mir::Instruction instruction;
            instruction.op = mir::Op::IndirectCall;
            instruction.span = syntax.span;
            instruction.operands.push_back(expression(syntax.callee()));
            auto signature = program_.types.function(type(syntax.callee()));
            auto arguments = c_.ast.children(id);
            for (size_t i = 0; i < arguments.size(); ++i) {
                auto value = node(arguments[i]).operand();
                if (i >= signature.parameters.size()) {
                    instruction.operands.push_back(c_variadic_operand(value));
                    continue;
                }
                auto mode = signature.convention(i);
                if (mode == mir::Convention::Inout) {
                    value = inout_value(value);
                }
                instruction.operands.push_back(argument_operand(value, mode));
            }
            evidence_arguments(id, instruction);
            if (c_.semantics.row_arguments.contains(id.value)) {
                row_arguments(id, value_row_slots(info(syntax.callee()).type), instruction);
            }
            instruction.result = temporary(type(id), syntax.span);
            return finish_call(id, std::move(instruction));
        }
        if (resolution == sem::Resolution::Drop) {
            auto argument = node(c_.ast.children(id)[0]).operand();
            drop(this->local(info(argument).target), syntax.span, mir::DropMode::RequireLive);
            return {};
        }
        if constexpr (!Context::symbolic) {
            // A handler erased for a call through a value is already `any E` when the
            // enclosing function was instantiated with a dynamic handler (Instances).
            if (resolution == sem::Resolution::DynamicErase && !context_.witness(id)) {
                return expression(node(c_.ast.children(id)[0]).operand());
            }
        }
        mir::Instruction instruction;
        instruction.span = syntax.span;
        instruction.result = temporary(type(id), syntax.span);
        if (resolution == sem::Resolution::DynamicErase ||
            resolution == sem::Resolution::DynamicUpcast) {
            instruction.op = resolution == sem::Resolution::DynamicUpcast ? mir::Op::DynamicUpcast
                             : program_.types[type(id)].kind == Program::TypeKind::Reference
                                 ? mir::Op::DynamicBorrow
                                 : mir::Op::DynamicErase;
            instruction.operands.push_back(expression(node(c_.ast.children(id)[0]).operand()));
            if constexpr (!Context::symbolic) {
                if (resolution == sem::Resolution::DynamicErase) {
                    instruction.witness = context_.witness(id);
                }
            }
        } else if (resolution == sem::Resolution::Function ||
                   resolution == sem::Resolution::DynamicCall ||
                   resolution == sem::Resolution::CallableCall) {
            instruction.op =
                resolution == sem::Resolution::DynamicCall ? mir::Op::DynamicCall : mir::Op::Call;
            instruction.callee = context_.callee(id);
            if constexpr (!Context::symbolic) {
                if (program_.functions[instruction.callee.value].dynamic_interface) {
                    instruction.op = mir::Op::DynamicCall;
                }
            }
            if (resolution == sem::Resolution::CallableCall) {
                auto receiver_type = type(info(id).receiver);
                if (program_.types[receiver_type].kind == Program::TypeKind::Dynamic) {
                    instruction.op = mir::Op::DynamicCall;
                } else if (program_.types[receiver_type].kind == Program::TypeKind::Owner) {
                    instruction.op = mir::Op::CallableConsume;
                }
            }
            // Copy the signature: creating reference types cannot invalidate it.
            const auto& signature = program_.functions[instruction.callee.value];
            size_t offset = 0;
            auto receiver = info(id).receiver;
            std::vector<std::pair<size_t, NodeId>> late;
            if (receiver) {
                auto convention = signature.parameters[0].convention;
                // A mutating receiver is accessed after the arguments are evaluated, so
                // `b.append(b.count())` reads b before the exclusive access begins.
                if ((convention != mir::Convention::Owned && late_access(receiver)) ||
                    (convention == mir::Convention::Inout && info(receiver).place &&
                     late_receiver(receiver))) {
                    prepare(receiver);
                    late.emplace_back(0, receiver);
                    instruction.operands.push_back({});
                } else {
                    instruction.operands.push_back(argument_operand(receiver, convention));
                }
                offset = 1;
            }
            auto arguments = c_.semantics.slots(id, c_.ast.children(id));
            for (size_t i = 0; i < arguments.size(); ++i) {
                if (i + offset >= signature.parameters.size()) {
                    instruction.operands.push_back(
                        c_variadic_operand(node(arguments[i]).operand()));
                    continue;
                }
                auto convention = signature.parameters[i + offset].convention;
                if (!arguments[i]) {
                    instruction.operands.push_back(
                        default_argument(info(id).target, i + offset, convention, syntax.span));
                    continue;
                }
                auto value = node(arguments[i]).operand();
                if (convention == mir::Convention::Inout) {
                    value = inout_value(value);
                    if (late_access(value)) {
                        prepare(value);
                        late.emplace_back(instruction.operands.size(), value);
                        instruction.operands.push_back({});
                        continue;
                    }
                }
                instruction.operands.push_back(argument_operand(value, convention));
            }
            if (auto found = c_.semantics.evidence.find(id.value);
                found != c_.semantics.evidence.end()) {
                auto first = instruction.operands.size();
                for (size_t e = 0; e < found->second.size(); ++e) {
                    const auto& parameter = signature.parameters[first + e];
                    if (parameter.convention == mir::Convention::Owned) {
                        instruction.operands.push_back(
                            load(evidence_holder(found->second[e]), syntax.span));
                        continue;
                    }
                    mir::Instruction handler;
                    handler.op = mir::Op::Address;
                    handler.span = syntax.span;
                    handler.place = evidence_place(found->second[e]);
                    handler.result = temporary(
                        program_.types.pointer(
                            parameter.type, parameter.convention == mir::Convention::Inout, true),
                        syntax.span);
                    instruction.operands.push_back(emit(std::move(handler)));
                }
            }
            evidence_arguments(id, instruction);
            if (c_.semantics.row_arguments.contains(id.value)) {
                row_arguments(
                    id,
                    resolution == sem::Resolution::CallableCall
                        ? value_row_slots(c_.semantics.types.dynamic(info(id).callable_contract)
                                              .callable_signature)
                        : named_row_slots(id),
                    instruction);
            }
            for (auto [slot, value] : late) {
                instruction.operands[slot] =
                    address(value, signature.parameters[slot].convention == mir::Convention::Inout);
            }
        } else {
            instruction.op = resolution == sem::Resolution::Constructor ? mir::Op::Construct
                             : resolution == sem::Resolution::Cast      ? mir::Op::Cast
                             : resolution == sem::Resolution::Print     ? mir::Op::Print
                                                                        : mir::Op::Assert;
            if (resolution == sem::Resolution::Constructor) {
                instruction.variant = info(id).target;
            }
            if (resolution == sem::Resolution::Cast) {
                instruction.checked = info(id).target != 1;
            }
            if (instruction.op == mir::Op::Assert && introspected_assert(id, instruction)) {
                return emit(std::move(instruction));
            }
            auto slots = c_.semantics.slots(id, c_.ast.children(id));
            if constexpr (!Context::symbolic) {
                if (resolution == sem::Resolution::Constructor &&
                    c_.semantics.types[info(id).type].kind == sem::TypeKind::Record &&
                    c_.semantics.types.record(info(id).type).columns && slots.size() == 1 &&
                    slots[0]) {
                    return columns_construct(id, node(slots[0]).operand(), instruction.result,
                                             syntax.span);
                }
            }
            for (size_t i = 0; i < slots.size(); ++i) {
                auto value = slots[i]
                                 ? node(slots[i]).operand()
                                 : c_.semantics.types.record(info(id).type).fields[i].initializer;
                instruction.operands.push_back(expression(value));
            }
        }
        return finish_call(id, std::move(instruction));
    }
    bool introspected_assert(NodeId id, mir::Instruction& instruction) {
        auto arguments = c_.ast.children(id);
        if (arguments.begin() == arguments.end()) {
            return false;
        }
        auto condition = node(*arguments.begin()).operand();
        auto syntax = node(condition);
        auto comparison =
            syntax.kind == NodeKind::Binary &&
            (syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual ||
             syntax.op == TokenKind::Less || syntax.op == TokenKind::LessEqual ||
             syntax.op == TokenKind::Greater || syntax.op == TokenKind::GreaterEqual);
        if (!comparison) {
            return false;
        }
        auto operand = type(syntax.lhs());
        if (!operand || operand != type(syntax.rhs())) {
            return false;
        }
        auto kind = program_.types[operand].kind;
        if (kind != Program::TypeKind::Integer && kind != Program::TypeKind::Float &&
            kind != Program::TypeKind::Bool && kind != Program::TypeKind::Char) {
            return false;
        }
        auto lhs = expression(syntax.lhs());
        auto rhs = expression(syntax.rhs());
        auto op = binary_operator(syntax.op);
        instruction.binary = op;
        instruction.operands = {binary(op, lhs, rhs, type(condition), syntax.span, true), lhs, rhs};
        std::string text(c_.sources.text(syntax.span));
        if (text.size() > 200) {
            auto end = size_t{200};
            while (end && (static_cast<unsigned char>(text[end]) & 0xc0) == 0x80) {
                --end;
            }
            text = text.substr(0, end) + "...";
        }
        std::replace(text.begin(), text.end(), '\n', ' ');
        instruction.text = std::move(text);
        return true;
    }
    mir::LocalId materialize(meta::ConstantId id, SourceSpan span) {
        if (!semantic_.const_function && !semantic_.has_static_regions &&
            !semantic_.dependent_metadata) {
            auto& state = c_.metaprogramming;
            if (state.report.instructions >= state.limits.instructions) {
                throw meta::Failure(span, "constant materialization instruction limit exceeded");
            }
            ++state.report.instructions;
        }
        const auto& value = c_.metaprogramming[id];
        auto lowered_type = context_.type(value.type);
        auto kind = c_.semantics.types[value.type].kind;
        if (meta::static_map_type(c_.semantics.types, value.type)) {
            if constexpr (Context::symbolic) {
                return constant(lowered_type, id.value, span);
            } else {
                auto global = context_.instances.static_map_storage(id);
                auto pointer = [&](uint32_t field) {
                    auto storage = program_.globals[global.value].type;
                    auto array = program_.types.record(storage).fields[field].type;
                    auto element = program_.types.array(array).element;
                    mir::Instruction address;
                    address.op = mir::Op::Address;
                    address.place = projected({global, {}}, mir::ProjectionKind::Field, field);
                    address.span = span;
                    address.result = temporary(program_.types.pointer(array, false), span);
                    auto base = emit(std::move(address));
                    mir::Instruction cast;
                    cast.op = mir::Op::Raw;
                    cast.raw = cfg::RawOp::CastConst;
                    cast.element_type = {array.value};
                    cast.target_type = {element.value};
                    cast.operands = {base};
                    cast.span = span;
                    cast.result = temporary(program_.types.pointer(element, false), span);
                    return emit(std::move(cast));
                };
                mir::Instruction make;
                make.op = mir::Op::Construct;
                make.span = span;
                auto capacity =
                    c_.metaprogramming.text(c_.metaprogramming[value.elements[1]]).size() / 4;
                make.operands = {pointer(0), pointer(1),
                                 constant(context_.type(c_.metaprogramming[value.elements[2]].type),
                                          capacity, span),
                                 materialize(value.elements[2], span)};
                make.result = temporary(lowered_type, span);
                return emit(std::move(make));
            }
        }
        std::vector<mir::LocalId> fields;
        for (auto element : value.elements) {
            fields.push_back(materialize(element, span));
        }
        if (kind == sem::TypeKind::Enum) {
            return variant(lowered_type, static_cast<uint32_t>(value.integer), std::move(fields),
                           span);
        }
        mir::Instruction instruction;
        instruction.span = span;
        instruction.result = temporary(lowered_type, span);
        if (value.type != sem::builtin(mir::Builtin::Bytes) &&
            (kind == sem::TypeKind::Array || kind == sem::TypeKind::Tuple ||
             kind == sem::TypeKind::Record)) {
            instruction.op = mir::Op::Construct;
            instruction.operands = std::move(fields);
        } else {
            instruction.op = mir::Op::Constant;
            instruction.integer = value.type_value ? value.type_value.value : value.integer;
            instruction.floating = value.floating;
            instruction.text = value.text;
            if (value.blob) {
                if constexpr (Context::symbolic) {
                    instruction.blob = value.blob;
                } else {
                    instruction.blob = c_.module.blobs.import(c_.metaprogramming.blobs, value.blob);
                }
            }
        }
        return emit(std::move(instruction));
    }
    mir::LocalId expression(NodeId id) {
        if (!open()) {
            return {};
        }
        if (auto found = c_.semantics.iteration_values.find(id.value);
            found != c_.semantics.iteration_values.end()) {
            return expression(found->second);
        }
        if (auto found = c_.metaprogramming.resolved.find(id.value);
            found != c_.metaprogramming.resolved.end()) {
            return materialize(found->second, node(id).span);
        }
        if (info(id).resolution == sem::Resolution::AssociatedConstant) {
            if constexpr (Context::symbolic) {
                // Produce the unknown value at its expression, including in loops and
                // branches. An entry input could remain live on an unrelated return.
                mir::Instruction query;
                query.op = mir::Op::CompileTimeQuery;
                query.span = node(id).span;
                query.integer = id.value;
                query.result = temporary(type(id), node(id).span);
                return emit(std::move(query));
            } else {
                auto value =
                    c_.collect_state->projected_constant(id, context_.instance.substitutions);
                if (!value) {
                    throw meta::Failure(node(id).span, "associated constant failed to lower");
                }
                return materialize(value, node(id).span);
            }
        }
        if (node(id).kind == NodeKind::Handler) {
            mir::Instruction instruction;
            instruction.op = mir::Op::Construct;
            instruction.span = node(id).span;
            instruction.result = temporary(type(id), node(id).span);
            for (auto capture : c_.ast.children(node(id).captures())) {
                instruction.operands.push_back(expression(node(capture).initializer()));
            }
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::Closure) {
            mir::Instruction instruction;
            instruction.op = mir::Op::Construct;
            instruction.span = node(id).span;
            instruction.result = temporary(type(id), node(id).span);
            const auto& lifted =
                c_.semantics.functions[c_.semantics.types.record(info(id).type).closure.value];
            size_t evidence = 0;
            for (auto capture : c_.ast.children(node(id).captures())) {
                if (c_.semantics.evidence.contains(capture.value)) {
                    const auto& entry = lifted.captured_evidence.at(evidence++);
                    if (entry.region) {
                        instruction.operands.push_back(
                            load(evidence_place(c_.semantics.evidence.at(capture.value).front()),
                                 node(capture).span));
                        continue;
                    }
                    mir::Instruction handler;
                    handler.op = mir::Op::Address;
                    handler.span = node(capture).span;
                    handler.place = evidence_place(c_.semantics.evidence.at(capture.value).front());
                    handler.result = temporary(
                        program_.types.pointer(context_.type(entry.handler), entry.writable, true),
                        node(capture).span);
                    instruction.operands.push_back(emit(std::move(handler)));
                    continue;
                }
                instruction.operands.push_back(expression(node(capture).initializer()));
            }
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::KernelReference) {
            mir::Instruction instruction;
            instruction.op = mir::Op::KernelReference;
            instruction.span = node(id).span;
            instruction.result = temporary(type(id), node(id).span);
            auto function = context_.callee(id);
            if constexpr (Context::symbolic) {
                instruction.integer = function.value;
            } else {
                const auto& kernels = context_.program().entries;
                // A missing entry must fail verification even if the function ID happens
                // to be a valid index for a different kernel with the same signature.
                auto entry = std::find_if(kernels.begin(), kernels.end(), [&](const auto& kernel) {
                    return kernel.function == function;
                });
                instruction.integer = entry - kernels.begin();
            }
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::FunctionValue) {
            mir::Instruction instruction;
            instruction.op = mir::Op::FunctionAddress;
            instruction.span = node(id).span;
            instruction.result = temporary(type(id), node(id).span);
            instruction.callee = context_.callee(id);
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::SizeParameter) {
            if constexpr (Context::symbolic) {
                auto result = temporary(type(id), node(id).span);
                // This is an abstract input, never a sample numeric substitution.
                context_.symbolic_inputs.push_back(result);
                context_.scalar_inputs.push_back({result, sem::ParameterId{info(id).target}});
                return result;
            } else {
                return constant(type(id), context_.size_value(info(id).target), node(id).span);
            }
        }
        auto syntax = node(id);
        if constexpr (Context::symbolic) {
            if (semantic_.const_function && c_.metaprogramming.map_queries.contains(id.value)) {
                mir::Instruction query;
                query.op = mir::Op::CompileTimeQuery;
                query.span = syntax.span;
                query.integer = id.value;
                query.operands.push_back(expression(info(id).receiver));
                for (auto argument : c_.ast.children(id)) {
                    query.operands.push_back(expression(node(argument).operand()));
                }
                query.result = temporary(type(id), syntax.span);
                return emit(std::move(query));
            }
            if (semantic_.dependent_metadata &&
                (info(id).resolution == sem::Resolution::CompileTimeQuery ||
                 info(id).resolution == sem::Resolution::DeferredConstant)) {
                mir::Instruction query;
                query.op = mir::Op::CompileTimeQuery;
                query.span = syntax.span;
                query.integer = id.value;
                query.result = temporary(type(id), syntax.span);
                return emit(std::move(query));
            }
        }
        if (info(id).resolution == sem::Resolution::CompileTimeQuery) {
            mir::Instruction query;
            query.op = mir::Op::CompileTimeQuery;
            query.span = syntax.span;
            query.integer = id.value;
            query.result = temporary(type(id), syntax.span);
            for (auto argument : c_.ast.children(id)) {
                query.operands.push_back(expression(node(argument).operand()));
            }
            return emit(std::move(query));
        }
        if (info(id).resolution == sem::Resolution::ReflectedCasePayload) {
            auto source = place(info(id).receiver);
            auto variant_index = info(id).target;
            auto enum_type = cfg::place_type(program_, function_, source);
            auto payload_type =
                program_.types.enumeration(enum_type).variants[variant_index].payload;
            auto matches = binary(mir::Binary::Equal, place_tag(source, syntax.span),
                                  constant(builtin(mir::Builtin::U32), variant_index, syntax.span),
                                  builtin(mir::Builtin::Bool), syntax.span, false);
            auto result = temporary(type(id), syntax.span);
            auto present = new_block(), absent = new_block(), end = new_block();
            terminate({mir::TermKind::Branch, syntax.span, matches, present, absent});
            current_ = present;
            mir::Instruction address;
            address.op = mir::Op::Address;
            address.span = syntax.span;
            address.place = projected(source, mir::ProjectionKind::Payload, variant_index);
            address.result =
                temporary(program_.types.pointer(payload_type, false, true), syntax.span);
            store({result, {}}, variant(type(id), 1, {emit(std::move(address))}, syntax.span),
                  syntax.span);
            jump(end, syntax.span);
            current_ = absent;
            store({result, {}}, variant(type(id), 0, {}, syntax.span), syntax.span);
            jump(end, syntax.span);
            current_ = end;
            return result;
        }
        if (info(id).resolution == sem::Resolution::ReflectedCaseIndex ||
            info(id).resolution == sem::Resolution::ReflectedCaseName) {
            auto active = place_tag(info(id).receiver, syntax.span);
            if (info(id).resolution == sem::Resolution::ReflectedCaseIndex) {
                mir::Instruction cast;
                cast.op = mir::Op::Cast;
                cast.span = syntax.span;
                cast.operands = {active};
                cast.result = temporary(program_.types.named("Int"), syntax.span);
                return emit(std::move(cast));
            }
            auto result = temporary(builtin(mir::Builtin::String), syntax.span);
            auto end = new_block();
            const auto variants = program_.types.enumeration(type(info(id).receiver)).variants;
            for (uint32_t i = 0; i < variants.size(); ++i) {
                auto selected = new_block(), next = new_block();
                auto matches = binary(mir::Binary::Equal, active,
                                      constant(builtin(mir::Builtin::U32), i, syntax.span),
                                      builtin(mir::Builtin::Bool), syntax.span, false);
                terminate({mir::TermKind::Branch, syntax.span, matches, selected, next});
                current_ = selected;
                mir::Instruction name;
                name.op = mir::Op::Constant;
                name.span = syntax.span;
                name.result = temporary(builtin(mir::Builtin::String), syntax.span);
                name.text = variants[i].name;
                store({result, {}}, emit(std::move(name)), syntax.span);
                jump(end, syntax.span);
                current_ = next;
            }
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
            current_ = end;
            return result;
        }
        if (info(id).resolution == sem::Resolution::BuilderFinish) {
            const auto& builder =
                c_.metaprogramming.builders.at(c_.metaprogramming.builder_uses.at(id.value).value);
            auto move = [&](mir::LocalId local) {
                mir::Instruction instruction;
                instruction.op = mir::Op::Move;
                instruction.span = syntax.span;
                instruction.place = {local, {}};
                instruction.result = temporary(function_.locals[local.value].type, syntax.span);
                return emit(std::move(instruction));
            };
            move(builder.lifetime);
            mir::Instruction construct;
            construct.op = mir::Op::Construct;
            construct.span = syntax.span;
            construct.result = temporary(type(id), syntax.span);
            for (auto local : builder.fields) {
                construct.operands.push_back(move(local));
            }
            return emit(std::move(construct));
        }
        if (info(id).resolution == sem::Resolution::Variant) {
            std::vector<mir::LocalId> fields;
            if (syntax.kind == NodeKind::Call || syntax.kind == NodeKind::Directive) {
                auto arguments = c_.ast.children(id);
                if (syntax.kind == NodeKind::Directive) {
                    arguments = arguments.subspan(2);
                }
                for (auto argument : arguments) {
                    fields.push_back(expression(node(argument).operand()));
                }
            }
            return variant(type(id), info(id).target, std::move(fields), syntax.span);
        }
        if (syntax.kind == NodeKind::Interpolation) {
            return expression(c_.semantics.interpolations.at(id.value));
        }
        if (info(id).constant ||
            (syntax.kind == NodeKind::String || syntax.kind == NodeKind::Bytes)) {
            mir::Instruction instruction;
            instruction.op = mir::Op::Constant;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            instruction.integer = info(id).integer;
            instruction.floating = info(id).floating;
            if (syntax.kind == NodeKind::Floating) {
                // Rounded once from the text to this (instance's) type.
                const auto& types = context_.program().types;
                auto local_type = function_.locals[instruction.result.value].type;
                if (types.floating(local_type)) {
                    cfg::parse_float_literal(c_.sources.text(syntax.span),
                                             cfg::float_format_of(types, local_type),
                                             instruction.floating);
                }
            }
            if ((syntax.kind == NodeKind::String || syntax.kind == NodeKind::Bytes)) {
                instruction.text = c_.atoms.get(syntax.name);
            }
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::SpanReborrow) {
            mir::Instruction instruction;
            instruction.op = mir::Op::SpanReborrow;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            instruction.place = place(syntax.operand());
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::SpanCount) {
            mir::Instruction instruction;
            instruction.op = mir::Op::SpanCount;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            instruction.place = info(syntax.base()).place
                                    ? place(syntax.base())
                                    : mir::Place{expression(syntax.base()), {}};
            return emit(std::move(instruction));
        }
        if (info(id).resolution == sem::Resolution::Await) {
            return await_expression(id);
        }
        if (info(id).resolution == sem::Resolution::Slice) {
            return slice(id, type(id));
        }
        if (info(id).resolution == sem::Resolution::ExtentMake) {
            return extent_make(id);
        }
        if (info(id).resolution == sem::Resolution::ExtentView) {
            return extent_view(id);
        }
        if (info(id).resolution == sem::Resolution::SliceWrite) {
            return slice(syntax.operand(), type(id));
        }
        switch (syntax.kind) {
        case NodeKind::IfExpression:
            return if_value(id);
        case NodeKind::SwitchExpression: {
            auto result = temporary(type(id), syntax.span);
            switch_statement(id, result);
            return result;
        }
        case NodeKind::Type:
        case NodeKind::Name:
        case NodeKind::Member:
        case NodeKind::Index:
            if (info(id).resolution == sem::Resolution::Swizzle) {
                return swizzle(id);
            }
            if (info(id).resolution == sem::Resolution::ColumnRow) {
                return column_gather(id);
            }
            return load(place(id), syntax.span);
        case NodeKind::Call:
            return call(id);
        case NodeKind::GpuNative:
            return gpu_native_value(id);
        case NodeKind::Asm:
        case NodeKind::AsmBlock:
            return asm_value(id);
        case NodeKind::ArrayRepeat: {
            if (info(id).resolution == sem::Resolution::VectorLiteral) {
                return vector_literal(id);
            }
            auto seed = expression(syntax.repeat_value());
            mir::Instruction instruction;
            instruction.op = mir::Op::ArrayRepeat;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            instruction.operands = {seed};
            return emit(std::move(instruction));
        }
        case NodeKind::Array:
            if (auto literal = c_.semantics.collection_literals.find(id.value);
                literal != c_.semantics.collection_literals.end()) {
                return expression(literal->second);
            }
            if (info(id).resolution == sem::Resolution::VectorLiteral) {
                return vector_literal(id);
            }
            [[fallthrough]];
        case NodeKind::Tuple: {
            mir::Instruction instruction;
            instruction.op = mir::Op::Construct;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            for (auto element : c_.ast.children(id)) {
                instruction.operands.push_back(expression(element));
            }
            return emit(std::move(instruction));
        }
        case NodeKind::Unary: {
            if (info(id).resolution == sem::Resolution::Operator) {
                return operator_call(id);
            }
            if (info(id).resolution == sem::Resolution::Lanewise) {
                return lanewise_unary(id);
            }
            if (syntax.op == TokenKind::Star) {
                return load(place(id), syntax.span);
            }
            if (syntax.op == TokenKind::Question) {
                return propagate(id);
            }
            if (syntax.op == TokenKind::Plus) {
                return expression(syntax.operand());
            }
            mir::Instruction instruction;
            instruction.span = syntax.span;
            instruction.result = temporary(type(id), syntax.span);
            if (syntax.op == TokenKind::Consume) {
                instruction.op = mir::Op::Move;
                instruction.place = place(syntax.operand());
            } else if (syntax.op == TokenKind::Amp || syntax.op == TokenKind::Borrow ||
                       syntax.op == TokenKind::Inout) {
                instruction.op = mir::Op::Address;
                instruction.place = borrowed_place(syntax.operand());
            } else {
                instruction.op = mir::Op::Unary;
                instruction.operands = {expression(syntax.operand())};
                instruction.unary = syntax.op == TokenKind::Bang    ? mir::Unary::Not
                                    : syntax.op == TokenKind::Tilde ? mir::Unary::Complement
                                                                    : mir::Unary::Negate;
                instruction.checked = c_.module.overflow_checked;
                instruction.overflow = instruction.unary == mir::Unary::Negate;
            }
            return emit(std::move(instruction));
        }
        case NodeKind::Binary: {
            if (info(id).resolution == sem::Resolution::Operator ||
                info(id).resolution == sem::Resolution::CommutedOperator) {
                return operator_call(id);
            }
            if (syntax.op == TokenKind::AndAnd || syntax.op == TokenKind::OrOr) {
                return logical(id);
            }
            if (syntax.op == TokenKind::QuestionQuestion) {
                return coalesce(id);
            }
            auto lhs = expression(syntax.lhs());
            auto rhs = expression(syntax.rhs());
            if (!open()) {
                return {};
            }
            if (info(id).resolution == sem::Resolution::Lanewise) {
                auto shape = info(id).integer;
                return lanewise(syntax.op, lhs, rhs, shape,
                                type(shape == 2 ? syntax.rhs() : syntax.lhs()), syntax.span);
            }
            bool ordinary = syntax.op != TokenKind::WrapAdd && syntax.op != TokenKind::WrapSub &&
                            syntax.op != TokenKind::WrapMul;
            return binary(binary_operator(syntax.op), lhs, rhs, type(id), syntax.span,
                          c_.module.overflow_checked && ordinary, ordinary);
        }
        default:
            assert(false && "unsupported expression reached lowering");
            return {};
        }
    }
    void provide(NodeId id) {
        auto syntax = node(id);
        push_scope(syntax.span);
        for (auto binding : c_.ast.children(id)) {
            if (!info(binding).target || !open()) {
                continue;
            }
            auto local = this->local(info(binding).target);
            store({local, {}}, expression(node(binding).initializer()), node(binding).span);
            drop_temporaries(node(binding).span);
            bind(local);
        }
        if (open()) {
            block(syntax.body());
        }
        if (open()) {
            cleanup_statement(scopes_.size() - 1, closing(node(syntax.body()).span));
        }
        pop_scope();
    }
    void block(NodeId id, std::optional<SourceSpan> region = {}) {
        push_scope(region.value_or(node(id).span));
        for (auto child : c_.ast.children(id)) {
            if (!open()) {
                break;
            }
            statement(child);
        }
        if (open()) {
            cleanup_statement(scopes_.size() - 1, closing(node(id).span));
        }
        pop_scope();
    }
    void conditional(NodeId id) {
        auto syntax = node(id);
        if (node(syntax.condition()).kind == NodeKind::ConditionList) {
            auto second = new_block(), end = new_block(), fail = new_block();
            push_scope(joined(node(syntax.condition()).span, node(syntax.body()).span));
            conditions(syntax.condition(), fail);
            block(syntax.body());
            if (open()) {
                cleanup_statement(scopes_.size() - 1, closing(node(syntax.body()).span));
                jump(end, syntax.span);
            }
            current_ = fail;
            cleanup(scopes_.size() - 1, syntax.span);
            jump(second, syntax.span);
            pop_scope();
            current_ = second;
            if (syntax.else_body()) {
                statement(syntax.else_body());
            }
            jump(end, syntax.span);
            current_ = end;
            if (info(id).no_completion) {
                terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
            }
            return;
        }
        auto condition = expression(syntax.condition());
        if (!open()) {
            return;
        }
        drop_temporaries(syntax.span);
        auto first = new_block(), second = new_block(), end = new_block();
        terminate({mir::TermKind::Branch, syntax.span, condition, first, second});
        current_ = first;
        block(syntax.body());
        jump(end, syntax.span);
        current_ = second;
        if (syntax.else_body()) {
            statement(syntax.else_body());
        }
        jump(end, syntax.span);
        current_ = end;
        if (info(id).no_completion) {
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
        }
    }
    void while_loop(NodeId id) {
        auto syntax = node(id);
        auto test = new_block(), body = new_block(), end = new_block();
        if constexpr (Context::symbolic) {
            auto found = c_.proofs.bodies.find(context_.declaration.value);
            if (found != c_.proofs.bodies.end()) {
                auto loop = found->second.loops.find(id.value);
                if (loop != found->second.loops.end()) {
                    loop->second.header = test;
                    loop->second.body = body;
                    loop->second.exit = end;
                }
            }
        }
        jump(test, syntax.span);
        current_ = test;
        if (node(syntax.condition()).kind == NodeKind::ConditionList) {
            // Bindings are fresh each iteration; break and continue release them.
            auto fail = new_block();
            loops_.push_back({end, test, scopes_.size(), id});
            push_scope(syntax.span);
            conditions(syntax.condition(), fail);
            jump(body, syntax.span);
            current_ = body;
            block(syntax.body());
            if (open()) {
                cleanup_statement(scopes_.size() - 1, closing(node(syntax.body()).span));
                jump(test, syntax.span);
            }
            current_ = fail;
            cleanup(scopes_.size() - 1, syntax.span);
            jump(end, syntax.span);
            pop_scope();
            loops_.pop_back();
            current_ = end;
            return;
        }
        auto condition = expression(syntax.condition());
        drop_temporaries(syntax.span);
        if (!open()) {
            current_ = body;
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
            current_ = end;
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
            return;
        }
        if (node(syntax.condition()).kind == NodeKind::Boolean &&
            info(syntax.condition()).integer) {
            jump(body, syntax.span);
        } else {
            terminate({mir::TermKind::Branch, syntax.span, condition, body, end});
        }
        current_ = body;
        loops_.push_back({end, test, scopes_.size(), id});
        block(syntax.body());
        jump(test, syntax.span);
        loops_.pop_back();
        current_ = end;
        if (info(id).endless_loop) {
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
        }
    }
    void for_loop(NodeId id) {
        auto syntax = node(id), range = node(syntax.condition());
        auto lower = expression(range.lhs());
        auto upper = expression(range.rhs());
        if (!open()) {
            return;
        }
        auto progress = temporary(type(id), syntax.span);
        store({progress, {}}, lower, syntax.span);
        auto test = new_block(), body = new_block(), step = new_block(), end = new_block();
        if constexpr (Context::symbolic) {
            auto found = c_.proofs.bodies.find(context_.declaration.value);
            if (found != c_.proofs.bodies.end()) {
                auto loop = found->second.loops.find(id.value);
                if (loop != found->second.loops.end()) {
                    loop->second.header = test;
                    loop->second.body = body;
                    loop->second.exit = end;
                    loop->second.progress = progress;
                    loop->second.upper = upper;
                    loop->second.lower = lower;
                    loop->second.binding = cfg::LocalId{info(id).target};
                    loop->second.inclusive = range.op == TokenKind::RangeClosed;
                }
            }
        }
        jump(test, syntax.span);
        current_ = test;
        auto outer_scope = scope_;
        open_scope(syntax.span);
        function_.locals[this->local(info(id).target).value].scope = scope_;
        bool inclusive = range.op == TokenKind::RangeClosed;
        auto condition = binary(inclusive ? mir::Binary::LessEqual : mir::Binary::Less, progress,
                                upper, builtin(mir::Builtin::Bool), range.span, false);
        terminate({mir::TermKind::Branch, syntax.span, condition, body, end});
        current_ = body;
        store({this->local(info(id).target), {}}, progress, syntax.span);
        loops_.push_back({end, step, scopes_.size(), id});
        block(syntax.body());
        jump(step, syntax.span);
        loops_.pop_back();
        current_ = step;
        // Never increment the maximum endpoint of an inclusive range.
        if (inclusive) {
            auto increment = new_block();
            auto last = binary(mir::Binary::Equal, progress, upper, builtin(mir::Builtin::Bool),
                               syntax.span, false);
            terminate({mir::TermKind::Branch, syntax.span, last, end, increment});
            current_ = increment;
        }
        auto one = constant(type(id), 1, syntax.span);
        // The symbolic body checks the same bound that keeps the native
        // increment from wrapping. The remaining loop goals use its linear sum.
        auto value =
            binary(mir::Binary::Add, progress, one, type(id), syntax.span, Context::symbolic);
        store({progress, {}}, value, syntax.span);
        jump(test, syntax.span);
        scope_ = outer_scope;
        current_ = end;
    }
    // Test patterns without moving so a failed alternative leaves the subject intact.
    // Only the chosen arm transfers parts; guarded owned arms copy them.
    static constexpr uint64_t consume_mode = 0, inout_mode = 2;
    struct Subject {
        mir::LocalId value;
        mir::Place place;
        uint64_t mode = consume_mode;
    };
    Subject match_subject(NodeId expression_id, uint64_t mode) {
        Subject subject;
        subject.mode = mode;
        subject.value = expression(expression_id);
        subject.place = {subject.value, {}};
        if (mode != consume_mode) {
            subject.place.projections.push_back({mir::ProjectionKind::Dereference, 0, {}});
        }
        return subject;
    }
    static mir::Place projected(mir::Place place, mir::ProjectionKind kind, uint32_t field) {
        place.projections.push_back({kind, field, {}});
        return place;
    }
    bool refutable(NodeId id) const {
        const auto& syntax = node(id);
        switch (syntax.kind) {
        case NodeKind::PatternWildcard:
        case NodeKind::PatternBinding:
            return false;
        case NodeKind::PatternField:
            return refutable(syntax.operand());
        case NodeKind::PatternRest:
            return false;
        case NodeKind::PatternConstructor:
            if (c_.semantics.types[info(id).type].kind == sem::TypeKind::Enum) {
                return true;
            }
            [[fallthrough]];
        case NodeKind::PatternTuple:
            return std::any_of(c_.ast.children(id).begin(), c_.ast.children(id).end(),
                               [&](NodeId child) { return refutable(child); });
        default:
            return true;
        }
    }
    mir::LocalId scalar_at(const mir::Place& place, SourceSpan span) {
        if (place.projections.empty() && place.base.is_local()) {
            return place.base.local();
        }
        return load(place, span);
    }
    void branch(mir::LocalId condition, mir::BlockId fail, SourceSpan span) {
        if (!open()) {
            return;
        }
        auto next = new_block();
        terminate({mir::TermKind::Branch, span, condition, next, fail});
        current_ = next;
    }
    void test_pattern(NodeId id, const mir::Place& place, mir::BlockId fail) {
        const auto syntax = node(id);
        auto span = syntax.span;
        auto t = type(id);
        auto boolean = builtin(mir::Builtin::Bool);
        switch (syntax.kind) {
        case NodeKind::PatternLiteral: {
            auto value = scalar_at(place, span);
            auto literal = node(syntax.operand());
            if (literal.kind == NodeKind::String) {
                mir::Instruction text;
                text.op = mir::Op::Constant;
                text.span = span;
                text.result = temporary(t, span);
                text.text = c_.atoms.get(literal.name);
                auto expected = emit(std::move(text));
                auto view = [&](mir::LocalId local) {
                    mir::Instruction address;
                    address.op = mir::Op::Address;
                    address.span = span;
                    address.place = {local, {}};
                    address.result = temporary(program_.types.pointer(t, false, true), span);
                    return emit(std::move(address));
                };
                mir::Instruction call;
                call.op = mir::Op::Call;
                call.span = span;
                call.callee = context_.callee(id);
                call.operands = {view(value), view(expected)};
                call.result = temporary(boolean, span);
                branch(emit(std::move(call)), fail, span);
                return;
            }
            auto same = binary(mir::Binary::Equal, value, constant(t, info(id).integer, span),
                               boolean, span, false);
            branch(same, fail, span);
            return;
        }
        case NodeKind::PatternRange: {
            auto value = scalar_at(place, span);
            auto low = constant(t, info(syntax.lhs()).integer, span);
            branch(binary(mir::Binary::GreaterEqual, value, low, boolean, span, false), fail, span);
            auto high = constant(t, info(syntax.rhs()).integer, span);
            auto op =
                syntax.op == TokenKind::RangeOpen ? mir::Binary::Less : mir::Binary::LessEqual;
            branch(binary(op, value, high, boolean, span, false), fail, span);
            return;
        }
        case NodeKind::PatternConstructor: {
            auto payload = place;
            if (c_.semantics.types[info(id).type].kind == sem::TypeKind::Enum) {
                auto selected = place.projections.empty() && place.base.is_local()
                                    ? tag(place.base.local(), span)
                                    : place_tag(place, span);
                auto variant = info(id).target;
                auto same = binary(mir::Binary::Equal, selected,
                                   constant(builtin(mir::Builtin::U32), variant, span), boolean,
                                   span, false);
                branch(same, fail, span);
                payload = projected(place, mir::ProjectionKind::Payload, variant);
            }
            auto parts = c_.ast.children(id);
            for (uint32_t i = 0; i < parts.size(); ++i) {
                auto part = parts[i];
                auto slot = i;
                if (node(part).kind == NodeKind::PatternField) {
                    slot = info(part).target;
                    part = node(part).operand();
                }
                if (refutable(part)) {
                    test_pattern(part, projected(payload, mir::ProjectionKind::Field, slot), fail);
                }
            }
            return;
        }
        case NodeKind::PatternTuple: {
            auto parts = c_.ast.children(id);
            for (uint32_t i = 0; i < parts.size(); ++i) {
                if (refutable(parts[i])) {
                    test_pattern(parts[i], projected(place, mir::ProjectionKind::Field, i), fail);
                }
            }
            return;
        }
        default:
            return;
        }
    }
    void pattern_bindings(NodeId id, std::vector<mir::LocalId>& locals) const {
        if (node(id).kind == NodeKind::PatternField) {
            pattern_bindings(node(id).operand(), locals);
            return;
        }
        if (node(id).kind == NodeKind::PatternBinding) {
            mir::LocalId local{info(id).target};
            if (std::find(locals.begin(), locals.end(), local) == locals.end()) {
                locals.push_back(local);
            }
            return;
        }
        for (auto child : c_.ast.children(id)) {
            pattern_bindings(child, locals);
        }
    }
    void bind_in_place(NodeId id, const mir::Place& place, uint64_t mode) {
        const auto& syntax = node(id);
        if (syntax.kind == NodeKind::PatternBinding) {
            mir::LocalId local{info(id).target};
            if (mode == consume_mode) {
                store({local, {}}, load(place, syntax.span), syntax.span);
                return;
            }
            mir::Instruction address;
            address.op = mir::Op::Address;
            address.span = syntax.span;
            address.place = place;
            address.result = temporary(function_.locals[local.value].type, syntax.span);
            store({local, {}}, emit(std::move(address)), syntax.span);
            return;
        }
        auto parts = pattern_fields(id);
        auto base = place;
        if (syntax.kind == NodeKind::PatternConstructor &&
            c_.semantics.types[info(id).type].kind == sem::TypeKind::Enum) {
            base = projected(place, mir::ProjectionKind::Payload, info(id).target);
        }
        for (uint32_t i = 0; i < parts.size(); ++i) {
            if (parts[i]) {
                bind_in_place(parts[i], projected(base, mir::ProjectionKind::Field, i), mode);
            }
        }
    }
    std::span<const NodeId> pattern_fields(NodeId id) const {
        if (node(id).kind == NodeKind::PatternConstructor) {
            return c_.semantics.patterns.at(id.value).fields;
        }
        return c_.ast.children(id);
    }
    // Complete transfer, never partial moves. Declaration cleanup follows written
    // binding order; matching leftovers are registered after arm bindings as before.
    void extract(NodeId id, mir::LocalId value, bool declaration = false) {
        if (!id) {
            bind(value);
            return;
        }
        const auto syntax = node(id);
        auto span = syntax.span;
        if (syntax.kind == NodeKind::PatternBinding) {
            auto local = this->local(info(id).target);
            if (local != value) {
                store({local, {}}, value, span);
            }
            if (declaration) {
                bind(local);
            }
            return;
        }
        if (syntax.kind != NodeKind::PatternConstructor && syntax.kind != NodeKind::PatternTuple) {
            bind(value);
            return;
        }
        if (syntax.kind == NodeKind::PatternConstructor &&
            c_.semantics.patterns.at(id.value).preserve_owner) {
            bind(value);
            bind_in_place(id, {value, {}}, consume_mode);
            if (declaration) {
                std::vector<mir::LocalId> bound;
                pattern_bindings(id, bound);
                for (auto local : bound) {
                    bind(local);
                }
            }
            return;
        }
        auto parts = pattern_fields(id);
        auto aggregate = function_.locals[value.value].type;
        const bool enumeration = c_.semantics.types[info(id).type].kind == sem::TypeKind::Enum;
        if (enumeration) {
            aggregate = program_.types.enumeration(aggregate).variants[info(id).target].payload;
        }
        auto fields = program_.types.record(aggregate).fields;
        std::vector<mir::LocalId> outputs;
        for (uint32_t i = 0; i < parts.size(); ++i) {
            outputs.push_back(
                parts[i] && node(parts[i]).kind == NodeKind::PatternBinding
                    ? this->local(info(parts[i]).target)
                    : temporary(fields[i].type, parts[i] ? node(parts[i]).span : span));
        }
        if (enumeration) {
            unpack(value, info(id).target, outputs, span);
        } else {
            mir::Instruction unpacked;
            unpacked.op = mir::Op::Unpack;
            unpacked.span = span;
            unpacked.operands = {value};
            unpacked.outputs = outputs;
            emit(std::move(unpacked));
        }
        if (declaration && syntax.kind == NodeKind::PatternConstructor) {
            for (auto child : c_.ast.children(id)) {
                if (node(child).kind == NodeKind::PatternRest) {
                    for (uint32_t i = 0; i < parts.size(); ++i) {
                        if (!parts[i]) {
                            extract({}, outputs[i], true);
                        }
                    }
                } else {
                    auto slot = info(child).target;
                    extract(parts[slot], outputs[slot], true);
                }
            }
        } else {
            for (uint32_t i = 0; i < parts.size(); ++i) {
                extract(parts[i], outputs[i], declaration);
            }
        }
    }
    void bind_alternative(NodeId id, const Subject& subject, bool copy) {
        if (subject.mode != consume_mode || copy) {
            bind_in_place(id, subject.place, subject.mode);
            return;
        }
        const auto& syntax = node(id);
        if (syntax.kind == NodeKind::PatternBinding) {
            mir::Instruction moved;
            moved.op = mir::Op::Move;
            moved.span = syntax.span;
            moved.place = subject.place;
            moved.result = temporary(function_.locals[subject.value.value].type, syntax.span);
            store({this->local(info(id).target), {}}, emit(std::move(moved)), syntax.span);
        } else if (syntax.kind == NodeKind::PatternConstructor ||
                   syntax.kind == NodeKind::PatternTuple) {
            std::vector<mir::LocalId> bound;
            pattern_bindings(id, bound);
            if (!bound.empty()) {
                extract(id, subject.value);
            }
        }
    }
    void drop_temporaries_since(size_t mark, SourceSpan span, mir::LocalId keep = {}) {
        drop_range(mark, span, keep);
        temporaries_.resize(std::min(mark, temporaries_.size()));
    }
    uint32_t result_case(std::span<const NodeId> alternatives) const {
        std::optional<uint32_t> found;
        for (auto alternative : alternatives) {
            const auto& syntax = node(alternative);
            if (syntax.kind != NodeKind::PatternConstructor ||
                c_.semantics.types[info(alternative).type].kind != sem::TypeKind::Enum ||
                c_.semantics.types.enumeration(info(alternative).type).family !=
                    mir::EnumFamily::Result ||
                (found && *found != info(alternative).target)) {
                return 2;
            }
            found = info(alternative).target;
        }
        return found ? *found : 2;
    }
    void switch_statement(NodeId id, mir::LocalId result = {}) {
        auto syntax = node(id);
        auto subject_mark = temporaries_.size();
        auto saved_match = std::exchange(out_matched_, syntax.operand());
        auto subject = match_subject(syntax.operand(), info(id).integer);
        out_matched_ = saved_match;
        // `switch f(out x)`: an `.ok` arm knows the call filled x.
        auto pending = take_out(syntax.operand());
        if (pending && (subject.value != pending->result || info(id).integer != consume_mode)) {
            commit_unmatched(*pending, syntax.span);
            pending.reset();
        }
        if (!open()) {
            return;
        }
        // The switch node spans its keyword; its lexical region covers every arm.
        auto region = syntax.span;
        for (auto arm_id : c_.ast.children(id)) {
            region = joined(region, node(node(arm_id).body()).span);
        }
        push_scope(region);
        // The subject and its temporaries (such as the hidden local of `switch borrow
        // make()`) live through the arms and are released at every exit from them.
        bool registered = false;
        for (size_t i = subject_mark; i < temporaries_.size(); ++i) {
            scopes_.back().push_back(temporaries_[i]);
            registered |= temporaries_[i] == subject.value;
        }
        temporaries_.resize(subject_mark);
        if (!registered) {
            scopes_.back().push_back(subject.value);
        }
        auto end = new_block();
        for (auto arm_id : c_.ast.children(id)) {
            auto arm = node(arm_id);
            auto alternatives = c_.ast.children(arm_id);
            auto body = new_block();
            std::vector<std::pair<mir::BlockId, mir::BlockId>> matched; // (bind, retry)
            if (alternatives.empty()) {
                jump(body, arm.span);
                current_ = new_block();
            } else {
                for (auto alternative : alternatives) {
                    auto retry = new_block(), bind_block = new_block();
                    test_pattern(alternative, subject.place, retry);
                    jump(bind_block, arm.span);
                    matched.push_back({bind_block, retry});
                    current_ = retry;
                }
            }
            auto next = current_;
            push_scope(node(arm.body()).span);
            std::vector<mir::LocalId> bound;
            if (!alternatives.empty()) {
                pattern_bindings(alternatives[0], bound);
            }
            for (auto local : bound) {
                bind(local);
            }
            bool guarded = bool(arm.pattern_guard());
            for (size_t i = 0; i < matched.size(); ++i) {
                current_ = matched[i].first;
                bind_alternative(alternatives[i], subject, guarded);
                if (guarded) {
                    auto mark = temporaries_.size();
                    auto condition = expression(arm.pattern_guard());
                    if (!open()) {
                        continue;
                    }
                    drop_temporaries_since(mark, arm.span, condition);
                    auto rejected = new_block();
                    terminate({mir::TermKind::Branch, arm.span, condition, body, rejected});
                    current_ = rejected;
                    cleanup(scopes_.size() - 1, arm.span);
                    jump(matched[i].second, arm.span);
                } else {
                    jump(body, arm.span);
                }
            }
            current_ = body;
            if (pending) {
                auto outcome = result_case(alternatives);
                if (outcome == 0) {
                    for (const auto& place : pending->places) {
                        out_commit(place, pending->result, arm.span);
                    }
                } else if (outcome != 1) {
                    commit_unmatched(*pending, arm.span);
                }
            }
            if (result) {
                branch_into(result, arm.body());
            } else {
                block(arm.body());
            }
            if (open()) {
                cleanup_statement(scopes_.size() - 1, closing(node(arm.body()).span));
                jump(end, arm.span);
            }
            pop_scope();
            current_ = next;
        }
        if (open()) {
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
        }
        current_ = end;
        if (info(id).no_completion) {
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
        }
        cleanup_statement(scopes_.size() - 1, closing(syntax.span));
        pop_scope();
    }
    void conditions(NodeId id, mir::BlockId fail) {
        auto items = node(id).kind == NodeKind::ConditionList ? c_.ast.children(id)
                                                              : std::span<const NodeId>(&id, 1);
        for (auto item : items) {
            if (!open()) {
                return;
            }
            auto mark = temporaries_.size();
            if (node(item).kind != NodeKind::PatternTest) {
                auto condition = expression(item);
                drop_temporaries_since(mark, node(item).span, condition);
                branch(condition, fail, node(item).span);
                continue;
            }
            // `if case .ok = f(out x)`: the test's success edge knows the call filled x.
            NodeId lhs = node(item).lhs();
            bool ok_test = result_case(std::span<const NodeId>(&lhs, 1)) == 0 &&
                           info(item).integer == consume_mode;
            auto saved_match = std::exchange(out_matched_, ok_test ? node(item).rhs() : NodeId{});
            auto subject = match_subject(node(item).rhs(), info(item).integer);
            out_matched_ = saved_match;
            auto pending = take_out(node(item).rhs());
            if (pending && subject.value != pending->result) {
                commit_unmatched(*pending, node(item).span);
                pending.reset();
            }
            if (!open()) {
                return;
            }
            // The subject and its temporaries live as long as the condition's bindings.
            for (size_t i = mark; i < temporaries_.size(); ++i) {
                scopes_.back().push_back(temporaries_[i]);
            }
            temporaries_.resize(mark);
            test_pattern(node(item).lhs(), subject.place, fail);
            if (pending) {
                for (const auto& place : pending->places) {
                    out_commit(place, pending->result, node(item).span);
                }
            }
            std::vector<mir::LocalId> bound;
            pattern_bindings(node(item).lhs(), bound);
            for (auto local : bound) {
                bind(local);
            }
            bind_alternative(node(item).lhs(), subject, false);
        }
    }
    void guard_statement(NodeId id) {
        auto syntax = node(id);
        auto fail = new_block();
        // A cleanup-only level holds what the conditions create until all of them hold;
        // afterwards it joins the enclosing block, so bindings live to its end.
        scopes_.emplace_back();
        scope_levels_.push_back(scope_);
        conditions(syntax.condition(), fail);
        auto success = current_;
        current_ = fail;
        cleanup(scopes_.size() - 1, syntax.span);
        auto created = std::move(scopes_.back());
        scopes_.pop_back();
        scope_levels_.pop_back();
        block(syntax.else_body());
        if (open()) {
            terminate({mir::TermKind::Unreachable, syntax.span, {}, {}, {}});
        }
        current_ = success;
        for (auto& action : created) {
            scopes_.back().push_back(action);
        }
    }
    // RHS values are materialized before any destination expression. Each leaf is
    // an ordinary assignment with a fresh access lifetime; no addresses are hoisted.
    void assign_tuple(NodeId assignment, NodeId target, mir::LocalId value) {
        if (!open()) {
            return;
        }
        const auto syntax = node(target);
        if (syntax.kind == NodeKind::Tuple) {
            auto fields = program_.types.record(function_.locals[value.value].type).fields;
            mir::Instruction unpacked;
            unpacked.op = mir::Op::Unpack;
            unpacked.span = syntax.span;
            unpacked.operands = {value};
            for (const auto& field : fields) {
                unpacked.outputs.push_back(temporary(field.type, syntax.span));
            }
            auto outputs = unpacked.outputs;
            emit(std::move(unpacked));
            auto children = c_.ast.children(target);
            for (size_t i = 0; i < children.size(); ++i) {
                assign_tuple(assignment, children[i], outputs[i]);
            }
            return;
        }
        if (syntax.kind == NodeKind::Name && c_.atoms.get(syntax.name) == "_") {
            return;
        }
        auto mark = temporaries_.size();
        if (info(target).resolution == sem::Resolution::SubscriptSet) {
            subscript_assignment(assignment, value, target);
        } else if (info(target).resolution == sem::Resolution::Swizzle) {
            auto base = syntax.base();
            if (late_access(base)) {
                prepare(base);
            }
            swizzle_write(place(base), target, value);
        } else {
            if (late_access(target)) {
                prepare(target);
            }
            store(place(target), value, syntax.span);
        }
        drop_temporaries_since(mark, syntax.span);
    }
    void statement(NodeId id) {
        auto outer = std::move(temporaries_);
        auto outer_hidden = std::move(hidden_);
        auto outer_statement = statement_;
        statement_ = ++statements_;
        temporaries_.clear();
        hidden_.clear();
        statement_impl(id);
        if (open()) {
            drop_temporaries(node(id).span);
        }
        temporaries_ = std::move(outer);
        hidden_ = std::move(outer_hidden);
        statement_ = outer_statement;
    }
    // A binding whose value may hold views keeps the statement's borrowed temporaries
    // alive as long as itself: registered first, they are destroyed right after it.
    void extend_hidden(NodeId binding) {
        if (hidden_.empty() || !c_.semantics.types.scoped(info(binding).type)) {
            return;
        }
        for (auto local : hidden_) {
            auto found = std::find(temporaries_.begin(), temporaries_.end(), local);
            if (found != temporaries_.end()) {
                temporaries_.erase(found);
                bind(local);
            }
        }
        hidden_.clear();
    }
    void statement_impl(NodeId id) {
        auto syntax = node(id);
        if (syntax.kind == NodeKind::Constant) {
            return;
        }
        if ((syntax.modifiers & CompileTime) &&
            (syntax.kind == NodeKind::If || syntax.kind == NodeKind::For)) {
            const auto& expansion = c_.metaprogramming.expansions.at(id.value);
            if (syntax.kind == NodeKind::If) {
                for (auto body : expansion.bodies) {
                    if (node(body).kind == NodeKind::Block) {
                        block(body);
                    } else {
                        statement(body);
                    }
                }
            } else {
                auto end = new_block();
                for (auto body : expansion.bodies) {
                    auto next = new_block();
                    loops_.push_back({end, next, scopes_.size(), id});
                    block(body);
                    jump(next, syntax.span);
                    loops_.pop_back();
                    current_ = next;
                }
                jump(end, syntax.span);
                current_ = end;
            }
            return;
        }

        if (syntax.kind == NodeKind::ProofBlock ||
            (syntax.kind == NodeKind::Binding && (syntax.modifiers & Ghost))) {
            if constexpr (Context::symbolic) {
                auto found = c_.proofs.bodies.find(context_.declaration.value);
                if (found != c_.proofs.bodies.end()) {
                    auto statement = found->second.source_checkpoints.find(id.value);
                    if (statement != found->second.source_checkpoints.end()) {
                        found->second.checkpoints.push_back(
                            {current_,
                             static_cast<uint32_t>(
                                 function_.blocks[current_.value].instructions.size()),
                             statement->second});
                    }
                }
            }
            return;
        }
        switch (syntax.kind) {
        case NodeKind::Binding: {
            if (auto cached = c_.semantics.column_iteration_bindings.find(id.value);
                cached != c_.semantics.column_iteration_bindings.end() &&
                (Context::symbolic ||
                 !c_.semantics.column_iteration_views.at(cached->second.value).enabled)) {
                break;
            }
            if (auto found = c_.metaprogramming.builders.find(id.value);
                found != c_.metaprogramming.builders.end()) {
                const auto& builder = found->second;
                store({builder.lifetime, {}}, constant(builtin(mir::Builtin::Bool), 1, syntax.span),
                      syntax.span);
                bind(builder.lifetime);
                for (auto local : builder.fields) {
                    bind(local);
                }
                break;
            }
            if (!syntax.initializer()) {
                if (info(id).target && info(id).type) {
                    extend_hidden(id);
                    bind(this->local(info(id).target));
                }
                break;
            }
            auto initializer = expression(syntax.initializer());
            if (!open()) {
                break;
            }
            extend_hidden(id);
            if (auto pattern = syntax.binding_pattern()) {
                auto mode = info(id).integer;
                if (mode == consume_mode) {
                    extract(pattern, initializer, true);
                } else {
                    bind(initializer);
                    auto place = projected({initializer, {}}, mir::ProjectionKind::Dereference, 0);
                    bind_in_place(pattern, place, mode);
                    std::vector<mir::LocalId> bound;
                    pattern_bindings(pattern, bound);
                    for (auto local : bound) {
                        bind(local);
                    }
                }
            } else {
                store({this->local(info(id).target), {}}, initializer, syntax.span);
                bind(this->local(info(id).target));
            }
            break;
        }
        case NodeKind::Assign: {
            if (node(syntax.lhs()).kind == NodeKind::Tuple) {
                auto value = expression(syntax.rhs());
                assign_tuple(id, syntax.lhs(), value);
                break;
            }
            if (info(id).resolution == sem::Resolution::Operator) {
                compound_operator(id);
                break;
            }
            if (info(syntax.lhs()).resolution == sem::Resolution::SubscriptSet) {
                subscript_assignment(id);
                break;
            }
            if (info(syntax.lhs()).resolution == sem::Resolution::ColumnRow) {
                column_scatter(syntax.lhs(), syntax.rhs(), syntax.span);
                break;
            }
            if (info(syntax.lhs()).resolution == sem::Resolution::Swizzle ||
                info(id).resolution == sem::Resolution::Lanewise) {
                auto target = syntax.lhs();
                bool swizzled = info(target).resolution == sem::Resolution::Swizzle;
                auto vector = swizzled ? node(target).base() : target;
                mir::LocalId value;
                bool late = late_access(vector);
                if (late) {
                    prepare(vector);
                    value = expression(syntax.rhs());
                }
                auto destination = place(vector);
                if (!late) {
                    value = expression(syntax.rhs());
                }
                if (syntax.op != TokenKind::Equal) {
                    auto previous = swizzled ? swizzle_read(destination, target)
                                             : load(destination, syntax.span);
                    value = lanewise(syntax.op, previous, value, info(id).integer, type(target),
                                     syntax.span);
                }
                if (swizzled) {
                    swizzle_write(destination, target, value);
                } else {
                    store(std::move(destination), value, syntax.span);
                }
                break;
            }
            // Compute indices and raw addresses once. Collection borrows start
            // after the RHS, and its inout calls finish before any target load.
            bool late = late_access(syntax.lhs());
            mir::Place destination;
            if (late) {
                prepare(syntax.lhs());
            } else {
                destination = place(syntax.lhs());
            }
            auto value = expression(syntax.rhs());
            if (late) {
                destination = place(syntax.lhs());
            }
            if (syntax.op != TokenKind::Equal) {
                auto previous = load(destination, syntax.span);
                value =
                    binary(binary_operator(syntax.op), previous, value, type(syntax.lhs()),
                           syntax.span, c_.module.overflow_checked && !wrapping_operator(syntax.op),
                           !wrapping_operator(syntax.op));
            }
            store(std::move(destination), value, syntax.span);
            break;
        }
        case NodeKind::ExpressionStatement:
            if (info(id).resolution == sem::Resolution::ImplicitReturn) {
                return_value(syntax.operand(), syntax.span);
                break;
            }
            expression(syntax.operand());
            break;
        case NodeKind::Return:
            if (syntax.modifiers & Become) {
                tail_return(syntax.operand(), syntax.span);
                break;
            }
            return_value(syntax.operand(), syntax.span);
            break;
        case NodeKind::Yield: {
            // The element moves out; the statement's other temporaries end first, so
            // nothing of this statement is held while the generator is suspended.
            auto value = expression(syntax.operand());
            if (!open()) {
                break;
            }
            drop_temporaries(syntax.span, value);
            exchange_contexts(true, syntax.span);
            mir::Instruction produce;
            produce.op = mir::Op::CoroutineYield;
            produce.span = syntax.span;
            produce.operands = {value};
            emit(std::move(produce));
            auto resume = new_block();
            suspend(resume, syntax.span, true);
            current_ = resume;
            break;
        }
        case NodeKind::Block:
            block(id);
            break;
        case NodeKind::Defer:
            if (c_.semantics.suspension_exchanges.contains(id.value)) {
                exchanges_.emplace_back(scopes_.size(), id);
            } else {
                scopes_.back().push_back(id);
            }
            break;
        case NodeKind::Unsafe:
            block(syntax.body());
            break;
        case NodeKind::ExtentBlock:
            block(c_.semantics.extent_expansions.at(id.value), syntax.span);
            break;
        case NodeKind::Scratch:
            block(c_.semantics.scratch_expansions.at(id.value), syntax.span);
            break;
        case NodeKind::Provide:
            if (auto found = c_.semantics.provide_expansions.find(id.value);
                found != c_.semantics.provide_expansions.end()) {
                block(found->second);
            } else {
                provide(id);
            }
            break;
        case NodeKind::If:
            conditional(id);
            break;
        case NodeKind::While:
            while_loop(id);
            break;
        case NodeKind::For:
            if (auto expanded = c_.semantics.iteration_bodies.find(id.value);
                expanded != c_.semantics.iteration_bodies.end()) {
                block(expanded->second, syntax.span);
            } else {
                for_loop(id);
            }
            break;
        case NodeKind::Switch:
            switch_statement(id);
            break;
        case NodeKind::Guard:
            guard_statement(id);
            break;
        case NodeKind::Select:
            select_statement(id);
            break;
        case NodeKind::Break:
        case NodeKind::Continue: {
            auto target = std::find_if(loops_.rbegin(), loops_.rend(), [&](const Loop& loop) {
                return loop.syntax.value == info(id).target;
            });
            // A copy: cleanup may lower deferred loops, which grow loops_.
            auto loop = target != loops_.rend() ? *target : loops_.back();
            drop_temporaries(syntax.span);
            cleanup(loop.scope_depth, syntax.span);
            jump(syntax.kind == NodeKind::Break ? loop.stop : loop.next, syntax.span);
            break;
        }
        default:
            assert(false && "unsupported statement reached lowering");
            break;
        }
    }

    static mir::LocalOrigin local_origin(std::string_view name) {
        if (name.empty()) {
            return mir::LocalOrigin::Temporary;
        }
        return name.front() == '$' || name.find('.') != std::string_view::npos || name == "_"
                   ? mir::LocalOrigin::Synthesized
                   : mir::LocalOrigin::Source;
    }
    void finish_scopes() {
        for (size_t i = 1; i < function_.locals.size(); ++i) {
            auto& local = function_.locals[i];
            if (!local.scope && local.origin != mir::LocalOrigin::Temporary) {
                local.scope = mir::ScopeId{1};
            }
        }
    }
    void lower_body() {
        if (function_.external) {
            return;
        }
        for (const auto& entry : semantic_.evidence) {
            if (!entry.row) {
                continue;
            }
            row_placeholder_ = entry.local;
            if constexpr (!Context::symbolic) {
                row_local_ = entry.local;
                for (auto& slot : sem::concrete_evidence(c_.semantics, semantic_,
                                                         context_.instance.substitutions)) {
                    if (slot.row_member) {
                        row_slots_.push_back(slot);
                    }
                }
            }
        }
        for (size_t i = 1; i < semantic_.locals.size(); ++i) {
            if (i == row_local_) {
                for (const auto& slot : row_slots_) {
                    function_.locals.push_back(
                        {"evidence." + std::string(c_.atoms.get(node(slot.syntax).name)) + "." +
                             c_.semantics.protocols[slot.effect.value].name,
                         context_.type(slot.type),
                         semantic_.locals[i].span,
                         slot.convention == mir::Convention::Inout,
                         true,
                         slot.convention,
                         false,
                         {},
                         mir::LocalOrigin::Parameter});
                }
                continue;
            }
            auto& local = semantic_.locals[i];
            auto name = std::string(c_.atoms.get(local.name));
            auto origin = local.parameter ? mir::LocalOrigin::Parameter : local_origin(name);
            function_.locals.push_back({std::move(name),
                                        context_.type(local.type),
                                        local.span,
                                        local.mutable_local,
                                        local.parameter,
                                        local.convention,
                                        local.single_initialization,
                                        {},
                                        origin});
        }
        function_.blocks.emplace_back();
        current_ = new_block();
        push_scope(function_.span);
        for (uint32_t i = 1; i <= function_.parameters.size(); ++i) {
            function_.locals[i].scope = scope_;
            if (function_.locals[i].convention == mir::Convention::Owned) {
                scopes_.back().push_back(mir::LocalId{i});
            }
        }
        if (semantic_.coroutine()) {
            // The unstarted frame suspends before running anything; dropping it
            // only destroys its parameters.
            // Its shape decides the step value and what each resume takes (cfg::step_tag).
            auto kind = semantic_.coroutine_kind();
            auto step = step_value(semantic_);
            auto slot = sem::resume_slot(c_.semantics, kind, semantic_.answer);
            function_.coroutine = cfg::CoroutineInfo<TypeId>{context_.type(semantic_.result),
                                                             context_.type(step),
                                                             slot ? context_.type(slot) : TypeId{},
                                                             {},
                                                             kind};
            auto body = new_block();
            suspend(body, function_.span);
            current_ = body;
        }
        if (!semantic_.capture_locals.empty()) {
            mir::Instruction unpack;
            unpack.op = mir::Op::Unpack;
            unpack.span = function_.span;
            unpack.operands = {mir::LocalId{1}};
            for (auto capture : semantic_.capture_locals) {
                unpack.outputs.push_back(this->local(capture));
                bind(this->local(capture));
                function_.locals[this->local(capture).value].origin = mir::LocalOrigin::Capture;
            }
            emit(std::move(unpack));
        }
        for (const auto& handler : semantic_.root_handlers) {
            auto span = node(handler.call).span;
            store({this->local(handler.local), {}}, expression(handler.call), span);
            drop_temporaries(span);
            bind(this->local(handler.local));
        }
        if (semantic_.global_initializer()) {
            for (auto global : semantic_.initialized_globals) {
                if (!open()) {
                    break;
                }
                auto g = global.value;
                if (c_.semantics.globals[g].external || c_.semantics.globals[g].zeroed) {
                    continue;
                }
                auto id = c_.semantics.global_declarations[g];
                // Only the preceding global enters each initializer block, allowing static
                // initialization to evaluate and remove each one independently.
                auto segment = new_block();
                jump(segment, node(id).span);
                current_ = segment;
                if constexpr (!Context::symbolic) {
                    c_.global_segments[g] = segment;
                }
                statement_ = ++statements_;
                auto value = expression(node(id).initializer());
                mir::Instruction publish;
                publish.op = mir::Op::GlobalInit;
                publish.span = node(id).span;
                publish.place = {mir::GlobalId{g}, {}};
                publish.operands = {value};
                emit(std::move(publish));
                drop_temporaries(node(id).span);
            }
        } else if (semantic_.enum_bits) {
            auto span = function_.span;
            mir::Instruction bits;
            bits.op = mir::Op::Raw;
            bits.raw = cfg::RawOp::EnumBits;
            bits.span = span;
            bits.element_type = {function_.locals[1].type.value};
            bits.target_type = {function_.result.value};
            bits.operands = {load({mir::LocalId{1}, {}}, span)};
            bits.result = temporary(function_.result, span);
            auto value = emit(std::move(bits));
            drop_temporaries(span, value);
            cleanup(0, span);
            terminate({mir::TermKind::Return, span, value, {}, {}});
        } else {
            block(node(semantic_.syntax).body());
        }
        if (open()) {
            if (function_.result != builtin(mir::Builtin::Void) && semantic_.has_static_regions) {
                std::vector<bool> visited(function_.blocks.size());
                std::vector<mir::BlockId> pending{mir::BlockId{1}};
                while (!pending.empty()) {
                    auto block = pending.back();
                    pending.pop_back();
                    if (!block || visited[block.value]) {
                        continue;
                    }
                    visited[block.value] = true;
                    auto terminator = function_.blocks[block.value].terminator;
                    if (terminator.kind == mir::TermKind::Jump ||
                        terminator.kind == mir::TermKind::Branch) {
                        pending.push_back(terminator.first);
                    }
                    if (terminator.kind == mir::TermKind::Branch) {
                        pending.push_back(terminator.second);
                    }
                }
                if (visited[current_.value]) {
                    c_.diagnostics.error(
                        "E0208", function_.span,
                        "expanded function can reach the end without returning a value");
                }
            }
            cleanup_statement(0, closing(function_.span));
            if (!open()) {
                return;
            }
            if (unit_closure()) {
                // A closure returning `()` may end without `return`.
                auto value = unit_value(function_.span);
                temporaries_.clear();
                terminate({mir::TermKind::Return, function_.span, value, {}, {}});
                return;
            }
            terminate({function_.result == builtin(mir::Builtin::Void) ? mir::TermKind::Return
                                                                       : mir::TermKind::Unreachable,
                       function_.span,
                       {},
                       {},
                       {}});
        }
    }

  public:
    Lowerer(Compilation& c, Context& context)
        : c_(c), semantic_(context.semantic()), function_(context.function()), context_(context),
          program_(context.program()) {}
    void run() {
        lower_body();
        if (!function_.external) {
            finish_scopes();
        }
    }
};
} // namespace
cfg::Function<sem::TypeId>
detail::lower_constant_body(Compilation& compilation, sem::FunctionId declaration,
                            const std::unordered_map<uint32_t, sem::FunctionId>& calls) {
    auto& semantics = compilation.semantics;
    std::deque<cfg::Function<sem::TypeId>> functions(semantics.functions.size());
    std::vector<cfg::FunctionId> definitions;
    std::vector<std::vector<std::pair<cfg::LocalId, sem::ParameterId>>> scalar_inputs(
        functions.size());
    for (uint32_t i = 0; i < functions.size(); ++i) {
        definitions.push_back(cfg::FunctionId{i});
        const auto& source = semantics.functions[i];
        auto& target = functions[i];
        target.name = source.qualified_name;
        target.span = source.span;
        target.result = source.result;
        target.external = i != declaration.value;
        target.variadic = source.variadic;
        target.stdcall = source.stdcall;
        for (const auto& parameter : source.parameters) {
            target.parameters.push_back(
                {parameter.name, parameter.label, parameter.type, parameter.convention});
        }
        for (const auto& slot : sem::concrete_evidence(semantics, source, {})) {
            target.parameters.push_back({slot.region   ? std::string("evidence.region")
                                         : slot.effect ? sem::evidence_name(semantics, slot.effect)
                                                       : std::string("evidence.row"),
                                         "_", slot.type, slot.convention});
        }
    }
    detail::AnalysisProgram program{semantics.types, functions, definitions, scalar_inputs,
                                    semantics.globals};
    detail::AnalysisContext context{program, semantics, declaration, {}, {}};
    for (auto [node, target] : calls) {
        context.calls[node] = cfg::FunctionId{target.value};
    }
    Lowerer(compilation, context).run();
    if (cfg::AvailabilityChecker(program, functions[declaration.value], compilation.diagnostics,
                                 std::move(context.symbolic_inputs))
            .run()) {
        cfg::InitializationChecker(program, functions[declaration.value], compilation.diagnostics,
                                   true)
            .run();
    }
    return std::move(functions[declaration.value]);
}
namespace {
bool healthy(const sem::Module& semantics, sem::FunctionId id) {
    const auto& function = semantics.functions[id.value];
    if (function.poisoned || function.body_errors || !function.body_checked) {
        return false;
    }
    // A checked body declares its parameters as locals 1..n (after the placeholder); a
    // body marked checked without being checked (after an error) cannot be analyzed.
    if (function.locals.size() <= function.parameters.size()) {
        return false;
    }
    for (auto call : function.calls) {
        const auto& info = semantics.info[call.value];
        if (!info.target || info.target >= semantics.functions.size() ||
            semantics.functions[info.target].poisoned) {
            return false;
        }
    }
    return true;
}
} // namespace
std::vector<bool> analyzed_functions(const Compilation& compilation) {
    const auto& semantics = compilation.semantics;
    const auto& trusted = compilation.trusted_modules;
    bool everything = std::find(trusted.begin(), trusted.end(), true) == trusted.end();
    std::vector<bool> result(semantics.functions.size(), everything);
    if (everything) {
        return result;
    }
    std::vector<uint32_t> work;
    auto reach = [&](uint32_t function) {
        if (function && function < result.size() && !result[function]) {
            result[function] = true;
            work.push_back(function);
        }
    };
    // Roots: what a trusted module's earlier analysis does not cover. Expansions and
    // registered tests depend on the program, and frames take their residency from
    // analyzed coroutines. Verified bodies of trusted modules are analyzed where calls
    // reach them; verification itself never trusts modules (driver).
    for (uint32_t i = 1; i < semantics.functions.size(); ++i) {
        const auto& function = semantics.functions[i];
        auto file = function.syntax ? compilation.ast[function.syntax].span.file : FileId{};
        auto module = file && file.value < compilation.file_scopes.size()
                          ? compilation.file_scopes[file.value].module.value
                          : 0;
        if (module >= trusted.size() || !trusted[module] || function.expansion_origin ||
            function.coroutine()) {
            reach(i);
        }
    }
    reach(semantics.main.value);
    for (auto initializer : semantics.initializers) {
        reach(initializer.value);
    }
    for (const auto& test : semantics.tests) {
        if (test.registered) {
            reach(test.function.value);
            reach(test.entry.value);
        }
    }
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        for (auto call : semantics.functions[function].calls) {
            auto target = semantics.info[call.value].target;
            reach(target);
            if (auto impl = semantics.gpu_overrides.find(target);
                impl != semantics.gpu_overrides.end()) {
                reach(impl->second.value);
            }
        }
    }
    return result;
}
// A guaranteed tail call cannot retain operands in the departing frame. Such
// operands are user errors (E0298); other malformed tail calls are compiler errors.
static bool tail_calls_valid(Compilation& compilation, const detail::AnalysisProgram& program,
                             const detail::AnalysisProgram::Function& body) {
    auto problems = cfg::tail_call_problems(program, body, false);
    for (const auto& problem : problems) {
        if (problem.kind != cfg::TailViolation::Root) {
            compilation.diagnostics.error("E0901", problem.span,
                                          "invalid control-flow graph: " + problem.message);
            continue;
        }
        Diagnostic diagnostic{Severity::Error,
                              "E0298",
                              "a tail call argument names storage that ends before the call",
                              problem.span,
                              {},
                              {"the caller's frame is gone while the callee runs; only places "
                               "reached through the caller's borrowing or inout parameters, or "
                               "globals, outlive it"},
                              {}};
        if (problem.local && problem.local.value < body.locals.size()) {
            const auto& local = body.locals[problem.local.value];
            if (local.name.starts_with("$borrow")) {
                diagnostic.message = "a computed value lent to a tail call ends before the call";
                diagnostic.notes.push_back("bind it in a caller of this function and pass it "
                                           "through a borrowing parameter");
            } else if (local.parameter) {
                diagnostic.labels.push_back(
                    {local.span, "this owned parameter ends before the call"});
            } else if (!local.name.empty() && local.span.end) {
                diagnostic.labels.push_back({local.span, "this local ends before the call"});
            } else {
                diagnostic.message = "a tail call argument names a value of the departing frame";
            }
        }
        compilation.diagnostics.emit(std::move(diagnostic));
    }
    return problems.empty();
}
// A staged template has no CFG from which to infer whether it stores a
// view into an inout argument. For concrete calls that need this proof,
// prepare the same cached expansion that instance lowering will use.
static std::unordered_map<uint32_t, sem::FunctionId>
staged_borrow_definitions(Compilation& c, const std::vector<bool>& analyzed) {
    std::unordered_map<uint32_t, sem::FunctionId> definitions;
    auto& sem = c.semantics;
    // Only visit existing callers. Do not recursively instantiate a new
    // call graph ahead of the instance depth check.
    for (size_t i = 1; i < analyzed.size() && c.ok(); ++i) {
        if (!analyzed[i] || sem.functions[i].staged) {
            continue;
        }
        for (auto call : sem.functions[i].calls) {
            const auto& info = sem.info[call.value];
            const auto& target = sem.functions[info.target];
            if (!target.staged || target.unsafe || target.reference_active ||
                info.resolution != sem::Resolution::Function ||
                !std::ranges::any_of(target.parameters,
                                     [&](const auto& p) {
                                         return cfg::exclusive(p.convention) &&
                                                sem.types.scoped(p.type);
                                     }) ||
                std::ranges::any_of(info.arguments, [&](auto a) {
                    return a.type ? sem.types.symbolic(a.type) : bool(a.size.parameter);
                })) {
                continue;
            }
            check_cancelled(c.options.cancel);
            // Expansion grows the node info table. Do not borrow its arguments.
            auto arguments = info.arguments;
            for (auto& argument : arguments) {
                argument = sem.types.erase_brands(sem.types.substitute(argument, {}));
            }
            auto definition =
                c.collect_state->expand(sem::FunctionId{info.target}, arguments, c.ast[call].span);
            if (!c.ok()) {
                return {};
            }
            definitions.emplace(call.value, definition);
        }
    }
    return definitions;
}

void analyze_bodies(Compilation& compilation) {
    auto& semantics = compilation.semantics;
    compilation.analysis_scope = analyzed_functions(compilation);
    auto staged = staged_borrow_definitions(compilation, compilation.analysis_scope);
    staged.insert(compilation.proofs.staged_calls.begin(), compilation.proofs.staged_calls.end());
    if (compilation.analysis_scope.size() != semantics.functions.size()) {
        compilation.analysis_scope = analyzed_functions(compilation);
    }
    auto& bodies = semantics.bodies;
    bodies.clear();
    bodies.resize(semantics.functions.size());
    semantics.body_definitions.clear();
    semantics.body_generic_calls.clear();
    for (uint32_t i = 0; i < bodies.size(); ++i) {
        semantics.body_definitions.push_back(cfg::FunctionId{i});
    }
    semantics.body_scalar_inputs.clear();
    semantics.body_scalar_inputs.resize(semantics.functions.size());
    detail::AnalysisProgram program{semantics.types, bodies, semantics.body_definitions,
                                    semantics.body_scalar_inputs, semantics.globals};
    auto signature = [&](const sem::Function& source, const sem::Substitution& substitutions) {
        detail::AnalysisProgram::Function result;
        result.name = source.qualified_name;
        result.symbol = source.symbol;
        result.span = source.span;
        result.result = semantics.types.substitute(source.result, substitutions);
        result.unsafe = source.unsafe;
        result.borrow_contract =
            sem::effective_borrow_contract(semantics.types, source, substitutions);
        result.disjoint_result = source.disjoint_result;
        result.partition_summary = !source.staged && !source.dependent_metadata;
        result.external = source.external || source.staged || bool(source.requirement) ||
                          source.primitive != sem::Primitive::None || bool(source.polls) ||
                          bool(source.group_expansion) || source.unbuilt;
        result.variadic = source.variadic;
        result.stdcall = source.stdcall;
        for (auto parameter : source.parameters) {
            result.parameters.push_back({parameter.name, parameter.label,
                                         semantics.types.substitute(parameter.type, substitutions),
                                         parameter.convention});
        }
        for (const auto& slot : sem::concrete_evidence(semantics, source, substitutions)) {
            result.parameters.push_back({slot.region   ? std::string("evidence.region")
                                         : slot.effect ? sem::evidence_name(semantics, slot.effect)
                                                       : std::string("evidence.row"),
                                         "_", slot.type, slot.convention});
        }
        if (!substitutions.empty()) {
            cfg::specialize_body_contract(semantics.types, result, result.result);
        }
        if (source.coroutine()) {
            // Callers see the frame; analyses map its fields to the parameters.
            result.coroutine =
                cfg::CoroutineInfo<sem::TypeId>{result.result, {}, {}, {}, source.coroutine_kind()};
        }
        return result;
    };
    const auto& analyzed = compilation.analysis_scope;
    compilation.scope_statistics.functions = semantics.functions.size() - 1;
    compilation.scope_statistics.analyzed = std::count(analyzed.begin() + 1, analyzed.end(), true);
    for (uint32_t i = 1; i < semantics.functions.size(); ++i) {
        bodies[i] = signature(semantics.functions[i], {});
        if (auto result = semantics.functions[i].opaque_result) {
            // Analyze the producer's actual exit, keeping every call prototype public.
            bodies[i].result = semantics.types.opaque(result).implementation;
        }
        if (semantics.functions[i].coroutine()) {
            // The body produces the output; calls elsewhere produce the frame.
            bodies[i].result = semantics.functions[i].output;
        }
        // Outside the body scope a function is opaque, like a declaration.
        if (!analyzed[i]) {
            bodies[i].external = true;
        }
    }
    bool healthy_only = !compilation.ok();
    for (uint32_t i = 1; i < semantics.functions.size() &&
                         (compilation.ok() || compilation.options.recovery == Recovery::Continue);
         ++i) {
        check_cancelled(compilation.options.cancel);
        if (bodies[i].external) {
            continue;
        }
        if (healthy_only && !healthy(semantics, sem::FunctionId{i})) {
            continue;
        }
        detail::AnalysisContext context{program, semantics, sem::FunctionId{i}, {}, {}};
        // A call gets its checked, substituted signature. The callee body is
        // checked separately against its own contract, never against these arguments.
        for (auto call : semantics.functions[i].calls) {
            const auto& info = semantics.info[call.value];
            const auto& callee = semantics.functions[info.target];
            sem::Substitution substitutions;
            for (size_t p = 0; p < callee.generics.size(); ++p) {
                substitutions[callee.generics[p].value] = info.arguments[p];
            }
            auto prototype = signature(callee, substitutions);
            prototype.external = true;
            context.calls[call.value] = cfg::FunctionId{static_cast<uint32_t>(bodies.size())};
            bodies.push_back(std::move(prototype));
            if (!info.arguments.empty()) {
                semantics.body_generic_calls.emplace(static_cast<uint32_t>(bodies.size() - 1),
                                                     call);
            }
            if (compilation.proofs.executables.contains(info.target)) {
                compilation.proofs.call_arguments.emplace(static_cast<uint32_t>(bodies.size() - 1),
                                                          info.arguments);
            }
            auto definition = info.target;
            if (callee.staged) {
                if (auto found = staged.find(call.value); found != staged.end()) {
                    definition = found->second.value;
                }
            }
            semantics.body_definitions.push_back(cfg::FunctionId{definition});
        }
        for (auto call : semantics.functions[i].callable_calls) {
            const auto& info = semantics.info[call.value];
            auto contract = semantics.types.dynamic(info.callable_contract);
            auto callable = semantics.types.function(contract.callable_signature);
            detail::AnalysisProgram::Function prototype;
            prototype.name = "callable signature";
            prototype.external = true;
            prototype.unsafe = callable.unsafe;
            prototype.span = compilation.ast[call].span;
            prototype.result = callable.result;
            prototype.parameters.push_back({"self", "_", semantics.info[info.receiver.value].type,
                                            cfg::call_convention(contract.call_mode)});
            for (size_t p = 0; p < callable.parameters.size(); ++p) {
                prototype.parameters.push_back(
                    {"", "_", callable.parameters[p], callable.convention(p)});
            }
            prototype.borrow_contract = cfg::receiver_contract(callable);
            auto id = cfg::FunctionId{static_cast<uint32_t>(bodies.size())};
            context.calls[call.value] = id;
            bodies.push_back(std::move(prototype));
            semantics.body_definitions.push_back(id);
        }
        Lowerer(compilation, context).run();
        if (semantics.functions[i].const_function) {
            const auto& function = semantics.functions[i];
            if (function.result != sem::builtin(mir::Builtin::Void) &&
                !meta::constant_capable(semantics.types, function.result, true)) {
                compilation.diagnostics.error("E0351", function.span,
                                              "const function result is not constant-capable");
            }
            for (const auto& parameter : function.parameters) {
                if (parameter.convention == cfg::Convention::Inout ||
                    !meta::constant_capable(semantics.types, parameter.type, true)) {
                    compilation.diagnostics.error(
                        "E0351", function.span,
                        "const functions require owned or borrowing ConstValue inputs");
                }
            }
            for (const auto& local : semantics.functions[i].locals) {
                if (local.type && !meta::constant_capable(semantics.types, local.type, true)) {
                    compilation.diagnostics.error("E0351", local.span,
                                                  "const function local is not constant-capable");
                }
            }
            for (const auto& block : bodies[i].blocks) {
                for (const auto& instruction : block.instructions) {
                    bool readonly_borrow = false;
                    if (instruction.op == cfg::Op::Address && instruction.result &&
                        instruction.result.value < bodies[i].locals.size()) {
                        auto type = bodies[i].locals[instruction.result.value].type;
                        if (semantics.types[type].kind == sem::TypeKind::Reference) {
                            auto pointer = semantics.types.pointer(type);
                            readonly_borrow =
                                !pointer.writable &&
                                meta::constant_capable(semantics.types, pointer.element, true);
                        }
                    }
                    if ((!meta::pure_operation(instruction.op, instruction.raw) &&
                         !readonly_borrow) ||
                        instruction.place.base.is_global()) {
                        compilation.diagnostics.error(
                            "E0351", instruction.span,
                            "operation is unavailable in a pure const function");
                    }
                }
            }
        }
        semantics.body_scalar_inputs[i] = std::move(context.scalar_inputs);
        if (!tail_calls_valid(compilation, program, bodies[i])) {
            continue;
        }
        if (cfg::AvailabilityChecker(program, bodies[i], compilation.diagnostics,
                                     std::move(context.symbolic_inputs))
                .run()) {
            cfg::InitializationChecker(program, bodies[i], compilation.diagnostics, true).run();
        }
    }
    if (compilation.ok()) {
        cfg::bind_call_accesses(program);
    }
}
namespace {
bool append_view_refinements(Compilation& compilation, detail::AnalysisProgram& program) {
    auto& semantics = compilation.semantics;
    // Conditional conformances use the extension's isolated archetypes. Recheck
    // the already typed CFG under those bounds, including every callee prototype;
    // no AST replay and no mutation of the original generic declaration's bounds.
    size_t refinement_work = 0;
    for (const auto& refinement : semantics.view_refinements) {
        const auto& original = semantics.bodies[refinement.function.value];
        if (original.external || refinement.substitution.empty() ||
            original.borrow_contract.referents_only(0)) {
            continue;
        }
        auto budget = [&](size_t work) {
            refinement_work += work;
            check_cancelled(compilation.options.cancel);
            if (refinement_work > 1048576) {
                compilation.diagnostics.error("E0252", refinement.span,
                                              "ViewIterator refinement work exceeds 1048576");
                return false;
            }
            return true;
        };
        if (!budget(original.locals.size() + original.parameters.size() + original.blocks.size())) {
            return false;
        }
        auto substitute = [&](auto& body, cfg::FunctionId definition) {
            auto type = [&](sem::TypeId id) {
                return id ? semantics.types.substitute(id, refinement.substitution) : id;
            };
            body.result = type(body.result);
            for (auto& parameter : body.parameters) {
                parameter.type = type(parameter.type);
            }
            for (auto& local : body.locals) {
                local.type = type(local.type);
            }
            if (definition.value < semantics.functions.size() &&
                semantics.functions[definition.value].iterator_next &&
                body.borrow_contract.contains(0) && !body.borrow_contract.referents_only(0) &&
                semantics.types.view_iterator(body.parameters[0].type)) {
                body.borrow_contract.referent_sources.insert(
                    body.borrow_contract.referent_sources.begin(), 0);
            }
            cfg::specialize_body_contract(semantics.types, body, body.result);
        };
        auto body = original;
        substitute(body, cfg::FunctionId{refinement.function.value});
        std::unordered_map<uint32_t, cfg::FunctionId> callees;
        for (auto& block : body.blocks) {
            for (auto& instruction : block.instructions) {
                if (!budget(1)) {
                    return false;
                }
                for (auto* operand : {&instruction.element_type, &instruction.target_type}) {
                    if (*operand) {
                        operand->value =
                            semantics.types
                                .substitute(sem::TypeId{operand->value}, refinement.substitution)
                                .value;
                    }
                }
                if (!instruction.callee) {
                    continue;
                }
                auto [entry, inserted] =
                    callees.emplace(instruction.callee.value, cfg::FunctionId{});
                if (inserted) {
                    const auto& source = semantics.bodies[instruction.callee.value];
                    if (!budget(source.parameters.size() + source.locals.size() + 1)) {
                        return false;
                    }
                    auto prototype = source;
                    auto definition = semantics.body_definitions[instruction.callee.value];
                    substitute(prototype, definition);
                    prototype.external = true;
                    prototype.blocks.clear();
                    entry->second = cfg::FunctionId{static_cast<uint32_t>(semantics.bodies.size())};
                    semantics.bodies.push_back(std::move(prototype));
                    semantics.body_definitions.push_back(definition);
                }
                instruction.callee = entry->second;
            }
        }
        semantics.body_definitions.push_back(cfg::FunctionId{refinement.function.value});
        program.borrow_refinements.emplace(static_cast<uint32_t>(semantics.bodies.size()),
                                           refinement.span);
        semantics.bodies.push_back(std::move(body));
        auto scalar_inputs = semantics.body_scalar_inputs[refinement.function.value];
        semantics.body_scalar_inputs.resize(semantics.bodies.size());
        semantics.body_scalar_inputs.back() = std::move(scalar_inputs);
    }
    return true;
}
} // namespace
void analyze_borrows(Compilation& compilation) {
    detail::AnalysisProgram program{compilation.semantics.types, compilation.semantics.bodies,
                                    compilation.semantics.body_definitions,
                                    compilation.semantics.body_scalar_inputs,
                                    compilation.semantics.globals};
    if (!append_view_refinements(compilation, program)) {
        return;
    }
    cfg::bind_call_accesses(program);
    detail::BorrowTypes types(program.types, program.functions, program.globals);
    detail::BorrowProgram borrows{types,
                                  program.functions,
                                  program.definitions,
                                  program.scalar_inputs,
                                  program.globals,
                                  std::move(program.borrow_refinements)};
    cfg::borrow::Limits limits{compilation.options.borrow_limits};
    limits.cancel = compilation.options.cancel;
    limits.jobs = worker_count(compilation.options.jobs);
    cfg::check_borrows(borrows, compilation.diagnostics, nullptr, limits);
}
void lower(Compilation& compilation) {
    detail::Instances instances(compilation);
    instances.prepare();
    if (!compilation.ok()) {
        return;
    }
    compilation.global_segments.assign(compilation.semantics.globals.size(), {});
    for (const auto& instance : instances.instances) {
        // Frame poll adapters are generated complete by instantiation.
        if (compilation.semantics.functions[instance.declaration.value].polls) {
            continue;
        }
        detail::ConcreteContext context{compilation, instances, instance};
        Lowerer(compilation, context).run();
    }
    if (compilation.ok()) {
        mir::rebuild_initializer(compilation.module);
    }
    if (compilation.ok() && mir::layout_coroutines(compilation.module, compilation.diagnostics)) {
        instances.check_layouts(true);
    }
    if (compilation.ok()) {
        cfg::bind_call_accesses(compilation.module);
    }
}
} // namespace yugo
