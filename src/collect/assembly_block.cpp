#include "asm_dialect.h"
#include "collect.h"
#include "yugo/cfg/arm64_asm.h"
#include "yugo/cfg/x86_asm.h"
#include <bit>
#include <bitset>
#include <cstdlib>

// Structured asm blocks. Collect expands a block (its const regions and fragments) into one
// linear instruction list and prints that list into a cfg::AsmBlock: text segments, operand
// placeholders and one source span per line. Nothing here encodes or allocates registers.
// A declared register is an operand LLVM assigns; the instruction table says what each
// instruction reads and writes, which is enough to protect inputs and derive the options.
//
// Memory forms depend on the architecture. Mnemonics, register classes, views, operand
// words and spellings come from the target's AsmDialect (asm_dialect.h).
namespace yugo::detail {
namespace {
constexpr uint32_t pinned_register = UINT32_MAX;
// Bounds on what one block may expand to.
constexpr uint32_t line_limit = 4096, label_limit = 1024, fragment_depth_limit = 64;
}

struct Collector::AsmExpansion {
    struct Register {
        std::string name;
        AsmRegisterClass kind = AsmRegisterClass::None;
        // Index into block.operands, or pinned_register with the physical number in `pin`.
        uint32_t operand = pinned_register;
        uint8_t pin = 0;
        // The dialect's code for the view a bare use prints, or 0 when a use must write one.
        char view = 0;
        bool writable = false;
        bool written = false;
        bool warned = false;
        // A scratch operand returns to the pool when the scope that declared it closes.
        bool pooled = false;
        // The address of a ReadSpan: a store may not use it as its base.
        bool read_only = false;
    };
    enum class Kind : uint8_t { Register, Label };
    struct Entry {
        Kind kind = Kind::Register;
        uint32_t index = 0;
    };
    struct Scope {
        std::unordered_map<uint32_t, Entry> names;
        std::unordered_map<uint32_t, uint32_t> labels;
        std::vector<uint32_t> declared;
    };
    struct Label {
        std::string name;
        int64_t line = -1; // Emitted line of the definition; -1 while only referenced.
        uint32_t alias = 0;
        uint32_t step = 0; // The step the label precedes.
    };
    struct LabelUse {
        uint32_t label, segment, line;
        SourceSpan span;
        // The Label operand of the typed step, patched with the target once it is known.
        uint32_t step_operand;
    };

    Collector& c;
    const AsmDialect& dialect;
    NodeId root;
    cfg::AsmBlock block;
    std::vector<sem::Module::AsmSource> sources;
    std::vector<Register> registers;
    std::vector<Scope> scopes;
    // Scopes below the floor belong to the caller of the fragment being expanded.
    size_t floor = 0;
    std::vector<uint32_t> free_general, free_vector, free_wide;
    std::unordered_map<uint32_t, uint32_t> implicit;
    std::vector<Label> labels{Label{}};
    std::vector<LabelUse> uses;
    std::vector<NodeId> fragments;
    std::string pending;
    uint32_t offset = 0, lines = 0;
    bool pending_label = false;
    std::vector<SourceSpan> loop_spans; // One per block.loops entry: its label.
    bool sets_flags = false, loads = false, stores = false, failed = false;

    AsmExpansion(Collector& collector, const AsmDialect& dialect, NodeId id)
        : c(collector), dialect(dialect), root(id) {}
    std::string class_name(AsmRegisterClass kind) const {
        return std::string(kind == AsmRegisterClass::General ? "general" : "vector") + " (`" +
               std::string(dialect.class_word(kind)) + "`)";
    }

    void error(SourceSpan span, std::string code, std::string message,
               std::vector<std::string> notes = {}, std::vector<FixIt> fixes = {}) {
        failed = true;
        c.c_.diagnostics.emit({Severity::Error,
                               std::move(code),
                               std::move(message),
                               span,
                               {},
                               std::move(notes),
                               std::move(fixes)});
    }

    // ---- Printing ----
    void flush() {
        if (!pending.empty()) {
            auto size = static_cast<uint32_t>(pending.size());
            block.segments.push_back({std::move(pending), cfg::asm_no_operand, 0, offset});
            offset += size;
            pending.clear();
        }
    }
    void text(std::string_view piece) {
        pending += piece;
    }
    void placeholder(uint32_t operand, char modifier) {
        flush();
        block.segments.push_back({{}, operand, modifier, offset});
        ++offset;
    }
    bool begin_line(SourceSpan span) {
        if (lines == line_limit) {
            error(span, "E0860",
                  "an asm block expands to at most " + std::to_string(line_limit) + " lines");
            return false;
        }
        if (lines) {
            text("\n");
        }
        block.line_spans.push_back(span);
        ++lines;
        return true;
    }

    // ---- Scopes, registers and slots ----
    const Entry* find(Atom name) const {
        for (size_t i = scopes.size(); i > floor; --i) {
            if (auto found = scopes[i - 1].names.find(name.value);
                found != scopes[i - 1].names.end()) {
                return &found->second;
            }
        }
        return nullptr;
    }
    bool top_level() const {
        return scopes.size() == 1 && fragments.empty();
    }
    uint32_t add_operand(cfg::AsmOperand operand, sem::Module::AsmSource source) {
        block.operands.push_back(operand);
        sources.push_back(source);
        return static_cast<uint32_t>(block.operands.size() - 1);
    }
    uint32_t scratch(AsmRegisterClass kind, bool wide) {
        auto& pool = kind == AsmRegisterClass::General ? free_general
                     : wide                            ? free_wide
                                                       : free_vector;
        if (!pool.empty()) {
            auto operand = pool.back();
            pool.pop_back();
            return operand;
        }
        return add_operand({cfg::AsmDirection::Scratch, {}, kind, wide}, {});
    }
    bool declare(Atom name, SourceSpan span, Register reg) {
        if (scopes.back().names.contains(name.value)) {
            error(span, "E0862", "'" + c.name(name) + "' is already declared in this asm scope");
            return false;
        }
        reg.name = c.name(name);
        registers.push_back(std::move(reg));
        auto index = static_cast<uint32_t>(registers.size() - 1);
        scopes.back().names[name.value] = {Kind::Register, index};
        scopes.back().declared.push_back(index);
        return true;
    }
    void open_scope() {
        scopes.emplace_back();
    }
    void close_scope() {
        auto scope = std::move(scopes.back());
        scopes.pop_back();
        for (auto index : scope.declared) {
            const auto& reg = registers[index];
            if (reg.pooled) {
                (reg.kind == AsmRegisterClass::General ? free_general
                 : reg.view == 'y'                     ? free_wide
                                                       : free_vector)
                    .push_back(reg.operand);
            }
        }
        // A label that is still only referenced may be defined further out.
        for (auto [name, id] : scope.labels) {
            if (labels[id].line >= 0) {
                continue;
            }
            if (scopes.size() <= floor) {
                continue; // Reported when the uses are resolved.
            }
            auto& outer = scopes.back().labels;
            if (auto found = outer.find(name); found != outer.end()) {
                labels[id].alias = found->second;
            } else {
                outer.emplace(name, id);
            }
        }
    }
    AsmRegisterClass class_of(sem::TypeId type) {
        auto& types = c.sem_.types;
        if (!type) {
            return AsmRegisterClass::None;
        }
        if (types.integer(type) || types[type].kind == sem::TypeKind::Pointer ||
            type == c.builtin(mir::Builtin::Bool)) {
            return AsmRegisterClass::General;
        }
        // A span of scalars enters as the address of its first element.
        if (types[type].kind == sem::TypeKind::Span) {
            auto element = types.span(type).element;
            return types.integer(element) || types.floating(element) ? AsmRegisterClass::General
                                                                     : AsmRegisterClass::None;
        }
        if (types.floating(type) || c.vector_lanes(type)) {
            return AsmRegisterClass::Vector;
        }
        return AsmRegisterClass::None;
    }
    // The optimizer is told what the block may touch. Memory a span hands in counts even if
    // no instruction happens to use it.
    bool note_span(sem::TypeId type) {
        if (c.sem_.types[type].kind != sem::TypeKind::Span) {
            return false;
        }
        bool writable = c.sem_.types.span(type).writable;
        (writable ? stores : loads) = true;
        return !writable;
    }
    char default_view(sem::TypeId type, AsmRegisterClass kind) {
        auto& types = c.sem_.types;
        AsmValueShape shape{kind, false, 0};
        if (kind == AsmRegisterClass::General) {
            shape.wide =
                type != c.builtin(mir::Builtin::Bool) &&
                (types[type].kind == sem::TypeKind::Pointer ||
                 types[type].kind == sem::TypeKind::Span || types.numeric(type).bits == 64);
        } else if (types.floating(type)) {
            shape.float_precision = types.numeric(type).precision;
        }
        if (is_x86(dialect.architecture())) {
            if (auto lanes = c.vector_lanes(type)) {
                const auto& array = types.array(lanes);
                if (array.count.value * types.numeric(array.element).bits == 256) {
                    block.uses_ymm = true;
                    return 'y';
                }
            } else if (types.integer(type)) {
                auto bits = types.numeric(type).bits;
                return bits == 8 ? 'b' : bits == 16 ? 'w' : bits == 32 ? 'd' : 'q';
            }
        }
        return dialect.natural_view(shape);
    }
    AsmRegisterClass written_class(const Node& declaration) {
        auto word = c.name(declaration.label);
        auto kind = dialect.register_class(word);
        if (kind == AsmRegisterClass::None) {
            error(declaration.span, "E0862",
                  "unknown register class '" + word + "'; write " +
                      std::string(dialect.class_help()));
        }
        return kind;
    }
    void typed_register(const Node& declaration, cfg::AsmDirection direction, NodeId value,
                        sem::TypeId type, bool writable, bool written) {
        auto kind = class_of(type);
        if (kind == AsmRegisterClass::None) {
            if (type) {
                error(declaration.span, "E0862",
                      "a value of type '" + c.sem_.types[type].name + "' fits no register",
                      {"general registers hold integers and raw pointers; vector registers hold "
                       "f16, f32, f64 and simd.Vector values"});
            }
            return;
        }
        if (direction != cfg::AsmDirection::In && c.sem_.types[type].kind == sem::TypeKind::Span) {
            error(declaration.span, "E0862",
                  "a span is an input: its register holds the address of the first element",
                  {"declare it with `let`, and copy it into a scratch register to step "
                   "through the span: `var cursor: " +
                   std::string(dialect.class_word(AsmRegisterClass::General)) + "`, then `mov`"});
            return;
        }
        if (direction != cfg::AsmDirection::In && type == c.builtin(mir::Builtin::Bool)) {
            error(declaration.span, "E0862",
                  "a Bool is an input only, passed as 0 or 1: assembly cannot write one",
                  {"declare the register with `let`, or give it an integer value"});
            return;
        }
        if (declaration.label) {
            auto written_kind = written_class(declaration);
            if (written_kind == AsmRegisterClass::None) {
                return;
            }
            if (written_kind != kind) {
                error(declaration.span, "E0862",
                      "'" + c.name(declaration.name) + "' holds a value of type '" +
                          c.sem_.types[type].name + "', which needs a " + class_name(kind) +
                          " register");
                return;
            }
        }
        Register reg;
        reg.kind = kind;
        reg.view = default_view(type, kind);
        if (is_x86(dialect.architecture()) && declaration.label &&
            kind == AsmRegisterClass::Vector &&
            ((reg.view == 'y') != (c.name(declaration.label) == "ymm"))) {
            error(declaration.span, "E0862", "the SIMD value and register have different widths");
            return;
        }
        reg.writable = writable;
        reg.written = written;
        reg.read_only = note_span(type);
        reg.operand = add_operand({direction, {}, AsmRegisterClass::None},
                                  {value, type, direction == cfg::AsmDirection::InOut});
        declare(declaration.name, declaration.span, std::move(reg));
    }
    void declaration(NodeId id) {
        const auto syntax = c.node(id);
        bool initialised = static_cast<bool>(syntax.initializer());
        if (syntax.op == TokenKind::Let && !initialised) {
            error(syntax.span, "E0860",
                  "`let` names an input register and needs a value: `let " + c.name(syntax.name) +
                      ": x = value`");
            return;
        }
        if (initialised) {
            if (!top_level()) {
                error(syntax.span, "E0860",
                      "a register with a value is declared at the top of its asm block",
                      {"inside a const region or a fragment it would hold a register for every "
                       "expansion; pass the register as a fragment parameter instead"});
                return;
            }
            if (syntax.asm_pin()) {
                error(c.node(syntax.asm_pin()).span, "E0862",
                      "a register with a value cannot also be pinned");
                return;
            }
            auto type = c.expression(syntax.initializer());
            if (!type) {
                failed = true;
                return;
            }
            bool input = syntax.op == TokenKind::Let;
            typed_register(syntax, input ? cfg::AsmDirection::In : cfg::AsmDirection::InOut,
                           syntax.initializer(), type, !input, true);
            return;
        }
        auto kind = written_class(syntax);
        if (is_x86(dialect.architecture()) && kind == AsmRegisterClass::Vector &&
            !c.effective_cpu_features().contains(CpuFeature::Sse2)) {
            error(syntax.span, "E0831", "an x86 SIMD register requires SSE2");
            return;
        }
        if (kind == AsmRegisterClass::None) {
            return;
        }
        Register reg;
        reg.kind = kind;
        reg.view = dialect.natural_view({kind, true, 0});
        if (is_x86(dialect.architecture()) && c.name(syntax.label) == "ymm") {
            reg.view = 'y';
            block.uses_ymm = true;
        }
        reg.writable = true;
        if (auto pin = syntax.asm_pin()) {
            auto spelling = c.name(c.node(pin).name);
            auto architecture = dialect.architecture();
            auto physical = asm_register_named(architecture, spelling);
            auto problem = physical ? asm_register_problem(*physical, true, architecture) : "";
            if (!physical || physical->kind != kind || !problem.empty()) {
                error(c.node(pin).span, "E0862",
                      !physical
                          ? "'" + spelling + "' names no " +
                                std::string(architecture_info(architecture).name) + " register"
                      : physical->kind != kind
                          ? "'" + spelling + "' is not a " +
                                (kind == AsmRegisterClass::General ? "general" : "vector") +
                                " register"
                          : problem);
                return;
            }
            if (is_x86(architecture) && kind == AsmRegisterClass::Vector &&
                spelling.starts_with("ymm") != (reg.view == 'y')) {
                error(c.node(pin).span, "E0862", "the pin must match the declared SIMD width");
                return;
            }
            reg.pin = physical->number;
            auto& clobbers =
                kind == AsmRegisterClass::General ? block.general_clobbers : block.vector_clobbers;
            clobbers |= uint32_t{1} << physical->number;
        } else {
            reg.operand = scratch(kind, reg.view == 'y');
            reg.pooled = true;
        }
        declare(syntax.name, syntax.span, std::move(reg));
    }

    // ---- Labels ----
    std::string intel_label(uint32_t id) const {
        auto os = c.c_.module.target.os;
        auto prefix = os == OperatingSystem::Linux || os == OperatingSystem::None ? ".L" : "L";
        return std::string(prefix) + "_yugo_$" + std::to_string(id);
    }
    uint32_t resolve(uint32_t label) const {
        while (labels[label].alias) {
            label = labels[label].alias;
        }
        return label;
    }
    uint32_t label_named(Atom name, SourceSpan span) {
        for (size_t i = scopes.size(); i > floor; --i) {
            if (auto found = scopes[i - 1].labels.find(name.value);
                found != scopes[i - 1].labels.end()) {
                return found->second;
            }
        }
        if (labels.size() > label_limit) {
            error(span, "E0865",
                  "an asm block names at most " + std::to_string(label_limit) + " labels");
            return 0;
        }
        labels.push_back({c.name(name), -1, 0, 0});
        auto id = static_cast<uint32_t>(labels.size() - 1);
        scopes.back().labels.emplace(name.value, id);
        return id;
    }
    void define_label(const Node& syntax, NodeId label_node) {
        if (find(syntax.name)) {
            error(syntax.span, "E0865",
                  "'" + c.name(syntax.name) + "' already names a register or parameter here");
            return;
        }
        uint32_t id = 0;
        auto& local = scopes.back().labels;
        if (auto found = local.find(syntax.name.value); found != local.end()) {
            id = found->second;
            if (labels[id].line >= 0) {
                error(syntax.span, "E0865",
                      "label '" + c.name(syntax.name) + "' is defined twice in this asm scope");
                return;
            }
        } else {
            if (labels.size() > label_limit) {
                error(syntax.span, "E0865",
                      "an asm block names at most " + std::to_string(label_limit) + " labels");
                return;
            }
            labels.push_back({c.name(syntax.name), -1, 0, 0});
            id = static_cast<uint32_t>(labels.size() - 1);
            local.emplace(syntax.name.value, id);
        }
        if (!begin_line(syntax.span)) {
            return;
        }
        labels[id].line = lines - 1;
        labels[id].step = static_cast<uint32_t>(block.steps.size());
        text((is_x86(dialect.architecture()) ? intel_label(id) : std::to_string(id)) + ":");
        uint32_t bound_value = 0, contract = 0;
        if (syntax.operand()) {
            auto bound = constant(syntax.operand());
            if (!bound) {
                // The constant evaluator has said why.
            } else if (*bound < 1 || *bound > int64_t{cfg::asm_unroll_limit}) {
                error(c.node(syntax.operand()).span, "E0869",
                      "an unroll bound is a compile-time integer from 1 to " +
                          std::to_string(cfg::asm_unroll_limit));
            } else {
                bound_value = static_cast<uint32_t>(*bound);
            }
        }
        if (syntax.contracts.count) {
            // Each fragment expansion has a fresh label node. Capture the spelling
            // visible at that label, including aliases of the caller's registers.
            auto [slot, fresh] = c.sem_.asm_loop_registers.try_emplace(label_node.value);
            if (!fresh) {
                error(syntax.span, "E0869",
                      "repeated loop clauses need distinct labels; use `unroll N` here");
            } else {
                for (size_t i = scopes.size(); i > floor; --i) {
                    for (const auto& [name, entry] : scopes[i - 1].names) {
                        if (entry.kind != Kind::Register) {
                            continue;
                        }
                        const auto& reg = registers[entry.index];
                        slot->second.push_back({c.name(Atom{name}), reg.operand, reg.pin,
                                                reg.kind == AsmRegisterClass::Vector});
                    }
                }
                contract = label_node.value;
            }
        }
        if (bound_value || contract) {
            if (!block.loops.empty() && block.loops.back().head == labels[id].step) {
                error(syntax.span, "E0869", "this loop already has clauses at another label");
            } else {
                block.loops.push_back({labels[id].step, bound_value, contract});
                loop_spans.push_back(syntax.span);
            }
        }
    }
    // The caller places the returned operand in the step and tells the use where it went.
    cfg::AsmStepOperand use_label(uint32_t label, SourceSpan span) {
        cfg::AsmStepOperand operand;
        operand.kind = cfg::AsmArgument::Label;
        if (!label) {
            return operand;
        }
        flush();
        uses.push_back({label, static_cast<uint32_t>(block.segments.size()), lines - 1, span,
                        cfg::asm_no_operand});
        block.segments.push_back({{}, cfg::asm_no_operand, 0, offset});
        pending_label = true;
        return operand;
    }
    // Appends one operand of the step being built.
    void place(const cfg::AsmStepOperand& operand) {
        if (pending_label && operand.kind == cfg::AsmArgument::Label && !uses.empty()) {
            uses.back().step_operand = static_cast<uint32_t>(block.step_operands.size());
        }
        pending_label = false;
        block.step_operands.push_back(operand);
    }
    // Local labels are numbers; `f` and `b` pick the nearest definition after or before.
    void resolve_labels() {
        for (const auto& use : uses) {
            auto id = resolve(use.label);
            if (labels[id].line < 0) {
                error(use.span, "E0865", "unknown label '" + labels[id].name + "'",
                      {"a label is visible in the block, region or fragment that defines it, "
                       "and in the regions inside that"});
                continue;
            }
            block.segments[use.segment].text =
                is_x86(dialect.architecture())
                    ? intel_label(id)
                    : std::to_string(id) + (labels[id].line <= int64_t{use.line} ? "b" : "f");
            if (use.step_operand != cfg::asm_no_operand) {
                block.step_operands[use.step_operand].value = labels[id].step;
            }
        }
        // An unroll bound belongs to a loop: some later step branches back to its label.
        for (size_t i = 0; i < block.loops.size();) {
            bool returns = false;
            for (uint32_t pc = block.loops[i].head; pc < block.steps.size() && !returns; ++pc) {
                const auto& step = block.steps[pc];
                for (uint32_t k = 0; k < step.count; ++k) {
                    const auto& operand = block.step_operands[step.first + k];
                    returns = returns || (operand.kind == cfg::AsmArgument::Label &&
                                          operand.value == int64_t{block.loops[i].head});
                }
            }
            if (returns) {
                ++i;
                continue;
            }
            error(loop_spans[i], "E0869",
                  "no later instruction branches back to this label, so there is no loop to "
                  "unroll");
            block.loops.erase(block.loops.begin() + static_cast<std::ptrdiff_t>(i));
            loop_spans.erase(loop_spans.begin() + static_cast<std::ptrdiff_t>(i));
        }
    }

    // ---- Operands ----
    struct Access {
        bool reads = false, writes = false;
        bool preserves_upper = false;
        bool narrow_general = false;
    };
    // Physical allocation is left to LLVM. Only merge scratch placeholders whose
    // values cannot meet, even across a branch or a fragment's return to its caller.
    using Mask = std::bitset<128>;
    struct Life {
        Mask reads, writes, live;
    };
    std::vector<Life> life;
    void reuse_scratch() {
        size_t count = block.operands.size();
        if (count > Mask{}.size() || life.empty() ||
            std::any_of(block.loops.begin(), block.loops.end(),
                        [](auto loop) { return loop.contract; })) {
            return; // Contract bindings refer to the original slots.
        }
        const size_t end = block.steps.size();
        life.resize(end + 1);
        // Fallthrough on unconditional branches is a conservative extra edge. Bound
        // pathological CFGs by retaining the original lexical slots on timeout.
        for (unsigned pass = 0;; ++pass) {
            if (pass == 64) {
                return;
            }
            bool changed = false;
            for (size_t pc = end; pc-- > 0;) {
                auto& here = life[pc];
                Mask out = life[pc + 1].live;
                auto step = block.steps[pc];
                for (size_t j = 0; j < step.count; ++j) {
                    auto& op = block.step_operands[step.first + j];
                    if (op.kind == cfg::AsmArgument::Label) {
                        out |= life[op.value].live;
                    }
                }
                Mask in = here.reads | (out & ~here.writes);
                changed |= in != here.live;
                here.live = in;
            }
            if (!changed) {
                break;
            }
        }
        // Do not alias a source with a destination in the same instruction, even
        // at a last use. A dead write must also stay away from live-through values.
        std::vector<Mask> conflict(count), members(count);
        for (auto& at : life) {
            auto busy = at.live | at.writes;
            for (size_t i = 0; i < count; ++i) {
                if (busy[i]) {
                    conflict[i] |= busy;
                }
            }
        }
        std::vector<uint32_t> remap(count);
        uint32_t kept = 0;
        for (uint32_t i = 0; i < count; ++i) {
            auto op = block.operands[i];
            uint32_t slot = kept;
            if (op.direction == cfg::AsmDirection::Scratch) {
                for (uint32_t j = 0; j < kept; ++j) {
                    const auto& candidate = block.operands[j];
                    if (candidate.direction == op.direction && op.scratch == candidate.scratch &&
                        op.wide == candidate.wide && (conflict[i] & members[j]).none()) {
                        slot = j;
                        break;
                    }
                }
            }
            if (slot == kept) {
                block.operands[kept] = op;
                sources[kept++] = sources[i];
            }
            members[slot].set(i);
            remap[i] = slot;
        }
        block.operands.resize(kept);
        sources.resize(kept);
        auto update = [&](uint32_t& i) {
            if (i != cfg::asm_no_operand) {
                i = remap[i];
            }
        };
        for (auto& segment : block.segments) {
            update(segment.operand);
        }
        for (auto& op : block.step_operands) {
            update(op.reg.operand);
            update(op.index.operand);
        }
    }
    void access(Register& reg, Access how, SourceSpan span) {
        if (reg.pooled && reg.operand < Mask{}.size()) {
            life.resize(block.steps.size() + 1);
            auto& at = life.back();
            if (how.reads) {
                at.reads.set(reg.operand);
            }
            if (how.writes) {
                at.writes.set(reg.operand);
            }
        }
        if (how.writes && !reg.writable) {
            auto kind = is_x86(dialect.architecture()) && reg.view == 'y'
                            ? "ymm"
                            : dialect.class_word(reg.kind);
            error(span, "E0863",
                  "'" + reg.name + "' is an input: assembly must leave its register unchanged",
                  {"declare `var " + reg.name + "_copy: " + std::string(kind) + " = " + reg.name +
                   "` at the top of the block for a register the code may modify"});
        }
        if (how.reads && !reg.written && !reg.warned) {
            reg.warned = true;
            c.warn({Severity::Warning,
                    "W0013",
                    "register '" + reg.name + "' is read before any instruction writes it",
                    span,
                    {},
                    {"a scratch register starts with an unspecified value"},
                    {}});
        }
        reg.written |= how.writes;
    }
    std::optional<int64_t> constant(NodeId expression, bool lane = false) {
        auto value = lane ? c.evaluate_constant(expression, c.builtin(mir::Builtin::I64))
                          : c.evaluate_constant(expression);
        if (!value) {
            failed = true;
            return std::nullopt;
        }
        const auto& folded = c.c_.metaprogramming[value];
        if (!c.sem_.types.integer(folded.type)) {
            error(c.node(expression).span, "E0860",
                  "an asm constant is an integer, not '" + c.sem_.types[folded.type].name + "'");
            return std::nullopt;
        }
        return std::bit_cast<int64_t>(folded.integer);
    }
    // Prints the constant and returns its 64 bits.
    std::optional<int64_t> immediate(NodeId id) {
        const auto syntax = c.node(id);
        // A bare literal is a 64-bit pattern (`#0x8000000000000000`), not an Int.
        auto value = c.node(syntax.operand()).kind == NodeKind::Integer
                         ? c.evaluate_constant(syntax.operand(), c.builtin(mir::Builtin::U64))
                         : c.evaluate_constant(syntax.operand());
        if (!value) {
            failed = true;
            return std::nullopt;
        }
        const auto& folded = c.c_.metaprogramming[value];
        if (!c.sem_.types.integer(folded.type)) {
            error(syntax.span, "E0860",
                  "an asm constant is an integer, not '" + c.sem_.types[folded.type].name + "'");
            return std::nullopt;
        }
        text(dialect.immediate(c.sem_.types.numeric(folded.type).is_signed
                                   ? std::to_string(std::bit_cast<int64_t>(folded.integer))
                                   : std::to_string(folded.integer)));
        return std::bit_cast<int64_t>(folded.integer);
    }
    cfg::AsmRegisterUse print_register(Register& reg, const Node& syntax, bool listed,
                                       bool narrow_general) {
        auto view = c.name(syntax.label);
        if (narrow_general && reg.kind == AsmRegisterClass::General && view.empty()) {
            view = "w";
        }
        std::string lane;
        cfg::AsmRegisterUse typed;
        if (reg.operand == pinned_register) {
            typed.pin = {reg.kind, reg.pin};
        } else {
            typed.operand = reg.operand;
        }
        if (auto index = syntax.kind == NodeKind::AsmReference ? syntax.asm_lane() : NodeId{}) {
            auto value = constant(index, true);
            if (!value) {
                return typed;
            }
            if (*value < 0 || *value > INT8_MAX) {
                error(c.node(index).span, "E0862", "a lane index is between 0 and 127");
                return typed;
            }
            typed.lane = static_cast<int8_t>(*value);
            lane = "[" + std::to_string(*value) + "]";
        }
        AsmRegisterUse use{reg.name, reg.kind, reg.view, view, lane, listed, std::nullopt};
        if (reg.operand == pinned_register) {
            use.pin = reg.pin;
        }
        AsmRegisterText printed;
        if (auto problem = dialect.register_text(use, printed)) {
            error(syntax.span, "E0862", std::move(problem->message),
                  problem->note.empty() ? std::vector<std::string>{}
                                        : std::vector<std::string>{std::move(problem->note)});
            return typed;
        }
        text(printed.before);
        if (printed.placeholder) {
            placeholder(reg.operand, printed.modifier);
        }
        text(printed.after);
        typed.view = printed.view;
        return typed;
    }
    // A bare word that names no asm register: a Yugo value becomes an input register.
    Register* implicit_input(const Node& syntax) {
        if (!fragments.empty()) {
            error(syntax.span, "E0866",
                  "'" + c.name(syntax.name) + "' is not a parameter or register of this fragment",
                  {"a fragment sees its parameters, its own registers and labels, and "
                   "constants; pass the caller's registers as arguments"});
            return nullptr;
        }
        bool shared = !c.constant_binding(syntax.name);
        if (auto found = implicit.find(syntax.name.value); shared && found != implicit.end()) {
            return &registers[found->second];
        }
        auto type = c.expression(syntax.operand());
        if (!type) {
            failed = true;
            return nullptr;
        }
        auto kind = class_of(type);
        if (kind == AsmRegisterClass::None) {
            error(syntax.span, "E0862",
                  "'" + c.name(syntax.name) + "' of type '" + c.sem_.types[type].name +
                      "' fits no register",
                  {"general registers hold integers and raw pointers; vector registers hold "
                   "f16, f32, f64 and simd.Vector values"});
            return nullptr;
        }
        Register reg;
        reg.name = c.name(syntax.name);
        reg.kind = kind;
        reg.view = default_view(type, kind);
        reg.written = true;
        reg.read_only = note_span(type);
        reg.operand = add_operand({cfg::AsmDirection::In, {}, AsmRegisterClass::None},
                                  {syntax.operand(), type, false});
        registers.push_back(std::move(reg));
        if (shared) {
            implicit[syntax.name.value] = static_cast<uint32_t>(registers.size() - 1);
        }
        return &registers.back();
    }
    // An amount belongs to a shift or extension word (`lsl #2`), never to a register.
    cfg::AsmStepOperand registered(Register& reg, const Node& syntax, Access how, bool listed) {
        cfg::AsmStepOperand operand;
        operand.kind = cfg::AsmArgument::Register;
        // A write through a lane index keeps the register's other lanes.
        how.reads |= how.writes && static_cast<bool>(syntax.asm_lane());
        if (is_x86(dialect.architecture()) && how.writes && reg.kind == AsmRegisterClass::General) {
            auto view = syntax.label ? c.name(syntax.label).front() : reg.view;
            how.reads |= view == 'b' || view == 'w';
        }
        // A legacy SSE write through .x leaves the upper half live. VEX
        // instructions clear that half, even on a write-only destination.
        if (how.preserves_upper && reg.view == 'y' && c.name(syntax.label) == "x") {
            how.reads = true;
        }
        access(reg, how, syntax.span);
        operand.reg = print_register(reg, syntax, listed, how.narrow_general);
        if (auto amount = syntax.asm_shift()) {
            error(c.node(amount).span, "E0860",
                  "a constant directly after a register needs a comma or an operator before it");
        }
        return operand;
    }
    cfg::AsmStepOperand reference(NodeId id, Access how, bool listed, bool label) {
        const auto syntax = c.node(id);
        if (const auto* entry = find(syntax.name)) {
            if (entry->kind == Kind::Label) {
                return use_label(entry->index, syntax.span);
            }
            return registered(registers[entry->index], syntax, how, listed);
        }
        auto word = c.name(syntax.name);
        bool plain = !syntax.label && !syntax.asm_lane();
        if (label && plain && !syntax.asm_shift()) {
            return use_label(label_named(syntax.name, syntax.span), syntax.span);
        }
        if (auto known = plain ? dialect.operand_word(word) : std::nullopt) {
            cfg::AsmStepOperand operand;
            operand.kind = cfg::AsmArgument::Word;
            operand.word = *known;
            text(word);
            if (auto amount = syntax.asm_shift()) {
                text(" ");
                if (auto value = immediate(amount)) {
                    if (*value < 0 || *value > UINT8_MAX) {
                        error(c.node(amount).span, "E0860",
                              "a shift or extension amount is between 0 and 255");
                    }
                    operand.has_amount = true;
                    operand.amount = static_cast<uint8_t>(*value);
                    operand.value = *value;
                }
            }
            return operand;
        }
        if (auto machine = asm_register_named(dialect.architecture(), word)) {
            auto kind = std::string(dialect.class_word(machine->kind));
            error(syntax.span, "E0862",
                  "'" + word + "' is a machine register this block has not declared",
                  {"declare a scratch register and let the compiler choose it (`var t: " + kind +
                   "`), or pin one: `var t: " + kind + "(\"" + word + "\")`"});
            return {};
        }
        if (auto* reg = implicit_input(syntax)) {
            return registered(*reg, syntax, how, listed);
        }
        return {};
    }
    // Lists of two or more registers name consecutive machine registers, which only pins
    // can promise.
    void list(NodeId id, Access how) {
        const auto syntax = c.node(id);
        auto items = c.c_.ast.children(id);
        how.reads |= how.writes && static_cast<bool>(syntax.asm_lane());
        text("{");
        auto slot = block.step_operands.size();
        cfg::AsmStepOperand typed;
        typed.kind = cfg::AsmArgument::List;
        typed.value = -1;
        typed.count = static_cast<uint8_t>(std::min<size_t>(items.size(), UINT8_MAX));
        place(typed);
        int previous = -1;
        auto modulus = dialect.consecutive_list_modulus();
        auto machine_name = [&](AsmRegisterClass kind, unsigned number) {
            return asm_register_name({kind, static_cast<uint8_t>(number)}, dialect.architecture());
        };
        for (size_t i = 0; i < items.size(); ++i) {
            text(i ? ", " : "");
            const auto item = c.node(items[i]);
            const auto* entry = find(item.name);
            if (modulus && items.size() > 1 && entry && entry->kind == Kind::Register) {
                const auto& reg = registers[entry->index];
                bool consecutive = previous < 0 || reg.pin == (previous + 1) % modulus;
                if (reg.operand != pinned_register || !consecutive) {
                    error(item.span, "E0864",
                          reg.operand != pinned_register
                              ? "'" + reg.name +
                                    "' must be pinned: a register list names "
                                    "consecutive machine registers"
                              : "'" + reg.name + "' is pinned to " +
                                    machine_name(reg.kind, reg.pin) + ", but the list needs " +
                                    machine_name(reg.kind, (previous + 1) % modulus) + " here",
                          {"pin each register of the list to the next machine register, as in "
                           "`var a: " +
                           std::string(dialect.class_word(reg.kind)) + "(\"" +
                           machine_name(reg.kind, 0) + "\")`"});
                }
                previous = reg.pin;
            }
            auto member = reference(items[i], how, true, false);
            if (member.kind != cfg::AsmArgument::Register) {
                error(item.span, "E0864", "a register list holds registers");
            }
            place(member);
        }
        text("}");
        if (auto index = syntax.asm_lane()) {
            if (auto value = constant(index, true)) {
                text("[" + std::to_string(*value) + "]");
                block.step_operands[slot].value = *value;
            }
        }
    }
    cfg::AsmStepOperand memory(NodeId id, bool post_index, bool storing) {
        const auto syntax = c.node(id);
        auto parts = c.c_.ast.children(id);
        if (syntax.op == TokenKind::Plus || syntax.label) {
            error(syntax.span, "E0860", "use comma-separated address operands on arm64");
            return {};
        }
        bool pre_index = syntax.op == TokenKind::Bang;
        cfg::AsmStepOperand typed;
        typed.kind = cfg::AsmArgument::Memory;
        typed.writeback = pre_index    ? cfg::AsmWriteback::Pre
                          : post_index ? cfg::AsmWriteback::Post
                                       : cfg::AsmWriteback::None;
        text("[");
        for (size_t i = 0; i < parts.size(); ++i) {
            text(i ? ", " : "");
            const auto part = c.node(parts[i]);
            if (part.kind == NodeKind::AsmImmediate) {
                if (auto value = immediate(parts[i])) {
                    typed.value = *value;
                }
                if (i == 0) {
                    error(part.span, "E0860", "a memory operand starts with its base register");
                }
            } else if (part.kind == NodeKind::AsmReference) {
                auto inner =
                    reference(parts[i], {true, i == 0 && (post_index || pre_index)}, false, false);
                if (inner.kind == cfg::AsmArgument::Register && i == 0) {
                    const auto* base = find(part.name);
                    auto shared = implicit.find(part.name.value);
                    const Register* named = base && base->kind == Kind::Register
                                                ? &registers[base->index]
                                            : shared != implicit.end() ? &registers[shared->second]
                                                                       : nullptr;
                    if (storing && named && named->read_only) {
                        error(part.span, "E0863",
                              "'" + named->name +
                                  "' is a read-only span: assembly cannot store through it");
                    }
                    typed.reg = inner.reg;
                } else if (inner.kind == cfg::AsmArgument::Register && !typed.index.present()) {
                    typed.index = inner.reg;
                } else if (inner.kind == cfg::AsmArgument::Word && i != 0) {
                    typed.word = inner.word;
                    typed.has_amount = inner.has_amount;
                    typed.amount = inner.amount;
                } else if (!failed) {
                    error(part.span, "E0860",
                          "a memory operand holds a base register, then an index register, a "
                          "constant, or an extension");
                }
            } else {
                error(part.span, "E0860",
                      "a memory operand holds a base register, then registers or constants");
            }
        }
        text(pre_index ? "]!" : "]");
        return typed;
    }
    cfg::AsmStepOperand intel_memory(NodeId id, bool storing, bool immediate_destination) {
        auto syntax = c.node(id);
        auto parts = c.c_.ast.children(id);
        cfg::AsmStepOperand typed;
        typed.kind = cfg::AsmArgument::Memory;
        if (syntax.op == TokenKind::Bang || (parts.size() > 1 && syntax.op != TokenKind::Plus)) {
            error(syntax.span, "E0860",
                  "use [base + index*scale + displacement] for an x86 address");
            return typed;
        }
        if (syntax.label || immediate_destination) {
            auto width = syntax.label                                  ? c.name(syntax.label)
                         : dialect.architecture() == Architecture::X86 ? "d"
                                                                       : "q";
            if (width != "b" && width != "w" && width != "d" && width != "q") {
                error(syntax.span, "E0862", "use .b, .w, .d or .q for the memory width");
                return typed;
            }
            typed.word = static_cast<uint8_t>(cfg::x86_width(width.front()));
            text(width == "b"   ? "byte ptr "
                 : width == "w" ? "word ptr "
                 : width == "q" ? "qword ptr "
                                : "dword ptr ");
        }
        text("[");
        for (size_t i = 0; i < parts.size(); ++i) {
            auto part = c.node(parts[i]);
            if (part.kind == NodeKind::AsmReference) {
                if (i) {
                    text(" + ");
                }
                auto inner = reference(parts[i], {true, false}, false, false);
                if (i) {
                    typed.index = inner.reg;
                    typed.amount = 1;
                } else {
                    typed.reg = inner.reg;
                }
                if (storing) {
                    auto entry = find(part.name);
                    auto found = implicit.find(part.name.value);
                    const Register* r = entry && entry->kind == Kind::Register
                                            ? &registers[entry->index]
                                        : found != implicit.end() ? &registers[found->second]
                                                                  : nullptr;
                    if (r && r->read_only) {
                        error(part.span, "E0863", "assembly cannot store through a read-only span");
                    }
                }
            } else if (i && part.kind == NodeKind::AsmImmediate) {
                auto k = constant(part.operand());
                if (!k) {
                    return typed;
                }
                if (part.op == TokenKind::Star) {
                    if (*k != 1 && *k != 2 && *k != 4 && *k != 8) {
                        error(part.span, "E0860", "an address scale is 1, 2, 4 or 8");
                        return typed;
                    }
                    typed.amount = static_cast<uint8_t>(*k);
                    text("*" + std::to_string(*k));
                } else {
                    if (*k < INT32_MIN || *k > int64_t{INT32_MAX} + 1) {
                        error(part.span, "E0860", "an address displacement must fit i32");
                        return typed;
                    }
                    typed.value = part.op == TokenKind::Minus ? -*k : *k;
                    text((typed.value < 0 ? " - " : " + ") + std::to_string(std::abs(typed.value)));
                }
            } else {
                error(part.span, "E0860", "an x86 address starts with a base register");
            }
        }
        text("]");
        return typed;
    }
    void instruction(NodeId id) {
        const auto syntax = c.node(id);
        auto mnemonic = c.name(syntax.name);
        const auto* known = dialect.instruction(mnemonic);
        SourceSpan name_span{syntax.span.file, syntax.name_offset,
                             syntax.name_offset + static_cast<uint32_t>(mnemonic.size())};
        if (!known) {
            auto names = dialect.mnemonics();
            std::vector<FixIt> fixes;
            if (auto nearest = nearest_spelling(mnemonic, names)) {
                fixes.push_back({name_span, std::string(*nearest), false, 0});
            }
            error(name_span, "E0861", "'" + mnemonic + "' is not an instruction asm blocks know",
                  {std::string(dialect.coverage()) +
                   "; the template form asm(\"...\") takes any instruction"},
                  std::move(fixes));
            return;
        }
        if (known->effect == AsmEffect::Unsupported) {
            error(name_span, "E0861", "'" + mnemonic + "' is not available in an asm block",
                  {"calls, returns and system instructions need the template form "
                   "asm(\"...\")"});
            return;
        }
        auto condition = c.name(syntax.label);
        if (auto problem = condition.empty() ? "" : dialect.suffix_problem(mnemonic, condition);
            !problem.empty()) {
            error(syntax.span, "E0861", std::move(problem));
            return;
        }
        if (auto feature = known->feature;
            feature && !c.effective_cpu_features().contains(*feature)) {
            auto feature_name =
                std::string(cpu_feature_table()[static_cast<size_t>(*feature)].name);
            error(name_span, "E0831",
                  "'" + mnemonic + "' requires the " + feature_name +
                      " CPU feature; enable @target_features(." + feature_name +
                      ") or --cpu-features=+" + feature_name);
            return;
        }
        if (!begin_line(syntax.span)) {
            return;
        }
        sets_flags |= known->sets_flags;
        loads |= known->memory == AsmMemory::Load;
        stores |= known->memory == AsmMemory::Store;
        text(mnemonic);
        cfg::AsmStep step;
        step.opcode = known->opcode;
        step.first = static_cast<uint32_t>(block.step_operands.size());
        step.line = lines - 1;
        if (!condition.empty()) {
            text("." + condition);
            step.condition = dialect.condition_code(condition);
        }
        auto operands = c.c_.ast.children(id);
        auto* intel =
            is_x86(dialect.architecture()) ? &cfg::x86_instructions[known->opcode] : nullptr;
        // An XOR of a register with itself is a definition. In particular,
        // zeroing a scratch register must not keep it live back to block entry.
        bool zeroing = intel && (mnemonic == "xor" || mnemonic == "pxor" || mnemonic == "vpxor") &&
                       operands.size() == 2u + intel->vex &&
                       std::all_of(operands.begin(), operands.end(), [&](NodeId operand) {
                           const auto& arg = c.node(operand);
                           const auto& dst = c.node(operands.front());
                           return arg.kind == NodeKind::AsmReference && arg.name == dst.name &&
                                  arg.label == dst.label;
                       });
        for (size_t i = 0; i < operands.size(); ++i) {
            text(i ? ", " : " ");
            Access how{true, false};
            switch (known->effect) {
            case AsmEffect::Def:
            case AsmEffect::Address:
                how = i == 0 ? Access{false, true} : Access{true, false};
                break;
            case AsmEffect::DefUse:
                how = {true, intel ? intel->writes_operand(i) : i == 0};
                break;
            case AsmEffect::DefPair:
                how = i < 2 ? Access{false, true} : Access{true, false};
                break;
            case AsmEffect::Use:
            case AsmEffect::Branch:
            case AsmEffect::Unsupported:
                break;
            }
            if (zeroing || (i == 0 && mnemonic == "imul" && operands.size() == 3)) {
                how.reads = false;
            }
            how.preserves_upper = how.writes && intel && !intel->vex;
            // Arm64 DUP reads a W source for byte, halfword and word lanes,
            // even when the input value occupies a full X register.
            if (!intel && mnemonic == "dup" && i == 1 && block.step_operands.size() > step.first) {
                const auto& dst = block.step_operands[step.first];
                auto shape = cfg::arm64_view_shape(static_cast<cfg::Arm64View>(dst.reg.view));
                how.narrow_general =
                    dst.kind == cfg::AsmArgument::Register && shape.vector && shape.lane_bits <= 32;
            }
            bool label = (known->effect == AsmEffect::Branch && i + 1 == operands.size()) ||
                         (known->effect == AsmEffect::Address && i == 1);
            switch (c.node(operands[i]).kind) {
            case NodeKind::AsmReference:
                place(reference(operands[i], how, false, label));
                break;
            case NodeKind::AsmImmediate: {
                cfg::AsmStepOperand typed;
                typed.value = immediate(operands[i]).value_or(0);
                place(typed);
                break;
            }
            case NodeKind::AsmList:
                if (intel) {
                    error(syntax.span, "E0860", "x86 instructions have no register lists");
                    return;
                }
                list(operands[i], how);
                break;
            case NodeKind::AsmMemory:
                if (intel) {
                    loads |= how.reads && intel->form != cfg::X86Form::Address;
                    stores |= how.writes;
                    place(intel_memory(operands[i], how.writes,
                                       i == 0 && operands.size() == 2 &&
                                           c.node(operands[1]).kind == NodeKind::AsmImmediate));
                    break;
                }
                // An operand after the memory operand of a load or store is a post-index.
                place(memory(operands[i],
                             known->memory != AsmMemory::None && i + 1 < operands.size(),
                             known->memory == AsmMemory::Store));
                break;
            default:
                break;
            }
        }
        if (intel && mnemonic == "pblendvb" && !(block.vector_clobbers & 1u)) {
            error(name_span, "E0862", "pblendvb needs a mask pinned to xmm0",
                  {"declare var mask: xmm(\"xmm0\") and initialize it before the blend"});
            return;
        }
        auto count = block.step_operands.size() - step.first;
        if (count > cfg::asm_step_operand_limit) {
            error(syntax.span, "E0860",
                  "an instruction takes at most " + std::to_string(cfg::asm_step_operand_limit) +
                      " operands and list members");
            return;
        }
        step.count = static_cast<uint8_t>(count);
        if (intel && !failed) {
            auto args = std::span(block.step_operands).subspan(step.first, step.count);
            if (auto problem = cfg::x86_form_problem(dialect.architecture(), *intel, args);
                !problem.empty()) {
                error(syntax.span, "E0862", std::move(problem));
            } else if (auto feature = cfg::x86_feature(*intel, args);
                       feature && !c.effective_cpu_features().contains(*feature)) {
                error(name_span, "E0831",
                      "this instruction form requires @target_features(." +
                          std::string(cpu_feature_info(*feature).name) + ")");
            }
        }
        block.steps.push_back(step);
    }

    // ---- Fragments ----
    void call(NodeId id) {
        const auto syntax = c.node(id);
        const auto callee = c.node(syntax.callee());
        std::string spelling = c.name(callee.name);
        if (callee.kind == NodeKind::Member) {
            spelling = c.name(c.node(callee.base()).name) + "." + spelling;
        }
        auto& known = c.c_.metaprogramming.asm_fragments;
        auto found = known.find(c.lookup_key(spelling, id));
        if (found == known.end()) {
            error(callee.span, "E0866", "unknown asm fragment '" + spelling + "'",
                  {"declare it at module level: `asm func " + c.name(syntax.name) +
                   "(...) { ... }`"});
            return;
        }
        auto fragment = found->second;
        c.visible(fragment, id);
        if (std::find(fragments.begin(), fragments.end(), fragment) != fragments.end()) {
            error(syntax.span, "E0866",
                  "asm fragment '" + spelling + "' expands itself; fragments cannot recurse");
            return;
        }
        if (fragments.size() == fragment_depth_limit) {
            error(syntax.span, "E0866",
                  "asm fragments nest at most " + std::to_string(fragment_depth_limit) + " deep");
            return;
        }
        auto parameters = c.c_.ast.children(fragment);
        auto arguments = c.c_.ast.children(id);
        if (parameters.size() != arguments.size()) {
            error(syntax.span, "E0866",
                  "asm fragment '" + spelling + "' takes " + std::to_string(parameters.size()) +
                      " arguments, not " + std::to_string(arguments.size()));
            return;
        }
        // Arguments are read in the caller's scopes; the body then sees only its bindings.
        Scope bound;
        Collector::Scope constants;
        for (size_t i = 0; i < parameters.size(); ++i) {
            const auto parameter = c.node(parameters[i]);
            const auto argument = c.node(arguments[i]);
            auto parameter_name = "'" + c.name(parameter.name) + "'";
            if (parameter.op == TokenKind::Const) {
                auto value = argument.operand();
                auto type = c.resolve_type(parameter.annotation());
                auto folded = type ? c.evaluate_constant(value, type) : meta::ConstantId{};
                if (!folded) {
                    failed = true;
                    return;
                }
                Node constant{NodeKind::Constant, parameter.span};
                constant.name = parameter.name;
                auto binding = c.c_.ast.add(constant);
                c.sem_.info.resize(c.c_.ast.size());
                c.c_.metaprogramming.resolved[binding.value] = folded;
                c.info(binding).type = c.c_.metaprogramming[folded].type;
                constants.constants.emplace(parameter.name.value, binding);
                continue;
            }
            auto kind = c.name(parameter.label);
            bool bare = argument.kind == NodeKind::AsmReference && !argument.label &&
                        !argument.asm_lane() && !argument.asm_shift();
            if (kind == "label") {
                if (!bare) {
                    error(argument.span, "E0866",
                          "parameter " + parameter_name + " takes a label name");
                    return;
                }
                const auto* entry = find(argument.name);
                if (entry && entry->kind == Kind::Register) {
                    error(argument.span, "E0866",
                          "parameter " + parameter_name + " takes a label, not a register");
                    return;
                }
                bound.names[parameter.name.value] = {
                    Kind::Label, entry ? entry->index : label_named(argument.name, argument.span)};
                continue;
            }
            // Fragment bindings alias the actual register, so instruction
            // validation and memory widths use its concrete view at expansion.
            bool any_vector = is_x86(dialect.architecture()) && kind == "v";
            auto wanted = any_vector ? AsmRegisterClass::Vector : dialect.register_class(kind);
            if (wanted == AsmRegisterClass::None) {
                error(parameter.span, "E0866",
                      "unknown fragment parameter kind '" + kind + "'; write " +
                          std::string(dialect.class_help()) + ", `label` or `const name: Type`");
                return;
            }
            const auto* entry = bare ? find(argument.name) : nullptr;
            Register* reg = entry && entry->kind == Kind::Register ? &registers[entry->index]
                            : bare && !entry                       ? implicit_input(argument)
                                                                   : nullptr;
            if (!reg || reg->kind != wanted) {
                if (!failed || reg) {
                    error(argument.span, "E0866",
                          "parameter " + parameter_name + " takes a " +
                              (wanted == AsmRegisterClass::General ? "general" : "vector") +
                              " register, written without a view");
                }
                return;
            }
            if (!any_vector && is_x86(dialect.architecture()) &&
                wanted == AsmRegisterClass::Vector && ((kind == "ymm") != (reg->view == 'y'))) {
                failed = true;
                c.c_.diagnostics.emit(
                    {Severity::Error,
                     "E0866",
                     "parameter " + parameter_name + " requires `" + kind + "`, got " +
                         (reg->view == 'y' ? "`ymm`" : "`xmm`"),
                     argument.span,
                     {{parameter.span, "fragment parameter declared here"}},
                     {"use `v` for a fragment parameter that accepts either width"},
                     {}});
                return;
            }
            bound.names[parameter.name.value] = {Kind::Register,
                                                 static_cast<uint32_t>(reg - registers.data())};
        }
        auto body = c.clone_expansion(c.node(fragment).body());
        auto saved_floor = floor;
        auto saved_scopes = std::move(c.scopes_);
        c.scopes_.clear();
        c.scopes_.push_back(std::move(constants));
        auto context = c.c_.diagnostics.context_labels.size();
        c.c_.diagnostics.context_labels.push_back(
            {syntax.span, "in the expansion of asm fragment '" + spelling + "'"});
        fragments.push_back(fragment);
        floor = scopes.size();
        scopes.push_back(std::move(bound));
        statements(body, false);
        close_scope();
        floor = saved_floor;
        fragments.pop_back();
        c.c_.diagnostics.context_labels.resize(context);
        c.scopes_ = std::move(saved_scopes);
    }

    // ---- Statements ----
    void statements(NodeId body, bool scoped = true) {
        if (scoped) {
            open_scope();
        }
        for (auto statement : c.c_.ast.children(body)) {
            const auto syntax = c.node(statement);
            switch (syntax.kind) {
            case NodeKind::AsmRegister:
                declaration(statement);
                break;
            case NodeKind::AsmLabel:
                define_label(syntax, statement);
                break;
            case NodeKind::AsmInstruction:
                instruction(statement);
                break;
            case NodeKind::AsmCall:
                call(statement);
                break;
            case NodeKind::If:
            case NodeKind::For: {
                std::function<void(NodeId)> walk = [&](NodeId region) { statements(region); };
                c.static_region(statement, &walk);
                break;
            }
            default:
                break;
            }
        }
        if (scoped) {
            close_scope();
        }
    }
};

void Collector::declare_asm_fragments() {
    for (auto id : c_.active_declarations()) {
        const auto syntax = node(id);
        if (syntax.kind != NodeKind::AsmFragment) {
            continue;
        }
        auto key = qualified_name(id);
        if ((syntax.modifiers & ~AccessModifiers) || syntax.attributes.count) {
            error(id, "E0866", "an asm fragment takes an access modifier and nothing else");
        }
        if (sem_.names.contains(key) || type_names_.contains(key) ||
            c_.metaprogramming.declarations.contains(key) ||
            !c_.metaprogramming.asm_fragments.emplace(key, id).second) {
            error(id, "E0866", "'" + name(syntax.name) + "' is already declared in this module");
        }
        std::unordered_set<uint32_t> names;
        for (auto parameter : c_.ast.children(id)) {
            if (!names.insert(node(parameter).name.value).second) {
                error(parameter, "E0866",
                      "fragment parameter '" + name(node(parameter).name) + "' is repeated");
            }
        }
    }
}

sem::TypeId Collector::asm_block_expression(NodeId id) {
    const auto syntax = node(id);
    require_unsafe(id);
    std::vector<sem::TypeId> outputs;
    bool typed = true;
    for (auto result : c_.ast.children(syntax.asm_results())) {
        auto type = resolve_type(node(result).annotation());
        typed &= static_cast<bool>(type);
        outputs.push_back(type);
    }
    auto result_type = !typed                ? sem::TypeId{}
                       : outputs.empty()     ? builtin(mir::Builtin::Void)
                       : outputs.size() == 1 ? outputs[0]
                                             : sem_.types.tuple(outputs);
    const auto* dialect = asm_dialect(c_.module.target.architecture);
    if (!dialect) {
        error(id, "E0867",
              "asm blocks are not available for " +
                  std::string(architecture_info(c_.module.target.architecture).name) +
                  " yet (available: " + asm_dialect_architectures() +
                  "); the template form asm(\"...\") takes this target's assembly as text");
        return info(id).type = result_type;
    }
    // Operand classes and compile-time regions need concrete types and constants: a generic
    // function is collected again for each instance, and only then is the block expanded.
    bool generic =
        std::any_of(generic_context_.begin(), generic_context_.end(),
                    [&](auto parameter) { return !sem_.types.parameter(parameter).evidence; });
    if (generic && expansion_substitutions_.empty()) {
        sem_.functions[function_.value].staged = true;
        return info(id).type = result_type;
    }
    if (!typed) {
        return {};
    }
    AsmExpansion expansion(*this, *dialect, id);
    struct Active {
        AsmExpansion*& slot;
        AsmExpansion* enclosing;
        ~Active() {
            slot = enclosing;
        }
    } active{asm_, asm_};
    asm_ = &expansion;
    expansion.block.template_span = syntax.span;
    expansion.open_scope();
    auto results = c_.ast.children(syntax.asm_results());
    for (size_t i = 0; i < results.size(); ++i) {
        expansion.typed_register(node(results[i]), cfg::AsmDirection::Out, {}, outputs[i], true,
                                 false);
    }
    bool pure = false;
    for (auto option : c_.ast.children(syntax.asm_options())) {
        const auto written = node(option);
        if (written.kind == NodeKind::Member && !written.base() && name(written.name) == "pure") {
            pure = true;
            continue;
        }
        expansion.error(written.span, "E0823", "an asm block takes the option `.pure` only",
                        {"whether the block preserves the flags or touches memory follows from "
                         "its instructions"});
    }
    expansion.statements(syntax.body(), false);
    expansion.close_scope();
    expansion.flush();
    expansion.resolve_labels();
    auto& block = expansion.block;
    if (block.line_spans.empty()) {
        block.line_spans.push_back(syntax.span);
    }
    block.options = (expansion.sets_flags ? 0 : cfg::AsmPreservesFlags) |
                    (expansion.stores  ? 0
                     : expansion.loads ? cfg::AsmReadonly
                                       : cfg::AsmNoMemory);
    if (pure) {
        if (outputs.empty() || expansion.stores) {
            expansion.error(syntax.span, "E0823",
                            outputs.empty() ? "a `.pure` asm block needs a result"
                                            : "a `.pure` asm block cannot store to memory");
        } else {
            block.options |= cfg::AsmPure;
        }
    }
    if (expansion.failed) {
        return info(id).type = result_type;
    }
    if (is_x86(dialect->architecture())) {
        if (auto bad = cfg::x86_bad_flags(block)) {
            expansion.error(block.line_spans[block.steps[*bad].line], "E0863",
                            "an instruction reads flags that are not defined on every path",
                            {"compare the operands before branching"});
            return info(id).type = result_type;
        }
    }
    expansion.reuse_scratch();
    sem_.asm_blocks[id.value] = std::move(block);
    sem_.asm_sources[id.value] = std::move(expansion.sources);
    return info(id).type = result_type;
}
}
