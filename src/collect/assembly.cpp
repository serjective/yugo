#include "collect.h"
#include "yugo/cfg/gpu_native.h"
#include <cctype>

// AsmBlock records no types: operand shapes must be checked for each concrete instance.
namespace yugo::detail {
namespace {
bool identifier(std::string_view text) {
    if (text.empty() || !(std::isalpha(static_cast<unsigned char>(text[0])) || text[0] == '_')) {
        return false;
    }
    return std::all_of(text.begin(), text.end(), [](char c) {
        return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
    });
}
std::optional<cfg::AsmOption> option_named(std::string_view name) {
    if (name == "pure") {
        return cfg::AsmPure;
    }
    if (name == "no_memory") {
        return cfg::AsmNoMemory;
    }
    if (name == "readonly") {
        return cfg::AsmReadonly;
    }
    if (name == "preserves_flags") {
        return cfg::AsmPreservesFlags;
    }
    if (name == "no_return") {
        return cfg::AsmNoReturn;
    }
    return std::nullopt;
}
cfg::AsmDirection direction_named(std::string_view name) {
    return name == "out"       ? cfg::AsmDirection::Out
           : name == "lateout" ? cfg::AsmDirection::LateOut
           : name == "inout"   ? cfg::AsmDirection::InOut
           : name == "sym"     ? cfg::AsmDirection::Sym
                               : cfg::AsmDirection::In;
}
} // namespace

sem::TypeId Collector::gpu_native_expression(NodeId id) {
    const auto call = node(id);
    require_unsafe(id);
    auto module = imported_module(call.name, id);
    if (!module || c_.source_modules[module.value].name != "gpu" || value_binding(call.name)) {
        error(id, "E0617", "gpu.native requires the imported gpu module");
        return {};
    }
    auto member = [&](NodeId arg) -> std::string {
        return arg && node(arg).kind == NodeKind::Member && !node(arg).base() ? name(node(arg).name)
                                                                              : "";
    };
    cfg::GpuNative block;
    if (member(call.gpu_dialect()) != "msl") {
        error(call.gpu_dialect(), "E0617", "unsupported GPU dialect; only .msl is implemented");
        return {};
    }
    auto participation = member(call.gpu_participation());
    if (participation == "subgroup") {
        block.participation = cfg::GpuParticipation::Subgroup;
    } else if (participation != "lane") {
        error(call.gpu_participation() ? call.gpu_participation() : id, "E0617",
              "write participation: .lane or participation: .subgroup");
        return {};
    }
    auto literal = node(call.gpu_template());
    if (literal.kind != NodeKind::String) {
        error(call.gpu_template(), "E0615",
              "a GPU template must be a string literal without interpolation");
        return {};
    }
    if (c_.ast.children(id).size() > cfg::asm_operand_limit) {
        error(id, "E0616", "a GPU template has at most 64 operands");
        return {};
    }
    NodeId output;
    sem::TypeId result;
    for (auto child : c_.ast.children(id)) {
        auto arg = node(child);
        auto spelled = name(arg.name);
        if (arg.asm_register()) {
            error(arg.asm_register(), "E0616", "a GPU operand cannot name a CPU register");
            return {};
        }
        if ((output && node(output).name == arg.name) ||
            std::find(block.names.begin(), block.names.end(), spelled) != block.names.end()) {
            error(child, "E0616", "duplicate GPU operand '" + spelled + "'");
            return {};
        }
        sem::TypeId type;
        if (name(arg.label) == "out") {
            if (output) {
                error(child, "E0616", "a GPU template has exactly one out operand");
                return {};
            }
            output = child;
            type = result = info(child).type = resolve_type(arg.operand());
        } else {
            type = expression(arg.operand());
            block.names.push_back(spelled);
        }
        if (type && type != builtin(mir::Builtin::I32) && type != builtin(mir::Builtin::U32) &&
            type != builtin(mir::Builtin::F32) &&
            sem_.types[type].kind != sem::TypeKind::Parameter) {
            error(arg.operand(), "E0616",
                  "a GPU operand must be i32, u32 or f32, not " + type_name(type));
            return {};
        }
    }
    if (!output) {
        error(id, "E0616", "a GPU template requires one out operand, such as result: out u32");
        return {};
    }
    block.names.push_back(name(node(output).name));
    block.template_span = literal.span;
    block.text = name(literal.name);
    if (auto problem = cfg::gpu_template(block)) {
        auto span = literal.span;
        if (problem->length && block.text.size() <= cfg::asm_template_limit) {
            auto map = map_string_literal(c_.sources.text(span), span.begin);
            if (map && map->decoded == block.text) {
                span.begin = map->source_offset(problem->offset);
                span.end = map->source_offset(problem->offset + problem->length - 1) + 1;
            }
        }
        c_.diagnostics.error("E0615", span, problem->message);
        return {};
    }
    sem_.gpu_native_blocks[id.value] = std::move(block);
    return info(id).type = result;
}

sem::TypeId Collector::asm_expression(NodeId id) {
    const auto syntax = node(id);
    require_unsafe(id);
    auto architecture = c_.module.target.architecture;
    bool valid = true;
    if (architecture != Architecture::Arm64 && !is_x86(architecture)) {
        error(id, "E0824",
              "inline assembly is available on arm64 and x86 targets, not " +
                  std::string(architecture_info(architecture).name));
        valid = false;
    }
    cfg::AsmBlock block;
    struct Entry {
        std::string name;
        NodeId syntax;
        bool referenced = false;
    };
    std::vector<Entry> entries;
    std::vector<sem::TypeId> outputs;
    bool inout = false;
    NodeId options, clobbers, abi;
    for (auto child : c_.ast.children(id)) {
        const auto argument = node(child);
        if (argument.kind == NodeKind::Argument) {
            auto label = name(argument.name);
            auto& slot = label == "options" ? options : label == "clobbers" ? clobbers : abi;
            if (slot) {
                error(child, "E0820", "repeated `" + label + ":`");
                valid = false;
            }
            slot = child;
            continue;
        }
        if (argument.kind != NodeKind::AsmOperand) {
            continue;
        }
        if (entries.size() == cfg::asm_operand_limit) {
            error(child, "E0820",
                  "an asm has at most " + std::to_string(cfg::asm_operand_limit) + " operands");
            valid = false;
            break;
        }
        auto spelled = name(argument.name);
        if (std::any_of(entries.begin(), entries.end(),
                        [&](const Entry& entry) { return entry.name == spelled; })) {
            error(child, "E0820", "repeated asm operand name '" + spelled + "'");
            valid = false;
        }
        cfg::AsmOperand operand;
        operand.direction = direction_named(name(argument.label));
        if (argument.asm_register()) {
            const auto written = node(argument.asm_register());
            auto spelling = name(written.name);
            auto reg = written.kind == NodeKind::String ? asm_register_named(architecture, spelling)
                                                        : std::nullopt;
            bool output = cfg::asm_writes(operand.direction) && !cfg::asm_reads(operand.direction);
            if (!reg) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0822",
                                     "unknown register '" + spelling + "'",
                                     written.span,
                                     {},
                                     {architecture == Architecture::X86
                                          ? "name eax, ecx, edx, esi, edi or xmm0-xmm7"
                                      : architecture == Architecture::X86_64
                                          ? "name a general register or xmm0-xmm15/ymm0-ymm15; "
                                            "rsp, rbp and rbx are reserved"
                                          : "name x0-x30, w0-w30, v0-v31, q/d/s/h/b0-31, fp, lr, "
                                            "ip0 or ip1"},
                                     {}});
                valid = false;
            } else if (auto problem = asm_register_problem(*reg, output, architecture);
                       !problem.empty()) {
                error(argument.asm_register(), "E0822", problem);
                valid = false;
            } else {
                operand.reg = *reg;
                block.uses_ymm |=
                    architecture == Architecture::X86_64 && spelling.starts_with("ymm");
            }
        }
        auto value = argument.operand();
        switch (operand.direction) {
        case cfg::AsmDirection::Scratch: // A template names no scratch operands.
            break;
        case cfg::AsmDirection::In:
            expression(value);
            break;
        case cfg::AsmDirection::Out:
        case cfg::AsmDirection::LateOut:
            info(child).type = resolve_type(value);
            outputs.push_back(info(child).type);
            break;
        case cfg::AsmDirection::InOut: {
            if (node(value).kind != NodeKind::Unary || node(value).op != TokenKind::Amp) {
                error(value, "E0820", "an inout operand names a place: `name: inout &place`");
                valid = false;
                break;
            }
            auto place = node(value).operand();
            info(child).type = expression(place);
            if (!info(place).place || !info(place).writable) {
                error(place, "E0206", "an inout asm operand requires mutable storage");
                valid = false;
            }
            mark_written(place);
            inout = true;
            break;
        }
        case cfg::AsmDirection::Sym: {
            sym_operand_ = true;
            auto type = function_value(value);
            sym_operand_ = false;
            if (!type || info(value).resolution != sem::Resolution::FunctionValue) {
                error(value, "E0822", "a sym operand names a function");
                valid = false;
                break;
            }
            const auto& target = sem_.functions[info(value).target];
            auto plain = [&](sem::TypeId t) {
                return t && (sem_.types.scalar(t) || sem_.types[t].kind == sem::TypeKind::Pointer);
            };
            bool compatible =
                target.generics.empty() && target.evidence.empty() && !target.coroutine() &&
                !target.closure &&
                (target.result == builtin(mir::Builtin::Void) ||
                 target.result == builtin(mir::Builtin::Never) || plain(target.result));
            for (const auto& parameter : target.parameters) {
                compatible &=
                    parameter.convention == mir::Convention::Owned && plain(parameter.type);
            }
            if (!compatible) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0822",
                                     "a sym operand names a function with a C-compatible "
                                     "signature",
                                     node(value).span,
                                     {{target.span, "declared here"}},
                                     {"its parameters and result are owned scalars or raw "
                                      "pointers, and it is not generic, async or using effects"},
                                     {}});
                valid = false;
            }
            break;
        }
        }
        block.operands.push_back(operand);
        entries.push_back({spelled, child});
    }
    for (size_t i = 0; i < block.operands.size(); ++i) {
        const auto& a = block.operands[i];
        if (a.reg.kind == AsmRegisterClass::None) {
            continue;
        }
        for (size_t j = 0; j < i; ++j) {
            const auto& b = block.operands[j];
            if (b.reg != a.reg) {
                continue;
            }
            bool both_read = cfg::asm_reads(a.direction) && cfg::asm_reads(b.direction);
            bool both_write = cfg::asm_writes(a.direction) && cfg::asm_writes(b.direction);
            bool early = (a.direction == cfg::AsmDirection::Out && cfg::asm_reads(b.direction)) ||
                         (b.direction == cfg::AsmDirection::Out && cfg::asm_reads(a.direction));
            if (both_read || both_write || early) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0822",
                     "register " + asm_register_name(a.reg, architecture) +
                         " is already used by '" + entries[j].name + "'",
                     node(node(entries[i].syntax).asm_register()).span,
                     {{node(entries[j].syntax).span, "the other operand"}},
                     {early ? "an out operand is written before the inputs are read; a lateout "
                              "may share an input's register"
                            : "give each input and each output its own register"},
                     {}});
                valid = false;
            }
        }
    }

    const auto template_id = syntax.asm_template();
    const auto literal = node(template_id);
    if (literal.kind != NodeKind::String) {
        error(template_id, "E0820", "an asm template is a string literal without interpolation");
        return {};
    }
    auto text = name(literal.name);
    block.template_span = literal.span;
    auto source = c_.sources.text(literal.span);
    auto map = map_string_literal(source, literal.span.begin);
    if (map && map->decoded != text) {
        map.reset();
    }
    if (map) {
        block.source_map = map->breakpoints;
    }
    auto at = [&](size_t begin, size_t end) -> SourceSpan {
        if (!map || end <= begin) {
            return literal.span;
        }
        return {literal.span.file, map->source_offset(static_cast<uint32_t>(begin)),
                map->source_offset(static_cast<uint32_t>(end - 1)) + 1};
    };
    size_t hashes = source.find_first_not_of('#');
    hashes = hashes == std::string_view::npos ? 0 : hashes;
    if (text.size() > cfg::asm_template_limit ||
        static_cast<size_t>(std::count(text.begin(), text.end(), '\n')) >= cfg::asm_line_limit) {
        error(template_id, "E0820",
              "an asm template holds at most " + std::to_string(cfg::asm_template_limit) +
                  " bytes and " + std::to_string(cfg::asm_line_limit) + " lines");
        return {};
    }
    std::vector<std::string_view> names;
    for (const auto& entry : entries) {
        names.push_back(entry.name);
    }
    auto template_error = [&](size_t begin, size_t end, std::string message,
                              std::vector<std::string> notes = {}, std::vector<FixIt> fixes = {}) {
        c_.diagnostics.emit({Severity::Error,
                             "E0821",
                             std::move(message),
                             at(begin, end),
                             {},
                             std::move(notes),
                             std::move(fixes)});
        valid = false;
    };
    bool unknown_placeholder = false; // Its intended operand would also seem unused.
    cfg::AsmSegment literal_text;
    auto flush = [&] {
        if (!literal_text.text.empty()) {
            block.segments.push_back(std::move(literal_text));
        }
        literal_text = {};
    };
    for (size_t i = 0; i < text.size();) {
        char c = text[i];
        if ((c == '{' || c == '}') && i + 1 < text.size() && text[i + 1] == c) {
            if (literal_text.text.empty()) {
                literal_text.offset = static_cast<uint32_t>(i);
            }
            literal_text.text += c;
            i += 2;
            continue;
        }
        if (c == '}') {
            template_error(
                i, i + 1, "unmatched '}' in an asm template", {"write '}}' for a literal brace"},
                map ? std::vector<FixIt>{{at(i, i + 1), "}}", true, 0}} : std::vector<FixIt>{});
            ++i;
            continue;
        }
        if (c != '{') {
            if (literal_text.text.empty()) {
                literal_text.offset = static_cast<uint32_t>(i);
            }
            literal_text.text += c;
            ++i;
            continue;
        }
        auto close = text.find_first_of("}{\n", i + 1);
        if (close == std::string::npos || text[close] != '}') {
            template_error(i, i + 1, "unclosed placeholder in an asm template",
                           {"write {name} for an operand, or '{{' for a literal brace"});
            ++i;
            continue;
        }
        auto inside = std::string_view(text).substr(i + 1, close - i - 1);
        auto colon = inside.find(':');
        auto operand_name = inside.substr(0, colon);
        auto modifier =
            colon == std::string_view::npos ? std::string_view{} : inside.substr(colon + 1);
        cfg::AsmSegment placeholder;
        placeholder.offset = static_cast<uint32_t>(i);
        auto found = std::find(names.begin(), names.end(), operand_name);
        if (!identifier(operand_name)) {
            template_error(i, close + 1, "malformed placeholder '{" + std::string(inside) + "}'",
                           {"write {name} or {name:modifier}"});
        } else if (found == names.end()) {
            unknown_placeholder = true;
            std::vector<FixIt> fixes;
            if (auto nearest = nearest_spelling(operand_name, names); nearest && map) {
                fixes.push_back(
                    {at(i + 1, i + 1 + operand_name.size()), std::string(*nearest), true, 0});
            }
            template_error(i + 1, i + 1 + operand_name.size(),
                           "unknown asm operand '" + std::string(operand_name) + "'", {},
                           std::move(fixes));
        } else {
            auto index = static_cast<size_t>(found - names.begin());
            entries[index].referenced = true;
            placeholder.operand = static_cast<uint32_t>(index);
            if (colon != std::string_view::npos) {
                if (modifier.size() != 1 ||
                    std::string_view(architecture == Architecture::X86      ? "bwdx"
                                     : architecture == Architecture::X86_64 ? "bwdqxy"
                                                                            : "wxbhsdq")
                            .find(modifier[0]) == std::string_view::npos ||
                    block.operands[index].direction == cfg::AsmDirection::Sym) {
                    template_error(
                        i + 1 + colon + 1, close,
                        "invalid operand modifier '" + std::string(modifier) + "'",
                        {architecture == Architecture::X86
                             ? "general registers take b, w or d and XMM registers take x"
                         : architecture == Architecture::X86_64
                             ? "general registers take b, w, d or q; vector registers "
                               "take x (XMM) or y (YMM); sym operands take none"
                             : "general registers take w or x; vector registers take b, "
                               "h, s, d or q; sym operands take none"});
                } else {
                    placeholder.modifier = modifier[0];
                    block.uses_ymm |= architecture == Architecture::X86_64 && modifier[0] == 'y';
                }
            }
        }
        flush();
        block.segments.push_back(std::move(placeholder));
        i = close + 1;
    }
    flush();
    // Text that means different things on macOS and Linux: `;` (a comment on Darwin, a
    // separator on ELF) and named labels (which collide after inlining or instantiation).
    {
        bool block_comment = false;
        size_t line_start = 0;
        for (size_t i = 0; i <= text.size(); ++i) {
            if (i < text.size() && text[i] != '\n') {
                continue;
            }
            auto line = std::string_view(text).substr(line_start, i - line_start);
            bool quoted = false, label_checked = false;
            for (size_t k = 0; k < line.size(); ++k) {
                if (block_comment) {
                    if (line.substr(k, 2) == "*/") {
                        block_comment = false;
                        ++k;
                    }
                    continue;
                }
                if (!quoted && line.substr(k, 2) == "//") {
                    break;
                }
                if (!quoted && line.substr(k, 2) == "/*") {
                    block_comment = true;
                    ++k;
                    continue;
                }
                if (line[k] == '"') {
                    quoted = !quoted;
                }
                if (!quoted && line[k] == ';' && architecture == Architecture::Arm64) {
                    auto offset = line_start + k;
                    template_error(
                        offset, offset + 1,
                        "';' in an asm template separates instructions on Linux but starts a "
                        "comment on macOS",
                        {"put each instruction on its own line"},
                        map ? std::vector<FixIt>{{at(offset, offset + 1),
                                                  "\\" + std::string(hashes, '#') + "n", true, 0}}
                            : std::vector<FixIt>{});
                }
                if (!label_checked && line[k] != ' ' && line[k] != '\t') {
                    label_checked = true;
                    auto end = k;
                    while (end < line.size() &&
                           (std::isalnum(static_cast<unsigned char>(line[end])) ||
                            line[end] == '_' || line[end] == '.' || line[end] == '$')) {
                        ++end;
                    }
                    if (end > k && end < line.size() && line[end] == ':' &&
                        line.substr(k, end - k).find_first_not_of("0123456789") !=
                            std::string_view::npos) {
                        template_error(line_start + k, line_start + end,
                                       "named labels collide when a function is inlined or "
                                       "instantiated twice",
                                       {"use a numeric local label such as `1:`, referred to "
                                        "as `1b` (backward) or `1f` (forward)"});
                    }
                }
            }
            line_start = i + 1;
        }
    }
    for (size_t i = 0; i < entries.size() && !unknown_placeholder; ++i) {
        if (!entries[i].referenced && block.operands[i].reg.kind == AsmRegisterClass::None) {
            const auto operand = node(entries[i].syntax);
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0821",
                 "asm operand '" + entries[i].name + "' is never used in the template",
                 {operand.span.file, operand.name_offset,
                  operand.name_offset + static_cast<uint32_t>(entries[i].name.size())},
                 {},
                 {"name it in the template as {" + entries[i].name +
                  "}, or give it an explicit register"},
                 {}});
            valid = false;
        }
    }

    if (options) {
        auto value = node(options).operand();
        std::vector<NodeId> items;
        if (node(value).kind == NodeKind::Array) {
            for (auto item : c_.ast.children(value)) {
                items.push_back(item);
            }
        } else {
            items.push_back(value);
        }
        static constexpr std::string_view option_names[] = {"pure", "no_memory", "readonly",
                                                            "preserves_flags", "no_return"};
        for (auto item : items) {
            const auto written = node(item);
            bool member = written.kind == NodeKind::Member && !written.base() && written.name;
            auto option = member ? option_named(name(written.name)) : std::nullopt;
            if (option) {
                block.options |= *option;
                continue;
            }
            // A leading-dot member's span is its '.'; the diagnostic covers the name too.
            SourceSpan range =
                member ? SourceSpan{written.span.file, written.span.begin,
                                    written.name_offset +
                                        static_cast<uint32_t>(name(written.name).size())}
                       : written.span;
            Diagnostic diagnostic{Severity::Error,
                                  "E0823",
                                  member ? "unknown asm option '." + name(written.name) + "'"
                                         : "write asm options as .pure or [.pure, .no_memory]",
                                  range,
                                  {},
                                  {"options: .pure, .no_memory, .readonly, .preserves_flags, "
                                   ".no_return"},
                                  {}};
            if (member) {
                auto spelled = name(written.name);
                if (auto nearest = nearest_spelling(spelled, option_names)) {
                    diagnostic.fixes.push_back({range, "." + std::string(*nearest), true, 0});
                }
            }
            c_.diagnostics.emit(std::move(diagnostic));
            valid = false;
        }
    }
    if (clobbers) {
        auto value = node(clobbers).operand();
        if (node(value).kind != NodeKind::Array) {
            error(value, "E0823", "clobbers are a list of register names: [\"x9\", \"v0\"]");
            valid = false;
        } else {
            auto items = c_.ast.children(value);
            if (items.size() > cfg::asm_clobber_limit) {
                error(value, "E0820",
                      "an asm has at most " + std::to_string(cfg::asm_clobber_limit) + " clobbers");
                valid = false;
            }
            for (auto item : items) {
                const auto written = node(item);
                auto spelled = written.kind == NodeKind::String ? name(written.name) : "";
                if (spelled == "fpcr" || spelled == "fpsr") {
                    error(item, "E0823",
                          spelled + " cannot be clobbered: assembly must restore it");
                    valid = false;
                    continue;
                }
                if (spelled == "nzcv" || spelled == "cc") {
                    error(item, "E0823",
                          "the flags are clobbered unless the asm has .preserves_flags");
                    valid = false;
                    continue;
                }
                auto reg = asm_register_named(architecture, spelled);
                if (!reg) {
                    error(item, "E0822", "unknown register '" + spelled + "'");
                    valid = false;
                } else if (auto problem = asm_register_problem(*reg, true, architecture);
                           !problem.empty()) {
                    error(item, "E0822", problem);
                    valid = false;
                } else if (reg->kind == AsmRegisterClass::General) {
                    block.general_clobbers |= 1u << reg->number;
                } else {
                    block.vector_clobbers |= 1u << reg->number;
                    block.uses_ymm |=
                        architecture == Architecture::X86_64 && spelled.starts_with("ymm");
                }
            }
        }
    }
    if (abi) {
        const auto written = node(node(abi).operand());
        if (written.kind != NodeKind::Member || written.base() || name(written.name) != "c") {
            error(node(abi).operand(), "E0823", "clobber_abi takes .c");
            valid = false;
        } else {
            if (architecture == Architecture::X86) {
                block.general_clobbers |= 0x7;
                if (c_.module.target.simd)
                    block.vector_clobbers |= 0xff;
            } else if (architecture == Architecture::X86_64) {
                // rax, rcx, rdx, rsi, rdi, r8-r11 and every XMM register.
                block.general_clobbers |= 0x0fc7u;
                block.vector_clobbers |= 0xffffu;
            } else {
                // A C call may change x0-x17, x30, every vector register and the flags; x18 is
                // a temporary unless the target reserves it (macOS, environments without a
                // runtime).
                block.general_clobbers |= 0x3FFFFu | (1u << 30);
                if (!target_reserves_platform_register(c_.module.target)) {
                    block.general_clobbers |= 1u << 18;
                }
                // Without FP/SIMD registers the C code it calls does not use them either.
                block.vector_clobbers = c_.module.target.simd ? ~0u : 0u;
            }
        }
    }
    bool naked = function_ && function_.value < sem_.functions.size() &&
                 sem_.functions[function_.value].naked;
    if (naked) {
        bool other_operands =
            std::any_of(block.operands.begin(), block.operands.end(), [](const auto& operand) {
                return operand.direction != cfg::AsmDirection::Sym;
            });
        if (other_operands || options || clobbers || abi) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0827",
                                 "the asm of a naked function takes only sym operands",
                                 syntax.span,
                                 {},
                                 {"its arguments arrive in the C calling convention's registers; "
                                  "it returns with its own `ret` and has no options or clobbers"},
                                 {}});
            valid = false;
        }
        block.naked = true;
        block.options = cfg::AsmNoReturn;
    }
    auto option_error = [&](std::string message) {
        error(id, "E0823", std::move(message));
        valid = false;
    };
    bool pure = block.has(cfg::AsmPure);
    if (pure && !block.has(cfg::AsmNoMemory) && !block.has(cfg::AsmReadonly)) {
        option_error(".pure assembly also states .no_memory or .readonly");
    }
    if (pure && outputs.empty() && !inout) {
        option_error(".pure assembly needs outputs: without them it does nothing");
    }
    if (block.has(cfg::AsmNoMemory) && block.has(cfg::AsmReadonly)) {
        option_error(".no_memory and .readonly exclude each other");
    }
    if (block.has(cfg::AsmNoReturn) && (!outputs.empty() || inout)) {
        option_error(".no_return assembly has no outputs");
    }
    if (block.has(cfg::AsmPreservesFlags) && abi) {
        option_error("clobber_abi: .c clobbers the flags; remove .preserves_flags");
    }
    if (!valid) {
        return {};
    }
    sem_.asm_blocks[id.value] = std::move(block);
    if (sem_.asm_blocks[id.value].has(cfg::AsmNoReturn)) {
        info(id).no_completion = true;
        return info(id).type = builtin(mir::Builtin::Never);
    }
    return info(id).type = outputs.empty()       ? builtin(mir::Builtin::Void)
                           : outputs.size() == 1 ? outputs[0]
                                                 : sem_.types.tuple(outputs);
}
void Collector::naked_declaration(NodeId id, NodeId attribute, const sem::Function& function,
                                  sem::TypeId owner, std::string_view conflict) {
    const auto syntax = node(id);
    std::string problem;
    if (!conflict.empty()) {
        problem = "@naked cannot be combined with " + std::string(conflict);
    } else if (owner) {
        problem = "a naked function cannot be a method";
    } else if (!function.unsafe) {
        problem = "a naked function is declared `unsafe func`: its body is assembly";
    } else if (!function.exported &&
               (!function.parameters.empty() || function.result != builtin(mir::Builtin::Never))) {
        problem = "a naked function without @export is a code block: it takes no parameters "
                  "and returns Never (@export(\"C\") gives it a calling convention)";
    } else if (!function.generics.empty() || function.async || !function.evidence.empty()) {
        problem = "a naked function cannot be generic, async or use effects";
    } else {
        std::span<const NodeId> statements;
        if (syntax.body()) {
            statements = c_.ast.children(syntax.body());
        }
        bool one_asm = statements.size() == 1 &&
                       node(statements[0]).kind == NodeKind::ExpressionStatement &&
                       node(node(statements[0]).operand()).kind == NodeKind::Asm;
        if (!one_asm) {
            problem = "a naked function's body is exactly one asm statement";
        }
    }
    if (!problem.empty()) {
        error(attribute, "E0827", problem);
    }
}
} // namespace yugo::detail
