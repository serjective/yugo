#include "collect.h"

namespace yugo::detail {
uint64_t Collector::small_vector(sem::TypeId type, sem::TypeId element) {
    if (!sem_.types.valid(type) || sem_.types[type].kind != sem::TypeKind::Record ||
        !sem_.types.record(type).simd || sem_.types.record(type).fields.size() != 1) {
        return 0;
    }
    auto lanes = sem_.types.record(type).fields[0].type;
    if (!sem_.types.valid(lanes) || sem_.types[lanes].kind != sem::TypeKind::Array) {
        return 0;
    }
    const auto& array = sem_.types.array(lanes);
    if (array.element != element || array.count.parameter || array.count.value < 2 ||
        array.count.value > 4) {
        return 0;
    }
    return array.count.value;
}
bool Collector::stage_interface(sem::TypeId type, SourceSpan where, const Label& marked,
                                sem::Entry& entry) {
    auto invalid = [&](SourceSpan span, std::string message, std::vector<std::string> notes = {}) {
        c_.diagnostics.emit(
            {Severity::Error, "E0612", std::move(message), span, {marked}, std::move(notes), {}});
        return false;
    };
    const auto& t = sem_.types[type];
    auto spelled = "'" + t.name + "'";
    if (t.kind != sem::TypeKind::Record || !t.declaration || t.definition ||
        !t.parameters.empty() || node(t.declaration).kind != NodeKind::Struct) {
        return invalid(where, "a stage struct is a plain, non-generic struct, not " + spelled,
                       {"declare one with an @position field: `struct V { @position var p: "
                        "simd.Vector<f32, 4> ... }`"});
    }
    const auto& record = sem_.types.record(type);
    if (record.noncopyable || record.scoped || record.declared_destructor || record.simd ||
        record.matrix || record.union_layout) {
        return invalid(where, "a stage struct is plain data; " + spelled + " is not");
    }
    auto f32 = sem::builtin(mir::Builtin::F32), i32 = sem::builtin(mir::Builtin::I32),
         u32 = sem::builtin(mir::Builtin::U32);
    std::vector<NodeId> members;
    for (auto member : c_.ast.children(t.declaration)) {
        if (node(member).kind == NodeKind::Field) {
            members.push_back(member);
        }
    }
    if (members.size() != record.fields.size()) {
        return invalid(where, "declare every stage field explicitly on " + spelled);
    }
    bool valid = true;
    std::optional<uint32_t> position;
    entry.varyings.clear();
    for (uint32_t i = 0; i < members.size(); ++i) {
        auto field = record.fields[i].type;
        bool clip = false, flat = false, linear = false;
        for (auto attribute : c_.ast.children(node(members[i]).attributes)) {
            auto spelling = name(node(attribute).name);
            bool* flag = spelling == "position"         ? &clip
                         : spelling == "flat"           ? &flat
                         : spelling == "no_perspective" ? &linear
                                                        : nullptr;
            if (flag && std::exchange(*flag, true)) {
                valid = invalid(node(attribute).span, "duplicate @" + spelling + " on stage field");
            }
        }
        auto span = node(members[i]).span;
        if (clip) {
            if (position) {
                valid = invalid(span, "a stage struct has one @position field",
                                {"the other field is " + record.fields[*position].name});
            } else if (small_vector(field, f32) != 4 || flat || linear) {
                valid = invalid(span, "@position marks a simd.Vector<f32, 4>, without "
                                      "@flat or @no_perspective");
            }
            position = i;
            continue;
        }
        auto integer =
            field == i32 || field == u32 || small_vector(field, i32) || small_vector(field, u32);
        auto lanes = field == f32 || field == i32 || field == u32
                         ? 1
                         : std::max({small_vector(field, f32), small_vector(field, i32),
                                     small_vector(field, u32)});
        if (!lanes) {
            valid =
                invalid(span, "a varying is an f32, i32 or u32 or a 2-4-lane simd.Vector of them, "
                              "not '" +
                                  sem_.types[field].name + "'");
            continue;
        }
        if (flat && linear) {
            valid = invalid(span, "a varying is @flat or @no_perspective, not both");
            continue;
        }
        if (integer && !flat) {
            valid = invalid(span, "an integer varying is @flat",
                            {"only floating-point varyings are interpolated"});
            continue;
        }
        entry.varyings.push_back({i, flat     ? cfg::Interpolation::Flat
                                     : linear ? cfg::Interpolation::NoPerspective
                                              : cfg::Interpolation::Perspective});
    }
    if (!position) {
        return invalid(where, spelled + " has no @position field",
                       {"a vertex function's clip-space position: `@position var p: "
                        "simd.Vector<f32, 4>`"});
    }
    entry.position = *position;
    return valid;
}
bool Collector::color_output(sem::TypeId type, SourceSpan where, const Label& marked) {
    auto f32 = sem::builtin(mir::Builtin::F32);
    auto color = [&](sem::TypeId t) { return t == f32 || small_vector(t, f32); };
    if (color(type)) {
        return true;
    }
    const auto& t = sem_.types[type];
    if (t.kind == sem::TypeKind::Record && t.declaration && !t.definition && t.parameters.empty() &&
        node(t.declaration).kind == NodeKind::Struct) {
        const auto& record = sem_.types.record(type);
        bool plain = !record.noncopyable && !record.scoped && !record.declared_destructor &&
                     !record.matrix && !record.union_layout && !record.fields.empty();
        for (const auto& field : record.fields) {
            plain = plain && color(field.type);
        }
        if (plain) {
            return true;
        }
    }
    c_.diagnostics.emit({Severity::Error,
                         "E0613",
                         "a fragment function returns an f32, a simd.Vector<f32, 2-4>, or a "
                         "struct of them (one field per color target), not '" +
                             t.name + "'",
                         where,
                         {marked},
                         {"return an Optional of it to discard the fragment"},
                         {}});
    return false;
}
void Collector::shader_declaration(NodeId id) {
    const auto syntax = node(id);
    std::vector<std::pair<NodeId, std::string>> marks;
    for (auto attribute : c_.ast.children(syntax.attributes)) {
        auto spelling = std::string(name(node(attribute).name));
        if (spelling == "kernel" || spelling == "vertex" || spelling == "fragment") {
            marks.emplace_back(attribute, spelling);
        }
    }
    auto graphics = std::find_if(marks.begin(), marks.end(),
                                 [](const auto& mark) { return mark.second != "kernel"; });
    auto stage = graphics->second == "vertex" ? cfg::EntryStage::Vertex : cfg::EntryStage::Fragment;
    auto attribute = graphics->first;
    auto what = std::string(cfg::entry_stage_name(stage)) + " function";
    const auto marked = Label{node(attribute).span, "marked as a " + what + " here"};
    if (marks.size() > 1) {
        auto other = marks[0].first == attribute ? marks[1].first : marks[0].first;
        c_.diagnostics.emit({Severity::Error,
                             "E0611",
                             "a function is one GPU entry point, marked once",
                             node(other).span,
                             {marked},
                             {},
                             {}});
        return;
    }
    bool valid = true;
    auto invalid = [&](SourceSpan span, std::string message, std::vector<std::string> notes = {}) {
        c_.diagnostics.emit(
            {Severity::Error, "E0611", std::move(message), span, {marked}, std::move(notes), {}});
        valid = false;
    };
    const SourceSpan declared{syntax.span.file, syntax.name_offset,
                              syntax.name_offset + static_cast<uint32_t>(name(syntax.name).size())};
    if (auto arguments = c_.ast.children(attribute); arguments.size()) {
        invalid(joined(node(arguments.front()).span, node(arguments.back()).span),
                "@" + graphics->second + " takes no arguments");
    }
    if (syntax.generics.count) {
        invalid(declared, "a " + what + " is not generic");
    } else if (syntax.modifiers & Async) {
        invalid(declared, "a " + what + " cannot be async");
    } else if (syntax.marks & Generator) {
        invalid(declared, "a generator cannot be a " + what);
    } else if (syntax.modifiers & CompileTime) {
        invalid(declared, "a const function cannot be a " + what);
    }
    if (!valid) {
        return;
    }
    if (name(syntax.name) == "main") {
        invalid(declared, "'main' cannot be a " + what);
    }
    auto found = sem_.names.find(qualified_name(id));
    if (found == sem_.names.end() || sem_.functions[found->second.value].syntax != id) {
        return;
    }
    const auto& function = sem_.functions[found->second.value];
    if (function.external || function.exported) {
        invalid(declared, "a " + what + " cannot have C linkage");
    }
    if (function.poisoned) {
        return;
    }
    auto info =
        sem_.types.named(stage == cfg::EntryStage::Vertex ? "gpu.VertexInfo" : "gpu.FragmentInfo");
    if (!info) {
        invalid(declared, what + "s require the gpu module",
                {"import gpu to use VertexInfo and FragmentInfo"});
        return;
    }
    auto fields_of = [&](sem::TypeId type) -> const std::vector<sem::Field>* {
        return sem_.types[type].kind == sem::TypeKind::Record ? &sem_.types.record(type).fields
                                                              : nullptr;
    };
    if (!cfg::info_contract(stage, info, sem::builtin(mir::Builtin::U32),
                            sem::builtin(mir::Builtin::Bool), fields_of)) {
        c_.diagnostics.emit({Severity::Error,
                             "E0901",
                             sem_.types[info].name + " differs from the compiler's contract",
                             declared,
                             {},
                             {},
                             {}});
        return;
    }
    const auto parameters_span = c_.ast.children(id);
    const std::vector<NodeId> parameters(parameters_span.begin(), parameters_span.end());
    auto whole = [&](NodeId parameter) {
        auto annotation = node(parameter).annotation();
        return annotation ? joined(node(parameter).span, node(annotation).span)
                          : node(parameter).span;
    };
    if (parameters.empty() || function.parameters.front().type != info ||
        function.parameters.front().convention != mir::Convention::Owned) {
        invalid(parameters.empty() ? declared : whole(parameters.front()),
                "a " + what + "'s first parameter is " + sem_.types[info].name);
        return;
    }
    sem::Entry entry;
    entry.stage = stage;
    entry.info = info;
    entry.function = found->second;
    entry.span = declared;
    size_t first_resource = 1;
    auto result_span = syntax.return_type() ? node(syntax.return_type()).span : declared;
    if (stage == cfg::EntryStage::Vertex) {
        entry.stage_struct = function.result;
        if (!stage_interface(function.result, result_span, marked, entry)) {
            return;
        }
    } else {
        if (parameters.size() < 2 || function.parameters[1].convention != mir::Convention::Owned) {
            invalid(parameters.size() < 2 ? declared : whole(parameters[1]),
                    "a fragment function's second parameter is the stage struct its vertex "
                    "function returns");
            return;
        }
        entry.stage_struct = function.parameters[1].type;
        auto annotation = node(parameters[1]).annotation();
        if (!stage_interface(entry.stage_struct,
                             annotation ? node(annotation).span : node(parameters[1]).span, marked,
                             entry)) {
            return;
        }
        first_resource = 2;
        auto result = function.result;
        if (sem_.types[result].kind == sem::TypeKind::Enum &&
            sem_.types.enumeration(result).family == mir::EnumFamily::Optional) {
            entry.discards = true;
            result = sem_.types.record(sem_.types.enumeration(result).variants[1].payload)
                         .fields[0]
                         .type;
        }
        if (!color_output(result, result_span, marked)) {
            return;
        }
        entry.output = result;
    }
    std::vector<sem::TypeId> hosts;
    for (size_t i = first_resource; i < function.parameters.size() && i < parameters.size(); ++i) {
        const auto& parameter = function.parameters[i];
        auto annotation = node(parameters[i]).annotation();
        auto where = annotation ? node(annotation).span : node(parameters[i]).span;
        if (parameter.convention != mir::Convention::Owned) {
            invalid(whole(parameters[i]), what + " parameters are passed by value");
            continue;
        }
        if (!parameter.type) {
            valid = false;
            continue;
        }
        sem::EntryParameter mapped;
        const auto& type = sem_.types[parameter.type];
        if (type.definition && sem_.types[type.definition].name == "gpu.TextureRead") {
            if (stage != cfg::EntryStage::Fragment) {
                invalid(where, "gpu.TextureRead is a fragment shader parameter");
                continue;
            }
            mapped.kind = sem::EntryParameter::Kind::TextureRead;
            mapped.host = mapped.device = parameter.type;
        } else if (!kernel_parameter(parameter.type, where, marked, false, mapped)) {
            valid = false;
            continue;
        } else if (mapped.kind != sem::EntryParameter::Kind::Value &&
                   mapped.kind != sem::EntryParameter::Kind::ReadSpan) {
            auto allowed = stage == cfg::EntryStage::Fragment
                               ? "plain values, ReadSpans and gpu.TextureRead"
                               : "plain values and ReadSpans";
            invalid(where, "unsupported parameter '" + type.name + "' in a " + what,
                    {std::string("use ") + allowed});
            continue;
        }
        mapped.argument = static_cast<uint32_t>(hosts.size());
        hosts.push_back(mapped.host);
        entry.parameters.push_back(mapped);
    }
    if (!valid) {
        return;
    }
    entry.arguments = hosts.size() == 1 ? hosts.front() : sem_.types.tuple(hosts);
    if (sem_.entries.size() >= 65536) {
        error(id, "E0900", "GPU entry point count exceeds the limit of 65536");
        return;
    }
    sem_.entries.push_back(std::move(entry));
}
} // namespace yugo::detail
