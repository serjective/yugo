#include "collect.h"
#include <algorithm>

namespace yugo::detail {
std::optional<Label> Collector::immovable_origin(sem::TypeId type, unsigned depth) {
    if (!sem_.types.valid(type) || depth > 64) {
        return std::nullopt;
    }
    const auto& metadata = sem_.types[type];
    switch (metadata.kind) {
    case sem::TypeKind::Parameter: {
        const auto& parameter = sem_.types.parameter(std::get<sem::ParameterId>(metadata.data));
        if (!parameter.maybe_immovable || !parameter.syntax) {
            return std::nullopt;
        }
        return Label{node(parameter.syntax).span,
                     "'" + type_name(type) + "' is declared '?Movable' here"};
    }
    case sem::TypeKind::Record:
    case sem::TypeKind::Tuple: {
        const auto& record = sem_.types.record(type);
        if (record.immovable) {
            auto declaration = metadata.declaration;
            if (!declaration && metadata.definition) {
                declaration = sem_.types[metadata.definition].declaration;
            }
            if (!declaration) {
                return std::nullopt;
            }
            const auto& syntax = node(declaration);
            auto length = static_cast<uint32_t>(name(syntax.name).size());
            return Label{{syntax.span.file, syntax.name_offset, syntax.name_offset + length},
                         "'" + type_name(type) + "' is declared immovable here"};
        }
        for (const auto& field : record.fields) {
            if (auto found = immovable_origin(field.type, depth + 1)) {
                return found;
            }
        }
        return std::nullopt;
    }
    case sem::TypeKind::Enum:
        for (const auto& variant : sem_.types.enumeration(type).variants) {
            if (auto found = immovable_origin(variant.payload, depth + 1)) {
                return found;
            }
        }
        return std::nullopt;
    case sem::TypeKind::Array:
        return immovable_origin(sem_.types.array(type).element, depth + 1);
    case sem::TypeKind::ManualStorage:
        return immovable_origin(sem_.types.manual_storage(type).element, depth + 1);
    case sem::TypeKind::Cell:
        return immovable_origin(sem_.types.cell(type).element, depth + 1);
    default:
        return std::nullopt;
    }
}
void Collector::immovable_parameter(const sem::Function& function, size_t index) {
    const auto& parameter = function.parameters[index];
    const auto& syntax = node(function.syntax);
    auto inputs = c_.ast.children(function.syntax);
    auto offset = function.parameters.size() - std::min(function.parameters.size(), inputs.size());
    bool declared = syntax.kind == NodeKind::Function &&
                    function.parameters.size() >= inputs.size() && offset <= 1;
    if (declared && parameter.name == "self" && index == 0 && offset == 1) {
        std::vector<FixIt> fixes;
        std::string_view text = c_.sources.file(syntax.span.file).text;
        auto end = syntax.span.begin;
        while (end > 0 && (text[end - 1] == ' ' || text[end - 1] == '\t')) {
            --end;
        }
        constexpr std::string_view word = "consuming";
        if (end >= word.size() && text.substr(end - word.size(), word.size()) == word) {
            fixes.push_back(
                {{syntax.span.file, static_cast<uint32_t>(end - word.size()), syntax.span.begin},
                 "",
                 false});
        }
        immovable_error(
            syntax.span,
            "'" + type_name(parameter.type) + "' is immovable; a consuming method would move self",
            parameter.type, {"borrow self, or mark the method 'mutating' to change it in place"},
            std::move(fixes));
        return;
    }
    if (declared && index >= offset) {
        const auto& input = node(inputs[index - offset]);
        std::vector<FixIt> fixes;
        if (input.annotation()) {
            auto at = node(input.annotation()).span;
            fixes.push_back({{at.file, at.begin, at.begin}, "borrowing ", false});
        }
        immovable_error(input.span,
                        "'" + type_name(parameter.type) +
                            "' is immovable; an owned parameter would move it",
                        parameter.type,
                        {"pass it 'borrowing', 'inout' or 'out'; a caller cannot move an "
                         "immovable value into an owned parameter"},
                        std::move(fixes));
        return;
    }
    immovable_error(syntax.span,
                    "'" + type_name(parameter.type) + "' is immovable; parameter '" +
                        parameter.name + "' would move it",
                    parameter.type, {"pass it 'borrowing', 'inout' or 'out'"});
}
void Collector::immovable_input(NodeId input, sem::TypeId type) {
    auto annotation = node(input).kind == NodeKind::Parameter ? node(input).annotation() : input;
    std::vector<FixIt> fixes;
    if (annotation) {
        auto at = node(annotation).span;
        fixes.push_back({{at.file, at.begin, at.begin}, "borrowing ", false});
    }
    immovable_error(node(input).span,
                    "'" + type_name(type) + "' is immovable; an owned parameter would move it",
                    type, {"pass it 'borrowing', 'inout' or 'out'"}, std::move(fixes));
}
void Collector::immovable_error(SourceSpan span, std::string message, sem::TypeId type,
                                std::vector<std::string> notes, std::vector<FixIt> fixes,
                                std::vector<Label> labels) {
    if (auto origin = immovable_origin(type)) {
        labels.push_back(std::move(*origin));
    }
    c_.diagnostics.emit({Severity::Error, "E0848", std::move(message), span, std::move(labels),
                         std::move(notes), std::move(fixes)});
}
}
