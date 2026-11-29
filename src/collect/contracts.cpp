#include "collect.h"
#include "yugo/cfg/scoped.h"

namespace yugo::detail {
namespace {
bool digits(std::string_view text) {
    return !text.empty() &&
           std::all_of(text.begin(), text.end(), [](char c) { return c >= '0' && c <= '9'; });
}
}
std::optional<cfg::BorrowSource> Collector::dependency_source(NodeId owner, NodeId dependency,
                                                              uint32_t input, sem::TypeId type,
                                                              const std::string& code) {
    cfg::BorrowSource source{input};
    info(dependency).type = type;
    auto receiver = dependency;
    for (auto segment : c_.ast.children(node(dependency).dependency_path())) {
        if (source.path.size() >= 256) {
            error(segment, "E0900", "borrow source path exceeds 256 fields");
            return std::nullopt;
        }
        complete_type_headers(type);
        auto text = name(node(segment).name);
        auto kind = sem_.types[type].kind;
        if ((kind != sem::TypeKind::Record && kind != sem::TypeKind::Tuple) ||
            sem_.types.record(type).union_layout) {
            error(segment, code,
                  "a 'from' input path selects only struct or tuple fields; '" + type_name(type) +
                      "' cannot be projected");
            return std::nullopt;
        }
        const auto& fields = sem_.types.record(type).fields;
        uint32_t field = UINT32_MAX;
        if (kind == sem::TypeKind::Tuple && digits(text)) {
            field = text.size() > 9 ? UINT32_MAX : static_cast<uint32_t>(std::stoul(text));
        } else if (kind == sem::TypeKind::Record) {
            for (uint32_t i = 0; i < fields.size(); ++i) {
                if (fields[i].name == text) {
                    field = i;
                    break;
                }
            }
        }
        if (field >= fields.size()) {
            error(segment, code, "'" + type_name(type) + "' has no input field '" + text + "'");
            return std::nullopt;
        }
        check_field_access(type, field, segment);
        if (exported_access(node(owner).modifiers)) {
            auto declaration = sem_.types[type].declaration;
            uint32_t index = 0;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind == NodeKind::Field && index++ == field &&
                    exposes(node(owner).modifiers, node(member).modifiers)) {
                    bool everywhere = access_rank(node(owner).modifiers) == 3;
                    c_.diagnostics.emit(
                        {Severity::Error,
                         code,
                         everywhere ? "a public 'from' path must name public fields"
                                    : "a package 'from' path must name package or "
                                      "public fields",
                         node(segment).span,
                         {{node(member).span, everywhere ? "this field is not public"
                                                         : "this field is internal to its module"}},
                         {"use the whole input dependency to keep storage opaque"},
                         {}});
                    return std::nullopt;
                }
            }
        }
        source.path.push_back(field);
        type = fields[field].type;
        info(segment).resolution = sem::Resolution::Field;
        info(segment).target = field;
        info(segment).receiver = receiver;
        info(segment).type = type;
        receiver = segment;
    }
    return source;
}
bool Collector::labelled_dependencies(Slice entries) const {
    auto children = c_.ast.children(entries);
    return !children.empty() && c_.ast[children.front()].kind == NodeKind::BorrowComponent;
}
sem::TypeId Collector::contract_wrapper(sem::TypeId type, std::vector<uint32_t>& path) {
    for (unsigned depth = 0; depth < 256 && sem_.types[type].kind == sem::TypeKind::Enum; ++depth) {
        const auto& enumeration = sem_.types.enumeration(type);
        uint32_t variant = enumeration.family == mir::EnumFamily::Optional ? 1u
                           : enumeration.family == mir::EnumFamily::Result ? 0u
                                                                           : UINT32_MAX;
        if (variant == UINT32_MAX) {
            break;
        }
        path.push_back(variant);
        path.push_back(0);
        type = sem_.types.record(enumeration.variants[variant].payload).fields.at(0).type;
    }
    return type;
}
std::string Collector::component_name(sem::TypeId result, const std::vector<uint32_t>& path) {
    std::string text;
    auto type = result;
    for (size_t i = 0; i < path.size(); ++i) {
        const auto& data = sem_.types[type];
        if (data.kind == sem::TypeKind::Enum) {
            const auto& enumeration = sem_.types.enumeration(type);
            const auto& variant = enumeration.variants.at(path[i]);
            bool transparent = (enumeration.family == mir::EnumFamily::Optional && path[i] == 1) ||
                               (enumeration.family == mir::EnumFamily::Result && path[i] == 0);
            if (!transparent) {
                text += (text.empty() ? "" : ".") + variant.name;
            }
            type = variant.payload;
            if (i + 1 < path.size()) {
                type = sem_.types.record(type).fields.at(path[++i]).type;
            }
            continue;
        }
        if (data.kind != sem::TypeKind::Record && data.kind != sem::TypeKind::Tuple) {
            break;
        }
        const auto& field = sem_.types.record(type).fields.at(path[i]);
        text += data.kind == sem::TypeKind::Tuple ? "." + std::to_string(path[i])
                                                  : (text.empty() ? "" : ".") + field.name;
        type = field.type;
    }
    return text.empty() ? "the whole result" : "'" + text + "'";
}
cfg::BorrowContract Collector::labelled_contract(NodeId owner, sem::TypeId result, Slice entries,
                                                 const DependencyInput& input,
                                                 const std::vector<std::string>& names,
                                                 const std::string& code) {
    cfg::BorrowContract contract;
    std::vector<NodeId> syntax;
    std::map<cfg::BorrowSource, std::string> source_names;
    bool valid = true;
    for (auto entry : c_.ast.children(entries)) {
        std::vector<uint32_t> path;
        auto type = result;
        bool resolved = true;
        for (auto segment : c_.ast.children(node(entry).children)) {
            type = contract_wrapper(type, path);
            auto text = name(node(segment).name);
            auto kind = sem_.types[type].kind;
            if (digits(text)) {
                if (kind != sem::TypeKind::Tuple) {
                    error(segment, code,
                          "'." + text +
                              "' selects a tuple element, but this result component "
                              "has type '" +
                              type_name(type) + "'");
                    resolved = false;
                    break;
                }
                auto index = text.size() > 9 ? UINT32_MAX : static_cast<uint32_t>(std::stoul(text));
                const auto& fields = sem_.types.record(type).fields;
                if (index >= fields.size()) {
                    error(segment, code, "tuple '" + type_name(type) + "' has no element " + text);
                    resolved = false;
                    break;
                }
                path.push_back(index);
                type = fields[index].type;
                continue;
            }
            if (kind != sem::TypeKind::Record) {
                error(segment, code,
                      "a 'from' label names a field of a record, tuple, Optional or Result "
                      "result; '" +
                          type_name(type) + "' has no field '" + text + "'");
                resolved = false;
                break;
            }
            const auto& fields = sem_.types.record(type).fields;
            auto found = std::find_if(fields.begin(), fields.end(),
                                      [&](const sem::Field& field) { return field.name == text; });
            if (found == fields.end()) {
                Diagnostic diagnostic{Severity::Error,
                                      code,
                                      "'" + type_name(type) + "' has no field '" + text + "'",
                                      node(segment).span,
                                      {},
                                      {"a 'from' label names a result field"},
                                      {}};
                if (sem_.types[type].origin.file) {
                    diagnostic.labels.push_back({sem_.types[type].origin, "declared here"});
                }
                c_.diagnostics.emit(std::move(diagnostic));
                resolved = false;
                break;
            }
            auto index = static_cast<uint32_t>(found - fields.begin());
            check_field_access(type, index, segment);
            path.push_back(index);
            type = found->type;
        }
        std::vector<cfg::BorrowSource> sources;
        for (auto dependency : c_.ast.children(node(entry).borrow_sources())) {
            auto index = input(dependency);
            if (!index) {
                valid = false;
                continue;
            }
            if (std::find(sources.begin(), sources.end(), *index) != sources.end()) {
                error(dependency, code, "duplicate input in one 'from' component");
                valid = false;
                continue;
            }
            sources.push_back(*index);
            source_names.emplace(*index, c_.sources.text(node(dependency).span));
        }
        if (!resolved) {
            valid = false;
            continue;
        }
        if (!sem_.types.scoped(type)) {
            error(entry, code,
                  "result component " + component_name(result, path) + " has type '" +
                      type_name(type) + "', which holds no views; remove this label");
            valid = false;
            continue;
        }
        for (size_t other = 0; other < contract.components.size(); ++other) {
            const auto& a = contract.components[other].path;
            auto shorter = std::min(a.size(), path.size());
            if (std::equal(a.begin(), a.begin() + static_cast<ptrdiff_t>(shorter), path.begin())) {
                Diagnostic diagnostic{
                    Severity::Error,
                    code,
                    "result component " + component_name(result, path) + " overlaps " +
                        component_name(result, a),
                    node(entry).span,
                    {{node(syntax[other]).span, "the other component is declared here"}},
                    {"each result component may be labelled once"},
                    {}};
                c_.diagnostics.emit(std::move(diagnostic));
                valid = false;
            }
        }
        std::sort(sources.begin(), sources.end());
        contract.components.push_back({std::move(path), std::move(sources)});
        syntax.push_back(entry);
    }
    if (!valid) {
        return {};
    }
    for (const auto& component : contract.components) {
        contract.sources.insert(contract.sources.end(), component.sources.begin(),
                                component.sources.end());
    }
    std::sort(contract.sources.begin(), contract.sources.end());
    contract.sources.erase(std::unique(contract.sources.begin(), contract.sources.end()),
                           contract.sources.end());
    std::vector<uint32_t> uncovered;
    if (auto missing = uncovered_component(result, contract, uncovered); missing) {
        auto label = component_name(result, uncovered);
        std::string all;
        for (size_t i = 0; i < contract.sources.size(); ++i) {
            const auto& source = contract.sources[i];
            all += (i ? ", " : "") +
                   (source.path.empty() ? names.at(source.input) : source_names.at(source));
        }
        Diagnostic diagnostic{Severity::Error,
                              code,
                              "the scoped result component " + label + " has no 'from' component",
                              node(owner).span,
                              {},
                              {*missing == 1 ? "labels pass through Optional '.some' and Result "
                                               "'.ok'; a scoped failure payload needs a plain "
                                               "'from' list"
                                             : "label every result component that holds views"},
                              {}};
        if (*missing == 0 && !syntax.empty()) {
            auto end = node(syntax.back()).span;
            end.begin = end.end;
            std::string text = label.substr(1, label.size() - 2);
            if (text.starts_with("the whole")) {
                text.clear();
            }
            if (!text.empty()) {
                diagnostic.fixes.push_back(
                    {end,
                     ", " + text + ": " + (contract.sources.size() == 1 ? all : "(" + all + ")"),
                     false});
            }
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return {};
    }
    auto canonical = cfg::canonical_contract(sem_.types, result, contract);
    if (!canonical) {
        error(owner, code, "invalid labelled 'from' components");
        return {};
    }
    return *canonical;
}
std::optional<int> Collector::uncovered_component(sem::TypeId result,
                                                  const cfg::BorrowContract& contract,
                                                  std::vector<uint32_t>& path, unsigned depth) {
    if (!sem_.types.scoped(result) || depth > 256) {
        return std::nullopt;
    }
    for (const auto& component : contract.components) {
        if (component.path.size() <= path.size() &&
            std::equal(component.path.begin(), component.path.end(), path.begin())) {
            return std::nullopt;
        }
    }
    std::vector<sem::TypeId> children;
    if (!cfg::contract_children(sem_.types, result, children)) {
        return 0;
    }
    bool failure = sem_.types[result].kind == sem::TypeKind::Enum &&
                   sem_.types.enumeration(result).family == mir::EnumFamily::Result;
    for (uint32_t i = 0; i < children.size(); ++i) {
        path.push_back(i);
        if (auto missing = uncovered_component(children[i], contract, path, depth + 1)) {
            return failure && i == 1 ? 1 : *missing;
        }
        path.pop_back();
    }
    return std::nullopt;
}
bool Collector::scoped_beyond_view_parameters(sem::TypeId type, unsigned depth) {
    if (!sem_.types.valid(type) || !sem_.types.scoped(type) || depth > 256) {
        return false;
    }
    auto kind = sem_.types[type].kind;
    if (kind == sem::TypeKind::Parameter) {
        return !sem_.types.view_only_parameter(type);
    }
    if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
        if (sem_.types.record(type).scoped) {
            return true;
        }
        for (const auto& field : sem_.types.record(type).fields) {
            if (scoped_beyond_view_parameters(field.type, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (kind == sem::TypeKind::Enum) {
        for (const auto& variant : sem_.types.enumeration(type).variants) {
            if (scoped_beyond_view_parameters(variant.payload, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (kind == sem::TypeKind::Array) {
        return scoped_beyond_view_parameters(sem_.types.array(type).element, depth + 1);
    }
    if (kind == sem::TypeKind::Owner) {
        return scoped_beyond_view_parameters(sem_.types.owner(type).element, depth + 1);
    }
    if (kind == sem::TypeKind::ManualStorage) {
        return scoped_beyond_view_parameters(sem_.types.manual_storage(type).element, depth + 1);
    }
    return true;
}
}
