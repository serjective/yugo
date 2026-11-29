#include "collect.h"
#include <algorithm>
#include <optional>
#include <vector>

namespace yugo::detail {
void Collector::check_conversion_cases() {
    // Declaration order keeps the diagnostics deterministic.
    std::vector<std::pair<uint32_t, sem::TypeId>> ordered(enums_.begin(), enums_.end());
    std::sort(ordered.begin(), ordered.end());
    for (auto [declaration, type] : ordered) {
        const auto& variants = sem_.types.enumeration(type).variants;
        for (size_t i = 0; i < variants.size(); ++i) {
            const auto& variant = variants[i];
            if (!variant.conversion) {
                continue;
            }
            const auto& fields = sem_.types.record(variant.payload).fields;
            if (fields.size() != 1) {
                c_.diagnostics.error("E0226", variant.span,
                                     "a 'from' case requires exactly one payload type");
                continue;
            }
            auto source = fields[0].type;
            if (!source) {
                continue;
            }
            if (sem_.types.symbolic(source)) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0226",
                                     "a 'from' case payload must be a concrete type",
                                     variant.span,
                                     {},
                                     {"'?' selects the case by the failure type, so it cannot "
                                      "depend on the enum's type parameters"},
                                     {}});
                continue;
            }
            if (source == type || source == self_application(type)) {
                c_.diagnostics.error("E0226", variant.span,
                                     "a 'from' case cannot wrap its own enum type");
                continue;
            }
            for (size_t j = 0; j < i; ++j) {
                if (!variants[j].conversion) {
                    continue;
                }
                const auto& earlier = sem_.types.record(variants[j].payload).fields;
                if (earlier.size() == 1 && earlier[0].type == source) {
                    c_.diagnostics.emit({Severity::Error,
                                         "E0226",
                                         "'" + type_name(source) +
                                             "' already converts through case '" +
                                             variants[j].name + "'",
                                         variant.span,
                                         {{variants[j].span, "earlier 'from' case is here"}},
                                         {"each failure type can convert through at most one case"},
                                         {}});
                    break;
                }
            }
        }
    }
}
std::optional<uint32_t> Collector::conversion_case(sem::TypeId target, sem::TypeId source) {
    if (!target || !source || sem_.types[target].kind != sem::TypeKind::Enum) {
        return {};
    }
    const auto& enumeration = sem_.types.enumeration(target);
    if (enumeration.family != mir::EnumFamily::User) {
        return {};
    }
    for (uint32_t i = 0; i < enumeration.variants.size(); ++i) {
        const auto& variant = enumeration.variants[i];
        if (!variant.conversion) {
            continue;
        }
        const auto& fields = sem_.types.record(variant.payload).fields;
        if (fields.size() == 1 && fields[0].type == source) {
            return i;
        }
    }
    return {};
}
sem::TypeId Collector::check_propagation(NodeId id) {
    auto syntax = node(id);
    if (sem_.functions[function_.value].global_initializer()) {
        error(id, "E0222",
              "a global initializer cannot propagate failure with '?'; "
              "handle failure in a factory function or store the Result");
        return {};
    }
    if (!defer_loop_depths_.empty()) {
        error(id, "E0284", "error propagation cannot escape a deferred block");
    }
    auto operand = expression(syntax.operand());
    require_owned(syntax.operand());
    const auto& current = sem_.functions[function_.value];
    if (infers_result()) {
        c_.diagnostics.emit({Severity::Error,
                             "E0269",
                             "'?' needs the closure's result type, which is inferred from a "
                             "later return",
                             syntax.span,
                             {},
                             {"write the closure's result type after its parameters: '-> T'"},
                             {}});
        return {};
    }
    if (current.generator) {
        c_.diagnostics.emit({Severity::Error,
                             "E0230",
                             "'?' cannot leave a generator",
                             syntax.span,
                             {{node(current.syntax).span, "this function is a generator"}},
                             {"yield a Result, or handle the failure with switch or if case"},
                             {}});
        return {};
    }
    auto result = current.coroutine() ? current.output : current.result;
    if (!operand || sem_.types[operand].kind != sem::TypeKind::Enum ||
        sem_.types[result].kind != sem::TypeKind::Enum) {
        error(id, "E0222", "'?' needs an Optional/Result value and a matching function result");
        return {};
    }
    auto source_enum = sem_.types.enumeration(operand);
    auto result_enum = sem_.types.enumeration(result);
    // Zero records an unchanged failure; k + 1 records a wrap through case k.
    info(id).target = 0;
    if (source_enum.family == mir::EnumFamily::Result &&
        result_enum.family == mir::EnumFamily::Result &&
        source_enum.variants[1].payload != result_enum.variants[1].payload) {
        auto source = sem_.types.record(source_enum.variants[1].payload).fields[0].type;
        auto target = sem_.types.record(result_enum.variants[1].payload).fields[0].type;
        if (auto converted = conversion_case(target, source)) {
            info(id).target = *converted + 1;
        } else {
            Diagnostic diagnostic{Severity::Error,
                                  "E0222",
                                  "'?' cannot convert failure type '" + type_name(source) +
                                      "' to '" + type_name(target) + "'",
                                  syntax.span,
                                  {},
                                  {},
                                  {}};
            if (sem_.types[target].kind == sem::TypeKind::Enum &&
                sem_.types.enumeration(target).family == mir::EnumFamily::User) {
                std::string declared;
                const auto& variants = sem_.types.enumeration(target).variants;
                for (const auto& variant : variants) {
                    if (!variant.conversion) {
                        continue;
                    }
                    const auto& fields = sem_.types.record(variant.payload).fields;
                    declared += (declared.empty() ? "" : ", ") + variant.name + "(" +
                                (fields.empty() ? "" : type_name(fields[0].type)) + ")";
                }
                diagnostic.notes.push_back(
                    declared.empty() ? "'" + type_name(target) + "' declares no 'from' cases"
                                     : "'" + type_name(target) + "' converts from: " + declared);
                for (const auto& variant : variants) {
                    const auto& fields = sem_.types.record(variant.payload).fields;
                    if (!variant.conversion && fields.size() == 1 && fields[0].type == source) {
                        diagnostic.labels.push_back(
                            {variant.span, "this case holds '" + type_name(source) + "'"});
                        diagnostic.fixes.push_back(
                            {{variant.span.file, variant.span.end, variant.span.end},
                             " from",
                             false});
                        diagnostic.notes.push_back("mark the case 'from' to let '?' wrap "
                                                   "this failure");
                        break;
                    }
                }
            } else {
                diagnostic.notes.push_back(
                    "failures convert only through an enum case declared with 'from'");
            }
            c_.diagnostics.emit(std::move(diagnostic));
            return {};
        }
    } else if (source_enum.family == mir::EnumFamily::User ||
               source_enum.family != result_enum.family) {
        error(id, "E0222", "'?' must propagate the same failure type as the enclosing function");
        return {};
    }
    uint32_t success = source_enum.family == mir::EnumFamily::Optional ? 1 : 0;
    return sem_.types.record(source_enum.variants[success].payload).fields[0].type;
}
}
