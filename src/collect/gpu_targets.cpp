#include "collect.h"
#include <map>

namespace yugo::detail {
// Resolve selectors against the compilation's device, independently of the host
// CPU and of the simulator flag. Architecture names are exact profiles, not
// minimum versions: an SM number alone does not imply feature compatibility.
void Collector::gpu_target_attribute(NodeId attribute, sem::Function& function) {
    auto& variant = gpu_variants_.emplace_back();
    variant.attribute = attribute;
    function.gpu_target = true;
    function.unbuilt = true;
    function.symbol = declaration_symbol(function.qualified_name + "$gpu");
    auto arguments = c_.ast.children(attribute);
    auto member = [&](NodeId argument) -> std::string {
        auto expression = node(node(argument).operand());
        return expression.kind == NodeKind::Member && !expression.base() ? name(expression.name)
                                                                         : "";
    };
    if (arguments.empty() || arguments.size() > 2 || node(arguments[0]).name ||
        (arguments.size() == 2 && name(node(arguments[1]).name) != "architecture")) {
        error(attribute, "E0618",
              "write @gpu_target(.metal) or @gpu_target(.cuda, architecture: .sm90)");
        return;
    }
    auto api_name = member(arguments[0]);
    DeviceApi api;
    if (api_name == "metal") {
        api = DeviceApi::Metal;
    } else if (api_name == "cuda") {
        api = DeviceApi::Cuda;
    } else if (api_name == "vulkan") {
        api = DeviceApi::Vulkan;
    } else {
        error(arguments[0], "E0618", "expected a GPU backend: .metal, .cuda or .vulkan");
        return;
    }
    const auto* target = c_.module.device_target();
    if (arguments.size() == 1) {
        variant.selector = api_name;
        variant.rank = target && target->api == api ? 1 : 0;
    } else {
        if (api != DeviceApi::Cuda) {
            error(arguments[1], "E0618", "only CUDA currently has architecture selectors");
            return;
        }
        auto arch = member(arguments[1]);
        if (arch.starts_with("sm") && !arch.starts_with("sm_")) {
            arch.insert(2, "_");
        }
        DeviceTarget profile(arch);
        if (!arch.starts_with("sm_") || !resolve_device_target(profile, c_.module.target).empty() ||
            profile.api != api) {
            error(arguments[1], "E0618", "expected a CUDA architecture: .sm80, .sm86 or .sm90");
            return;
        }
        variant.selector = profile.name;
        variant.rank = target && target->api == api && target->name == profile.name ? 2 : 0;
    }
}

bool Collector::gpu_helper(const sem::Function& function, NodeId where) {
    const auto& syntax = node(function.syntax);
    if (function.owner || function.requirement || function.gpu_entry || function.external ||
        function.exported || function.const_function || function.coroutine() || !syntax.body() ||
        function.variadic || function.defaults || !function.evidence.empty() ||
        syntax.contracts.count || name(syntax.name) == "main") {
        error(where, "E0618",
              "@gpu_target variants and their fallback must be ordinary free "
              "functions with bodies, without default arguments, effects or contracts");
        return false;
    }
    for (auto attribute : c_.ast.children(syntax.attributes)) {
        auto spelling = name(node(attribute).name);
        if (spelling != "gpu_target" && spelling != "inline" && spelling != "cold" &&
            spelling != "must_use" && spelling != "no_trap" && spelling != "no_alloc") {
            error(attribute, "E0618",
                  "@" + spelling + " cannot be combined with GPU multiversioning");
            return false;
        }
    }
    for (const auto& constraint : function.constraints) {
        if (constraint.predicate) {
            error(constraint.syntax, "E0618", "GPU variants cannot use value predicates");
            return false;
        }
    }
    return true;
}

// Parameter names are local to an implementation. Compare resolved types and
// conventions after mapping generic identities by position in both directions.
std::string Collector::gpu_signature_difference(const sem::Function& first,
                                                const sem::Function& other) {
    auto visibility = access_rank(node(first.syntax).modifiers);
    if (visibility != access_rank(node(other.syntax).modifiers) ||
        (visibility == 0 && first.span.file != other.span.file)) {
        return "visibility";
    }
    if (first.unsafe != other.unsafe || first.must_use != other.must_use ||
        first.no_trap != other.no_trap || first.no_alloc != other.no_alloc) {
        return "safety or function guarantees";
    }
    if (first.generics.size() != other.generics.size()) {
        return "generic parameter count";
    }
    auto& types = sem_.types;
    auto mapping = [&](const sem::Function& from, const sem::Function& to) {
        sem::Substitution scope;
        for (size_t i = 0; i < from.generics.size(); ++i) {
            auto id = to.generics[i];
            const auto& parameter = types.parameter(id);
            scope.emplace(from.generics[i].value, parameter.size
                                                      ? sem::Argument{{}, {0, id}}
                                                      : sem::Argument{parameter.type, {}});
        }
        return scope;
    };
    auto scope = mapping(other, first);
    auto reverse = mapping(first, other);
    for (size_t i = 0; i < first.generics.size(); ++i) {
        auto a = first.generics[i], b = other.generics[i];
        const auto& x = types.parameter(a);
        const auto& y = types.parameter(b);
        if (x.size != y.size || x.boolean != y.boolean || x.brand != y.brand ||
            x.effect_row != y.effect_row || x.any_scoped != y.any_scoped || x.thin != y.thin ||
            x.view_only != y.view_only || x.readonly_views != y.readonly_views ||
            x.iterator_state != y.iterator_state ||
            (!x.size && (!types.holds({y.syntax, y.type, {}, b}, scope) ||
                         !types.holds({x.syntax, x.type, {}, a}, reverse)))) {
            return "bounds on generic parameter " + std::to_string(i + 1);
        }
    }
    for (const auto& constraint : other.constraints) {
        if (!types.holds(constraint, scope)) {
            return "generic constraints";
        }
    }
    for (const auto& constraint : first.constraints) {
        if (!types.holds(constraint, reverse)) {
            return "generic constraints";
        }
    }
    if (first.parameters.size() != other.parameters.size()) {
        return "parameter count";
    }
    for (size_t i = 0; i < first.parameters.size(); ++i) {
        const auto& a = first.parameters[i];
        const auto& b = other.parameters[i];
        auto location = " of parameter " + std::to_string(i + 1);
        if (a.label != b.label) {
            return "label" + location;
        }
        if (a.convention != b.convention) {
            return "passing convention" + location;
        }
        if (a.type != types.substitute(b.type, scope)) {
            return "type" + location;
        }
    }
    if (first.result != types.substitute(other.result, scope)) {
        return "return type";
    }
    if (first.borrow_contract != other.borrow_contract) {
        return "result dependencies";
    }
    return {};
}

void Collector::resolve_gpu_targets() {
    // There is one family per module-qualified free function. Check all
    // headers, even for inactive backends, before checking the selected body.
    auto header = [&](const sem::Function& function) {
        auto span = function.span;
        if (auto body = node(function.syntax).body()) {
            span.end = node(body).span.begin;
        }
        return span;
    };
    std::map<std::string, std::vector<const GpuVariant*>> families;
    for (const auto& variant : gpu_variants_) {
        if (variant.function && !variant.selector.empty()) {
            families[sem_.functions[variant.function.value].qualified_name].push_back(&variant);
        }
    }
    for (const auto& [key, variants] : families) {
        auto fallback = sem_.names.find(key);
        bool portable = fallback != sem_.names.end();
        auto canonical = portable ? fallback->second : variants.front()->function;
        const auto& first = sem_.functions[canonical.value];
        if (portable && !gpu_helper(first, first.syntax)) {
            continue;
        }
        const GpuVariant* selected = nullptr;
        std::map<std::string, NodeId> seen;
        for (auto variant : variants) {
            auto& function = sem_.functions[variant->function.value];
            if (!gpu_helper(function, variant->attribute)) {
                continue;
            }
            auto [found, fresh] = seen.emplace(variant->selector, variant->attribute);
            if (!fresh) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0619",
                     "duplicate GPU implementation of '" + key + "' for " + variant->selector,
                     node(variant->attribute).span,
                     {{node(found->second).span, "previous selector is here"}},
                     {"give each implementation a distinct GPU selector"},
                     {}});
                continue;
            }
            if (variant->function != canonical && !first.poisoned && !function.poisoned) {
                auto difference = gpu_signature_difference(first, function);
                if (!difference.empty()) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0620",
                         "GPU implementations of '" + key + "' differ in " + difference,
                         header(function),
                         {{header(first), "the shared signature is declared here"}},
                         {"all variants must have the same callable signature"},
                         {}});
                    continue;
                }
            }
            if (variant->rank && (!selected || variant->rank > selected->rank)) {
                selected = variant;
            }
        }
        if (selected) {
            sem_.functions[selected->function.value].unbuilt = false;
            if (portable) {
                sem_.gpu_overrides.emplace(canonical.value, selected->function);
            }
        }
        if (!portable) {
            // Keep a signature for diagnostics. An unavailable family is legal
            // in a library until a call actually requests an implementation.
            sem_.names.emplace(key, selected ? selected->function : canonical);
        }
    }
}
} // namespace yugo::detail
