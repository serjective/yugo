#include "../async_policy.h"
#include "../runtime_contract.h"
#include "collect.h"
#include "yugo/cfg/c_abi.h"
#include "yugo/cfg/device_builtins.h"
#include "yugo/cfg/scoped.h"
#include <algorithm>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <set>
#include <unordered_set>

namespace yugo::detail {
sem::Substitution Collector::clone_parameters(std::vector<sem::ParameterId>& parameters,
                                              const std::vector<sem::TypeConstraint>& facts) {
    sem::Substitution scope;
    for (auto& parameter : parameters) {
        auto original = parameter;
        auto metadata = sem_.types.parameter(original);
        metadata.equivalent = {};
        parameter = sem_.types.parameter(metadata, metadata.display_name);
        scope.emplace(original.value,
                      metadata.size ? sem::Argument{{}, {0, parameter}}
                                    : sem::Argument{sem_.types.parameter(parameter).type, {}});
    }
    for (auto constraint : facts) {
        constraint = sem_.types.substitute_constraint(std::move(constraint), scope);
        sem_.types.assume({constraint});
    }
    return scope;
}

sem::Substitution Collector::owner_substitution(const sem::Function& function, sem::TypeId owner) {
    sem::Substitution result;
    const auto& arguments = sem_.types[owner].arguments;
    for (size_t i = 0; i < arguments.size() && i < function.generics.size(); ++i) {
        result.emplace(function.generics[i].value, arguments[i]);
    }
    return result;
}

void Collector::signature_impl(NodeId id, sem::TypeId owner, sem::ProtocolId requirement) {
    auto syntax = node(id);
    NodeId gpu_target;
    for (auto attribute : c_.ast.children(syntax.attributes)) {
        if (name(node(attribute).name) == "gpu_target") {
            if (gpu_target) {
                error(attribute, "E0618", "a function can have only one @gpu_target");
            }
            gpu_target = attribute;
        }
    }
    if (gpu_target && (owner || requirement || syntax.modifiers & (Specification | Proof))) {
        error(gpu_target, "E0618", "@gpu_target requires a module-level GPU helper");
        gpu_target = {};
    }
    if (syntax.modifiers & (Specification | Proof)) {
        if (owner || requirement) {
            error(id, "E0400", "logical functions must be module-level declarations");
        }
        if (syntax.kind == NodeKind::Function && syntax.effects()) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0703",
                                 "'uses' is not allowed on a specification or proof function",
                                 node(syntax.effects()).span,
                                 {},
                                 {},
                                 {remove_effect_clause(syntax.effects())}});
        }
        return;
    }
    uint32_t visibility = syntax.modifiers & AccessModifiers;
    if (visibility && (visibility & (visibility - 1))) {
        error(id, "E0242", "choose one visibility modifier");
    }
    bool destructor = syntax.kind == NodeKind::Deinit;
    if (destructor) {
        syntax.name = c_.atoms.intern("deinit");
        syntax.modifiers |= Mutating;
    }
    if (syntax.modifiers & (Noncopyable | Immovable | Borrowing | Scoped) ||
        (!owner && (syntax.modifiers & (Static | Mutating)))) {
        error(id, "E0102", "this modifier is not valid on this function declaration");
    }
    if ((syntax.modifiers & Consuming) &&
        (!owner || destructor || requirement || (syntax.modifiers & (Static | Mutating)))) {
        error(id, "E0102",
              "'consuming' marks an instance method that takes self by value; it is not valid "
              "on free, static, deinit, requirement or mutating functions");
    }
    sem::Function function;
    function.syntax = id;
    function.enum_bits = enum_bits_functions_.contains(id.value);
    function.const_function = syntax.modifiers & CompileTime;
    function.name = syntax.name;
    function.requirement = requirement;
    if (auto primitive = c_.primitives.find(id.value); primitive != c_.primitives.end()) {
        function.primitive = primitive->second;
        if (function.primitive == sem::Primitive::Raw) {
            function.raw_primitive = c_.raw_primitives.at(id.value);
        }
    }
    self_type_ = self_application(owner);
    function.owner = self_type_;
    auto outer = owner ? sem_.types[owner].parameters : std::vector<sem::ParameterId>{};
    const auto* extension = extension_of(id);
    bool constrained = extension && node(extension->syntax).constraints.count &&
                       !extension->parameters.empty() && extension->self;
    if (extension) {
        function.extension = extension->syntax;
    }
    if (constrained) {
        outer = extension->parameters;
        self_type_ = extension->self;
        function.owner = self_type_;
    }
    if (requirement) {
        outer = {std::get<sem::ParameterId>(sem_.types[owner].data)};
        auto attributes = c_.ast.children(syntax.attributes);
        bool other_attributes = std::any_of(attributes.begin(), attributes.end(), [&](NodeId a) {
            return name(node(a).name) != "allocates";
        });
        if (other_attributes || (syntax.modifiers & AccessModifiers)) {
            error(id, "E0251", "protocol methods cannot have attributes or visibility modifiers");
        }
        // Effect dispatch and suspension requests have fixed shapes per operation, so effect
        // requirements cannot have their own generic parameters.
        if (syntax.generics.count && sem_.protocols[requirement.value].effect) {
            error(id, "E0251", "effect operations cannot have generic parameters");
        }
    }
    sem::Substitution owner_scope;
    if (!requirement && owner && syntax.constraints.count) {
        // The method's own clauses constrain copies of the owner's parameters, so they
        // never leak into the type's other members (assume is permanent).
        owner_scope = clone_parameters(outer, constrained ? extension->assumed
                                                          : sem_.types[owner].constraints);
        self_type_ = sem_.types.substitute(self_type_, owner_scope);
        function.owner = self_type_;
    }
    function.generics = declare_generics(id, std::move(outer));
    if (requirement) {
        for (size_t i = 1; i < function.generics.size(); ++i) {
            const auto& parameter = sem_.types.parameter(function.generics[i]);
            if (parameter.effect_row) {
                error(parameter.syntax ? parameter.syntax : id, "E0713",
                      "effect variables are not supported on protocol requirements yet");
                break;
            }
        }
    }
    if (requirement && syntax.constraints.count) {
        std::vector<sem::ParameterId> own(function.generics.begin() + 1, function.generics.end());
        if (own.empty()) {
            error(id, "E0254", "put protocol relationships on the protocol header, not a method");
        } else {
            function.constraints = where_constraints(id);
            for (const auto& constraint : function.constraints) {
                if (constraint.predicate) {
                    error(constraint.syntax, "E0254",
                          "value predicates are not supported on protocol requirements");
                    break;
                }
                if (!mentions_parameter(constraint.lhs, own) &&
                    !mentions_parameter(constraint.rhs, own)) {
                    error(constraint.syntax, "E0254",
                          "a requirement's where clause must mention one of its own generic "
                          "parameters; put relationships of Self on the protocol header");
                    break;
                }
            }
        }
    } else {
        function.constraints = where_constraints(id);
        if (constrained) {
            // Callers must satisfy the extension's condition first.
            auto condition = extension->condition;
            for (auto& constraint : condition) {
                constraint = sem_.types.substitute_constraint(std::move(constraint), owner_scope);
            }
            function.constraints.insert(function.constraints.begin(), condition.begin(),
                                        condition.end());
        }
    }
    self_type_ = sem_.types.substitute(self_type_, {});
    function.owner = self_type_;
    function.qualified_name = requirement
                                  ? sem_.protocols[requirement.value].name + "." + name(syntax.name)
                              : owner ? type_name(owner) + "." + name(syntax.name)
                                      : qualified_name(id);
    if (c_.metaprogramming.declarations.contains(function.qualified_name)) {
        error(id, "E0202", "function conflicts with a constant declaration");
    }
    if (!gpu_target) {
        function.symbol = declaration_symbol(function.qualified_name);
    }
    function.span = syntax.span;
    if ((syntax.modifiers & Safe) && (syntax.modifiers & Unsafe)) {
        error(id, "E0280", "choose either safe or unsafe");
    }
    if (destructor && (syntax.modifiers & Unsafe)) {
        error(id, "E0280", "deinit has a safe callable contract; use a local unsafe block");
    }
    function.unsafe =
        !destructor &&
        ((syntax.modifiers & Unsafe) ||
         (!(syntax.modifiers & Safe) &&
          c_.source_modules[source_module(id).value].default_safety == Safety::Unsafe));
    if (owner && !(syntax.modifiers & Static)) {
        function.parameters.push_back({"self", "_", self_type_,
                                       syntax.modifiers & Consuming  ? mir::Convention::Owned
                                       : syntax.modifiers & Mutating ? mir::Convention::Inout
                                                                     : mir::Convention::Borrowing});
    }
    for (auto parameter : c_.ast.children(id)) {
        auto param = node(parameter);
        auto type = resolve_type(param.annotation());
        if (type == builtin(mir::Builtin::Void) || type == builtin(mir::Builtin::Never)) {
            error(parameter, "E0203", "a parameter cannot have type Void or Never");
        }
        function.defaults |= bool(param.initializer());
        function.parameters.push_back({name(param.name), name(param.label), type,
                                       param.modifiers & Inout       ? mir::Convention::Inout
                                       : param.modifiers & Out       ? mir::Convention::Out
                                       : param.modifiers & Borrowing ? mir::Convention::Borrowing
                                                                     : mir::Convention::Owned});
        if (type && sem_.types.scoped(type) && (param.modifiers & (Inout | Borrowing)) &&
            !(sem_.types[type].kind == sem::TypeKind::Guard && (param.modifiers & Borrowing)) &&
            !cfg::closure_environment(sem_.types, type) && !sem_.types.callable(type) &&
            !cfg::scoped_owner(sem_.types, type) &&
            sem_.types[type].kind != sem::TypeKind::Parameter &&
            (!cfg::addressable_views(sem_.types, type) || cfg::bare_view(sem_.types, type))) {
            error(parameter, "E0217",
                  "pass view descriptors by value; reborrow the pointee when needed");
        }
        if (type && (param.modifiers & Out) && sem_.types.scoped(type)) {
            error(parameter, "E0847", "an out parameter cannot hold a view");
        }
    }
    auto result =
        destructor ? builtin(mir::Builtin::Void)
        : syntax.return_type() && node(syntax.return_type()).kind == NodeKind::OpaqueResult
            ? declare_opaque_result(id, function)
            : resolve_type(syntax.return_type());
    function.result = result;
    NodeId default_handler;
    NodeId reference_attribute;
    NodeId features_attribute;
    std::string features_conflict;
    NodeId naked_attribute;
    std::string naked_conflict;
    NodeId placed;
    std::vector<std::string> seen;
    for (auto attribute : c_.ast.children(syntax.attributes)) {
        auto attr = node(attribute);
        auto spelling = name(attr.name);
        if (spelling == "verify") {
            continue;
        }
        if (placement_attribute(attribute, function.placement, seen)) {
            placed = placed ? placed : attribute;
            continue;
        }
        if (spelling == "inline" || spelling == "cold") {
            placed = placed ? placed : attribute;
            if (std::find(seen.begin(), seen.end(), spelling) != seen.end()) {
                error(attribute, "E0844", "@" + spelling + " is given more than once");
                continue;
            }
            seen.push_back(spelling);
            auto arguments = c_.ast.children(attribute);
            if (spelling == "cold") {
                if (!arguments.empty()) {
                    error(attribute, "E0844", "@cold takes no arguments");
                }
                function.cold = true;
                continue;
            }
            auto value = arguments.size() == 1 && !node(arguments[0]).name
                             ? node(node(arguments[0]).operand())
                             : Node{};
            auto policy = value.kind == NodeKind::Member && !value.base() ? name(value.name) : "";
            if (arguments.empty()) {
                function.inline_policy = cfg::InlinePolicy::Available;
            } else if (policy == "always" || policy == "never") {
                function.inline_policy =
                    policy == "always" ? cfg::InlinePolicy::Always : cfg::InlinePolicy::Never;
            } else {
                error(attribute, "E0844", "write @inline, @inline(.always) or @inline(.never)");
            }
            continue;
        }
        if (spelling == "no_trap" || spelling == "no_alloc" || spelling == "allocates") {
            if (std::find(seen.begin(), seen.end(), spelling) != seen.end()) {
                error(attribute, "E0844", "@" + spelling + " is given more than once");
                continue;
            }
            seen.push_back(spelling);
            if (!c_.ast.children(attribute).empty()) {
                error(attribute, "E0844", "@" + spelling + " takes no arguments");
            }
            if (spelling == "allocates" &&
                !standard_module_name(c_.source_modules[source_module(id).value].name)) {
                error(attribute, "E0844", "@allocates is reserved for the standard library");
                continue;
            }
            (spelling == "no_trap"    ? function.no_trap
             : spelling == "no_alloc" ? function.no_alloc
                                      : function.allocates) = true;
            continue;
        }
        if (spelling == "target_features") {
            features_attribute = features_attribute ? features_attribute : attribute;
            target_features_attribute(attribute, function);
            continue;
        }
        if (spelling == "reference") {
            reference_attribute = attribute;
            continue;
        }
        if (spelling == "naked") {
            if (c_.ast.children(attribute).size()) {
                error(attribute, "E0827", "@naked takes no arguments");
            }
            naked_attribute = attribute;
            function.naked = true;
            continue;
        }
        if (naked_conflict.empty() &&
            (spelling == "kernel" || spelling == "vertex" || spelling == "fragment" ||
             spelling == "test" || spelling == "trace" || spelling == "default_handler" ||
             spelling == "extern")) {
            naked_conflict = "@" + spelling;
        }
        if (features_conflict.empty() &&
            (spelling == "kernel" || spelling == "vertex" || spelling == "fragment" ||
             spelling == "test" || spelling == "default_handler" || spelling == "extern" ||
             spelling == "export")) {
            features_conflict = "@" + spelling;
        }
        if (spelling == "kernel" || spelling == "vertex" || spelling == "fragment") {
            if (owner && spelling != "kernel") {
                c_.diagnostics.emit({Severity::Error,
                                     "E0611",
                                     "a " + spelling + " function must be a free function",
                                     node(attribute).span,
                                     {},
                                     {"move the shader to module scope"},
                                     {}});
            }
            function.gpu_entry = true;
            continue;
        }
        if (spelling == "device_builtin") {
            device_builtin_attribute(id, attribute, function);
            continue;
        }
        if (spelling == "default_handler") {
            default_handler = attribute;
            continue;
        }
        if (spelling == "trace" || spelling == "must_use") {
            if (c_.ast.children(attribute).size()) {
                error(attribute, "E0102", "@" + spelling + " takes no arguments");
            }
            (spelling == "trace" ? function.traced : function.must_use) = true;
            continue;
        }
        if (spelling != "extern" && spelling != "export") {
            continue;
        }
        if (function.external || function.exported) {
            error(attribute, "E0212", "a function may have only one linkage attribute");
        }
        function.external = spelling == "extern";
        function.exported = spelling == "export";
        function.symbol = name(syntax.name);
        for (auto argument : c_.ast.children(attribute)) {
            auto value = node(node(argument).operand());
            if (value.kind != NodeKind::String) {
                error(argument, "E0212", "linkage attributes require strings");
            } else if (name(node(argument).name) == "name") {
                function.symbol = name(value.name);
            } else if (name(value.name) == "stdcall") {
                if (c_.module.target.os != OperatingSystem::Windows || (syntax.marks & CVariadic)) {
                    error(argument, "E0212", "stdcall requires a nonvariadic Windows function");
                }
                function.stdcall = c_.module.target.architecture == Architecture::X86;
            } else if (name(value.name) != "C") {
                error(argument, "E0212", "use C or Windows stdcall linkage");
            }
        }
    }
    // C callers, test runners, GPU dispatch, and handler installation cannot verify
    // the CPU features required by a feature-specific function.
    if (features_attribute && !features_conflict.empty()) {
        error(features_attribute, "E0830",
              "@target_features is invalid on a function marked " + features_conflict +
                  "; callers there cannot be checked for the CPU features");
    }
    if (placed) {
        auto spelling = "@" + name(node(placed).name);
        if (function.external) {
            error(placed, "E0844",
                  spelling + " applies to definitions; an @extern function is defined elsewhere");
        } else if (function.gpu_entry || function.device_builtin != cfg::DeviceBuiltin::None) {
            error(placed, "E0844", spelling + " is invalid on a GPU entry or device builtin");
        }
    }
    if (function.placement.weak && !function.exported && !function.external) {
        error(id, "E0844", "@weak applies to exported symbols: add @export(\"C\")");
    }
    if (function.naked && function.inline_policy == cfg::InlinePolicy::Always) {
        error(id, "E0844", "a @naked function is never inlined, so it cannot be @inline(.always)");
    }
    if (function.naked && function.inline_policy == cfg::InlinePolicy::Available) {
        error(id, "E0844", "a @naked function is never inlined, so it cannot be @inline");
    }
    declare_evidence(id, function, owner);
    if (function.opaque_result &&
        (function.external || function.exported || function.naked || function.gpu_entry ||
         gpu_target || reference_attribute || function.requests || yield_entry_of(id))) {
        error(syntax.return_type(), "E0310",
              "an opaque result requires the ordinary Yugo calling convention");
    }
    if (naked_attribute) {
        naked_declaration(id, naked_attribute, function, owner,
                          features_attribute ? "@target_features" : naked_conflict);
    }
    function.variadic = syntax.marks & CVariadic;
    if (function.variadic && (!function.external || !function.generics.empty() ||
                              function.defaults || !function.evidence.empty())) {
        error(id, "E0806",
              "C variadics require a nongeneric external declaration without defaults or effects");
    }
    if (function.external && syntax.body()) {
        error(id, "E0212", "an external declaration cannot have a body");
    }
    if (function.external && !function.unsafe) {
        error(id, "E0212", "a foreign declaration must be marked unsafe");
    }
    if (function.external || function.exported) {
        if (!function.generics.empty()) {
            error(id, "E0212", "C linkage requires a concrete, nongeneric declaration");
        }
        if (function.symbol.empty() || function.symbol.find('\0') != std::string::npos) {
            error(id, "E0212", "a linkage symbol must be nonempty and cannot contain a zero byte");
        }
        bool diagnosed = false;
        auto direct_value = [&](sem::TypeId type, NodeId annotation) {
            if (cfg::c_direct_value(sem_.types, type, c_.module.target)) {
                return true;
            }
            if (!type) {
                return false;
            }
            auto span = node(annotation ? annotation : id).span;
            if (sem_.types.floating(type) && sem_.types.numeric(type).bits == 16) {
                auto spelling = type_name(type);
                c_.diagnostics.emit({Severity::Error,
                                     "E0212",
                                     "C linkage cannot pass '" + spelling +
                                         "': C has no portable 16-bit float type",
                                     span,
                                     {},
                                     {"pass the bit pattern as u16: core.bit_pattern_" + spelling +
                                      "(value) and core." + spelling + "_from_bits(bits)"},
                                     {}});
                diagnosed = true;
            } else if (sem_.types[type].kind == sem::TypeKind::Record &&
                       sem_.types.record(type).simd) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0212",
                     "C linkage cannot pass '" + type_name(type) + "' by value on this target",
                     span,
                     {},
                     {"use an unpadded 64- or 128-bit vector of integer, f32 or f64 lanes "
                      "on hosted ARM64 with SIMD, or pass a pointer through a C shim"},
                     {}});
                diagnosed = true;
            }
            return false;
        };
        auto parameters = c_.ast.children(id);
        size_t first = function.parameters.size() - parameters.size();
        bool compatible = true;
        for (size_t i = 0; i < function.parameters.size(); ++i) {
            const auto& parameter = function.parameters[i];
            auto annotation = i < first ? NodeId{} : node(parameters[i - first]).annotation();
            compatible &= direct_value(parameter.type, annotation);
            compatible &= parameter.convention == mir::Convention::Owned;
        }
        // Never denotes a C function that does not return, not a value.
        compatible &= result == builtin(mir::Builtin::Never) ||
                      direct_value(function.result, syntax.return_type());
        if (!compatible && !diagnosed) {
            error(
                id, "E0212",
                "C linkage requires owned C-compatible scalars, pointers, or @repr(\"C\") records");
        }
        if (function.symbol.starts_with("_yugo_rt_") &&
            c_.module.target.runtime_profile.provider()) {
            if (source_module(id).value != 1 ||
                !valid_runtime_function(c_.module.target, sem_.types, function)) {
                error(id, "E0857",
                      "invalid provider export '" + function.symbol +
                          "'. Check its capability and ABI signature");
            }
        } else if (function.symbol == "main" || function.symbol.starts_with("_yugo_rt_") ||
                   (function.symbol.starts_with("yugo_") &&
                    !function.symbol.starts_with("yugo_env_"))) {
            error(id, "E0212", "this linkage symbol is reserved by the compiler");
        }
    }
    if (!function.external && !requirement && function.primitive == sem::Primitive::None &&
        !syntax.body() && !(syntax.marks & Recovered)) {
        error(id, "E0208", "function requires a body");
    }
    function.iterator_next = function.qualified_name == "core.Iterator.next" ||
                             function.qualified_name == "core.Iterator.step";
    function.disjoint_result =
        function.iterator_next || cfg::iterator_state(sem_.types, function.result);
    if (result == builtin(mir::Builtin::Never) &&
        (function.const_function || function.gpu_entry || (syntax.modifiers & Async) ||
         (syntax.marks & Generator))) {
        error(id, "E0203",
              "Never results require an ordinary synchronous function, which may be C-linked");
    }
    // A generator's annotation is its element; declare_generator checks it.
    bool declared_dependencies =
        syntax.borrow_sources().count || (syntax.marks & EmptyDependencies);
    bool uses_region = !function.evidence.empty() && function.evidence.front().region;
    auto region_input = static_cast<uint32_t>(function.parameters.size());
    if (sem_.types.scoped(function.result) && !(syntax.marks & Generator)) {
        if (!declared_dependencies && uses_region) {
            function.borrow_contract.sources.push_back({region_input, {}});
        } else if (!declared_dependencies) {
            error(id, "E0217",
                  "a scoped result requires 'from' followed by its input dependencies");
        }
        std::unordered_map<std::string, uint32_t> parameters;
        std::vector<std::string> names;
        for (uint32_t i = 0; i < function.parameters.size(); ++i) {
            parameters.emplace(function.parameters[i].name, i);
            names.push_back(function.parameters[i].name);
        }
        if (uses_region) {
            // A parameter named `region` shadows the ambient one, as in the body.
            parameters.emplace("region", region_input);
            names.push_back("region");
        }
        DependencyInput input = [&](NodeId dependency) -> std::optional<cfg::BorrowSource> {
            auto found = parameters.find(name(node(dependency).name));
            if (found == parameters.end()) {
                error(dependency, "E0217", "a 'from' dependency must name an input parameter");
                return std::nullopt;
            }
            if (found->second == region_input && uses_region) {
                return dependency_source(id, dependency, found->second,
                                         function.evidence.front().type, "E0217");
            }
            const auto& source = function.parameters[found->second];
            bool raw_contract =
                function.unsafe && sem_.types[source.type].kind == sem::TypeKind::Pointer;
            if (source.convention == mir::Convention::Owned && !sem_.types.scoped(source.type) &&
                !raw_contract) {
                error(dependency, "E0217",
                      "a scoped result must depend on a borrowed input or a view descriptor");
            }
            return dependency_source(id, dependency, found->second, source.type, "E0217");
        };
        if (syntax.marks & EmptyDependencies) {
            function.borrow_contract.independent = true;
        } else if (labelled_dependencies(syntax.borrow_sources())) {
            function.borrow_contract = labelled_contract(
                id, function.result, syntax.borrow_sources(), input, names, "E0217");
        } else {
            std::set<cfg::BorrowSource> dependencies;
            for (auto dependency : c_.ast.children(syntax.borrow_sources())) {
                auto index = input(dependency);
                if (!index) {
                    continue;
                }
                if (!dependencies.insert(*index).second) {
                    error(dependency, "E0217", "duplicate 'from' input dependency");
                } else {
                    function.borrow_contract.sources.push_back(*index);
                }
            }
            std::sort(function.borrow_contract.sources.begin(),
                      function.borrow_contract.sources.end());
        }
    } else if (declared_dependencies && !(syntax.marks & Generator)) {
        error(id, "E0217", "'from' is only valid on a scoped result");
    }
    for (auto input : function.borrow_contract.sources) {
        auto source_type =
            input.input < function.parameters.size()
                ? function.parameters[input.input].type
                : function.evidence.at(input.input - function.parameters.size()).type;
        if (sem_.types.view_iterator(cfg::borrow_source_type(sem_.types, source_type, input))) {
            function.borrow_contract.referent_sources.push_back(input);
        } else if (sem_.types.scoped_protocol_parameter(
                       cfg::borrow_source_type(sem_.types, source_type, input))) {
            function.borrow_contract.lending_sources.push_back(input);
        }
    }
    size_t variant_index = gpu_variants_.size();
    if (gpu_target) {
        gpu_target_attribute(gpu_target, function);
    }
    for (; indexed_functions_ < sem_.functions.size(); ++indexed_functions_) {
        function_symbols_.emplace(sem_.functions[indexed_functions_].symbol,
                                  static_cast<uint32_t>(indexed_functions_));
    }
    for (; indexed_globals_ < sem_.globals.size(); ++indexed_globals_) {
        const auto& global = sem_.globals[indexed_globals_];
        if (global.external || global.exported) {
            global_symbols_.emplace(global.symbol, static_cast<uint32_t>(indexed_globals_));
        }
    }
    if (auto found = function_symbols_.find(function.symbol); found != function_symbols_.end()) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0212",
             "duplicate linkage symbol '" + function.symbol + "'",
             syntax.span,
             {{sem_.functions[found->second].span, "previous declaration uses this symbol"}},
             {},
             {}});
    }
    if (auto found = global_symbols_.find(function.symbol); found != global_symbols_.end()) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0805",
             "duplicate C linkage symbol '" + function.symbol + "'",
             syntax.span,
             {{sem_.globals[found->second].span, "previous declaration uses this symbol"}},
             {},
             {}});
    }
    complete_type_headers(function.result);
    for (const auto& parameter : function.parameters) {
        complete_type_headers(parameter.type);
    }
    function.type_function = meta::compile_only(sem_.types, function.result);
    for (const auto& parameter : function.parameters) {
        function.type_function |= meta::compile_only(sem_.types, parameter.type);
    }
    if (function.type_function && !function.const_function) {
        error(id, "E0351", "type parameters/results require a const function");
    }
    auto sid = sem::FunctionId{static_cast<uint32_t>(sem_.functions.size())};
    if ((syntax.modifiers & Suspend) &&
        !(requirement && sem_.protocols[requirement.value].effect)) {
        error(id, "E0717", "only an effect's operations are 'suspend func'");
    }
    if (syntax.modifiers & Async) {
        declare_async(function, id, sid);
    }
    if (syntax.marks & Generator) {
        declare_generator(function, id, sid);
    }
    if (auto entry = yield_entry_of(id)) {
        declare_yielding(function, id, sid, entry);
    }
    if (function.requests) {
        declare_requesting(function, id, sid);
    }
    if (requirement) {
        auto& requirements = sem_.protocols[requirement.value].requirements;
        for (auto earlier : requirements) {
            if (sem_.functions[earlier.value].name == function.name) {
                error(id, "E0202", "duplicate protocol method");
            }
        }
        requirements.push_back(sid);
    } else if (destructor) {
        auto& record = sem_.types.record(owner);
        if (record.destructor) {
            error(id, "E0202", "a record may declare only one deinit");
        }
        record.destructor = sid;
    } else if (owner) {
        // Members of a type and its extensions share one namespace.
        auto [found, inserted] = methods_.emplace(function.qualified_name, sid);
        if (!inserted) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0202",
                 "duplicate method name",
                 syntax.span,
                 {{node(sem_.functions[found->second.value].syntax).span, "previous declaration"}},
                 {"Yugo does not overload methods by argument types or conditions"},
                 {}});
        }
    } else if (gpu_target) {
        // The portable declaration owns the ordinary name regardless of source order.
        gpu_variants_[variant_index].function = sid;
    } else {
        auto [found, inserted] = sem_.names.emplace(qualified_name(id), sid);
        if (!inserted) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0202",
                 "duplicate function '" + name(syntax.name) + "'",
                 syntax.span,
                 {{node(sem_.functions[found->second.value].syntax).span, "previous declaration"}},
                 {"Yugo does not overload function names by argument types"},
                 {}});
        }
        if (name(syntax.name) == "main" && source_module(id).value == 1) {
            sem_.main = sid;
            if (features_attribute) {
                error(features_attribute, "E0830",
                      "@target_features is invalid on main; the program's entry runs on every "
                      "CPU the build targets");
            }
            if (!function.parameters.empty() || !function.generics.empty() ||
                (function.result != sem::builtin(mir::Builtin::Void) &&
                 function.result != sem::builtin(mir::Builtin::I32) &&
                 function.result != sem_.types.named("Int"))) {
                error(id, "E0213", "main takes no parameters and returns Void, i32, or Int");
            }
        }
    }
    check_primitive(function);
    if (function.opaque_result) {
        opaque_functions_.push_back(sid);
    }
    sem_.functions.push_back(std::move(function));
    if (default_handler) {
        pending_default_handlers_.push_back({sid, default_handler});
    }
    if (reference_attribute) {
        pending_references_.push_back({sid, reference_attribute});
    }
    if (requirement && syntax.body()) {
        auto implementation = sem_.functions[sid.value];
        implementation.requirement = {};
        implementation.default_owner = requirement;
        implementation.symbol += "_default";
        auto body = sem::FunctionId{static_cast<uint32_t>(sem_.functions.size())};
        sem_.functions.push_back(std::move(implementation));
        sem_.functions[sid.value].default_implementation = body;
    }
    if (sem_.functions[sid.value].async) {
        conform_frame(sid);
    }
    if (sem_.functions[sid.value].generator) {
        conform_generator(sid);
    }
}
void Collector::signed_function(NodeId id, sem::TypeId owner) {
    auto errors = c_.diagnostics.error_count();
    auto first = sem_.functions.size();
    if (!continuing()) {
        signature(id, owner);
        return;
    }
    try {
        signature(id, owner);
    } catch (const meta::Failure& failure) {
        c_.diagnostics.emit(
            {Severity::Error, "E0350", failure.what(), failure.span, failure.trace, {}, {}});
    }
    if (c_.diagnostics.error_count() == errors) {
        return;
    }
    for (auto i = first; i < sem_.functions.size(); ++i) {
        if (sem_.functions[i].syntax == id) {
            sem_.functions[i].poisoned = true;
        }
    }
}
void Collector::evaluate_constant_declaration(meta::Declaration& declaration) {
    if (!continuing()) {
        evaluate_declaration(declaration, declaration.syntax);
        return;
    }
    try {
        evaluate_declaration(declaration, declaration.syntax);
    } catch (const meta::Failure& failure) {
        c_.diagnostics.emit(
            {Severity::Error, "E0350", failure.what(), failure.span, failure.trace, {}, {}});
    }
}
void Collector::constant_function_body(sem::FunctionId id) {
    if (!continuing()) {
        constant_body(id);
        return;
    }
    try {
        constant_body(id);
    } catch (const meta::Failure& failure) {
        c_.diagnostics.emit(
            {Severity::Error, "E0350", failure.what(), failure.span, failure.trace, {}, {}});
        sem_.functions[id.value].body_errors = true;
    }
}
void Collector::device_builtin_attribute(NodeId id, NodeId attribute, sem::Function& function) {
    if (c_.source_modules[source_module(id).value].name != "math") {
        error(attribute, "E0102", "@device_builtin is reserved for the math module");
        return;
    }
    auto arguments = c_.ast.children(attribute);
    auto value = arguments.size() == 1 ? node(node(arguments[0]).operand()) : Node{};
    auto builtin = value.kind == NodeKind::String ? cfg::device_builtin_named(name(value.name))
                                                  : cfg::DeviceBuiltin::None;
    if (builtin == cfg::DeviceBuiltin::None) {
        error(attribute, "E0102", "@device_builtin takes the name of a device builtin");
        return;
    }
    if (c_.ast.children(id).size() != cfg::device_builtin_contract(builtin).arity) {
        error(attribute, "E0102",
              "@device_builtin(\"" + std::string(name(value.name)) + "\") takes " +
                  std::to_string(cfg::device_builtin_contract(builtin).arity) + " parameters");
        return;
    }
    function.device_builtin = builtin;
}
bool Collector::trusted_module(const sem::Function& function) const {
    if (!function.syntax) {
        return false;
    }
    auto file = c_.ast[function.syntax].span.file;
    if (!file || file.value >= c_.file_scopes.size()) {
        return false;
    }
    auto module = c_.file_scopes[file.value].module.value;
    return module < c_.trusted_modules.size() && c_.trusted_modules[module];
}
void Collector::run() {
    if constexpr (!user_async_enabled) {
        check_async_syntax();
    }
    sem_.info.resize(c_.ast.size());
    flatten_declarations();
    index_reexports();
    check_nested_modules();
    for (auto id : declarations_) {
        auto syntax = node(id);
        if (syntax.kind == NodeKind::ModuleSafety) {
            continue;
        }
        if (syntax.kind == NodeKind::Extension) {
            extension_nodes_.push_back(id);
            continue;
        }
        uint32_t visibility = syntax.modifiers & AccessModifiers;
        if (visibility && (visibility & (visibility - 1))) {
            error(id, "E0242", "choose one visibility modifier");
        }
        if (syntax.kind != NodeKind::Function && syntax.kind != NodeKind::ModuleSafety &&
            (syntax.modifiers & (Safe | Unsafe))) {
            error(id, "E0280", "safety modifiers apply to functions or module directives");
        }
        if ((syntax.kind == NodeKind::Struct || syntax.kind == NodeKind::Enum) &&
            (syntax.modifiers & (Unsafe | Borrowing | Inout | Static | Mutating))) {
            error(id, "E0102", "this modifier is not valid on a type declaration");
        }
        if ((syntax.modifiers & Scoped) && syntax.kind != NodeKind::Struct &&
            syntax.kind != NodeKind::Enum) {
            error(id, "E0217", "'scoped' is only supported on a struct or enum declaration");
        }
        if ((syntax.modifiers & Immovable) && syntax.kind != NodeKind::Struct) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0848",
                 "'immovable' is only supported on a struct declaration",
                 syntax.span,
                 {},
                 {"an enum, tuple or array holding an immovable value is immovable already"},
                 {}});
        }
        if (syntax.kind != NodeKind::Import && imported_module(syntax.name, id)) {
            error(id, "E0242", "declaration conflicts with an import qualifier in this file");
        }
        if (syntax.kind == NodeKind::Struct || syntax.kind == NodeKind::Enum ||
            syntax.kind == NodeKind::Protocol) {
            if (reserved_type_name(name(syntax.name))) {
                error(id, "E0202", "this type name is reserved by the language");
                continue;
            }
        }
        if (syntax.kind == NodeKind::Struct) {
            auto spelling = qualified_name(id);
            if (type_names_.contains(spelling) || protocol_names_.contains(spelling) ||
                aliases_.contains(spelling) || sem_.types.named(name(syntax.name))) {
                error(id, "E0202", "duplicate type '" + spelling + "'");
                continue;
            }
            auto type = sem_.types.record(spelling);
            sem_.types[type].declaration = id;
            sem_.types.record(type).immovable = syntax.modifiers & Immovable;
            sem_.types.record(type).noncopyable = syntax.modifiers & (Noncopyable | Immovable);
            for (auto member : c_.ast.children(id)) {
                sem_.types.record(type).declared_destructor |=
                    node(member).kind == NodeKind::Deinit;
            }
            sem_.types.record(type).scoped = syntax.modifiers & Scoped;
            sem_.types.record(type).union_layout = syntax.marks & UnionLayout;
            record_representation(id, type);
            bool repr_c = sem_.types.record(type).repr_c;
            for (auto attribute : c_.ast.children(syntax.attributes)) {
                if (name(node(attribute).name) == "c_opaque") {
                    sem_.types.record(type).c_layout.opaque = true;
                }
            }
            // Set representation flags before any application copies the record; validate
            // the shape after collecting its fields.
            for (auto attribute : c_.ast.children(syntax.attributes)) {
                auto spelling = name(node(attribute).name);
                bool simd = spelling == "simd";
                if (spelling == "columns") {
                    auto arguments = c_.ast.children(attribute);
                    auto value =
                        arguments.size() == 1 ? node(node(arguments[0]).operand()) : Node{};
                    auto role = value.kind == NodeKind::String ? name(value.name) : std::string();
                    if (c_.source_modules[source_module(id).value].name != "core") {
                        error(attribute, "E0102", "@columns is reserved for the core module");
                    } else if (!arguments.empty() && role != "growable" && role != "local" &&
                               role != "read" && role != "write") {
                        error(attribute, "E0102",
                              "@columns takes nothing, \"growable\", \"local\", \"read\" or "
                              "\"write\"");
                    } else if (role == "growable" || role == "local") {
                        sem_.types.record(type).column_storage =
                            role == "local" ? sem::ColumnStorage::Local : sem::ColumnStorage::Owned;
                    } else if (role == "read" || role == "write") {
                        sem_.types.record(type).column_view = role == "read" ? 1 : 2;
                    } else {
                        sem_.types.record(type).columns = true;
                    }
                    continue;
                }
                if (spelling == "contextual") {
                    if (!c_.ast.children(attribute).empty()) {
                        error(attribute, "E0702", "@contextual takes no arguments");
                    }
                    contextual_types_.insert(type.value);
                    continue;
                }
                bool group = spelling == "group_block";
                if (!simd && !group && spelling != "subgroup_matrix") {
                    continue;
                }
                auto owner = simd ? "simd" : "tile";
                if (c_.source_modules[source_module(id).value].name != owner) {
                    error(attribute, "E0102",
                          "@" + spelling + " is reserved for the " + owner + " module");
                } else if (!c_.ast.children(attribute).empty()) {
                    error(attribute, "E0102", "@" + spelling + " takes no arguments");
                } else if (simd) {
                    sem_.types.record(type).simd = true;
                } else if (group) {
                    sem_.types.record(type).group_block = true;
                    group_blocks_ = true;
                } else {
                    sem_.types.record(type).matrix = true;
                }
            }
            if ((syntax.marks & UnionLayout) && !repr_c) {
                error(id, "E0282", "a union requires @repr(\"C\")");
            }
            // An immovable C record (a kernel list node) is noncopyable but has a C layout.
            if (repr_c && (syntax.generics.count || (syntax.modifiers & (Noncopyable | Scoped)))) {
                error(id, "E0282", "C records must be concrete owned Copyable types");
            }
            // Runtime-patched views and fixed-region prefixes require fixed field offsets. C
            // representation would change their structural validity or reject scoped views.
            if (spelling == "tile.Matrix" || spelling == "tile.MatrixWrite" ||
                spelling == "core.RegionState" || spelling == "core.RegionChunk") {
                sem_.types.record(type).declaration_order = true;
            }
            auto semantic_type = type;
            records_[id.value] = semantic_type;
            type_names_[spelling] = semantic_type;
            type_declarations_[semantic_type.value] = id;
        } else if (syntax.kind == NodeKind::Enum) {
            auto spelling = qualified_name(id);
            if (type_names_.contains(spelling) || protocol_names_.contains(spelling) ||
                aliases_.contains(spelling) || sem_.types.named(name(syntax.name))) {
                error(id, "E0202", "duplicate type '" + spelling + "'");
                continue;
            }
            auto semantic_type = sem_.types.enumeration(spelling);
            sem_.types.enumeration(semantic_type).noncopyable = syntax.modifiers & Noncopyable;
            sem_.types.enumeration(semantic_type).scoped = syntax.modifiers & Scoped;
            sem_.types[semantic_type].declaration = id;
            enum_representation(id, semantic_type);
            enums_[id.value] = semantic_type;
            type_names_[spelling] = semantic_type;
            type_declarations_[semantic_type.value] = id;
        } else if (syntax.kind == NodeKind::Protocol) {
            if ((syntax.generics.count && !syntax.effect_declaration()) ||
                (syntax.modifiers & ~AccessModifiers)) {
                error(id, "E0251",
                      syntax.effect_declaration()
                          ? "effects cannot have type modifiers"
                          : "protocols cannot have generic parameters or type modifiers");
            }
            sem::ProtocolId protocol{static_cast<uint32_t>(sem_.protocols.size())};
            auto spelling = qualified_name(id);
            if (!protocol_names_.emplace(spelling, protocol).second ||
                type_names_.contains(spelling) || aliases_.contains(spelling)) {
                error(id, "E0202", "duplicate protocol or type name");
            }
            sem::GenericParameter self;
            self.syntax = id;
            self.name = c_.atoms.intern("Self");
            self.protocols = {protocol};
            auto parameter = sem_.types.parameter(std::move(self), "Self");
            declared_parameters_.push_back(parameter);
            sem::Protocol metadata;
            metadata.syntax = id;
            metadata.name = spelling;
            metadata.self = sem_.types.parameter(parameter).type;
            metadata.effect = syntax.effect_declaration();
            for (auto generic : c_.ast.children(syntax.generics)) {
                if (metadata.effect) {
                    metadata.primary.push_back(node(generic).name);
                }
            }
            for (auto member : c_.ast.children(id)) {
                metadata.exclusive |= metadata.effect && node(member).kind == NodeKind::Function &&
                                      (node(member).modifiers & Mutating);
                metadata.suspending |= metadata.effect && node(member).kind == NodeKind::Function &&
                                       (node(member).modifiers & Suspend);
            }
            sem_.protocols.push_back(std::move(metadata));
        } else if (syntax.kind == NodeKind::AssociatedBinding) {
            declare_alias(id);
        } else if (syntax.kind == NodeKind::AssociatedType) {
            error(id, "E0253", "associatedtype belongs in a protocol");
        } else if (syntax.kind != NodeKind::Function && syntax.kind != NodeKind::Import &&
                   syntax.kind != NodeKind::Global && syntax.kind != NodeKind::Constant &&
                   syntax.kind != NodeKind::AttributeDeclaration &&
                   syntax.kind != NodeKind::AsmFragment && syntax.kind != NodeKind::SpecModel &&
                   syntax.kind != NodeKind::SpecRefinement) {
            error(id, "E0102", "declaration is not implemented in this compiler stage");
        }
    }
    if (halted()) {
        return;
    }
    resolve_extensions();
    declare_constants();
    declare_attributes();
    declare_asm_fragments();
    declare_protocol_parents();
    declare_scalar_conformances();
    declare_comparable_conformances();
    declare_numeric_conformances();
    declare_format_conformances();
    declare_structural_conformances();
    if (halted()) {
        return;
    }
    declare_associated_types();
    declare_associated_constants();
    if (halted()) {
        return;
    }
    // Every nominal and protocol name is visible before resolving any parameters or fields.
    for (auto id : declarations_) {
        auto found = type_names_.find(qualified_name(id));
        if (found == type_names_.end() || sem_.types[found->second].declaration != id) {
            continue;
        }
        auto type = found->second;
        self_type_ = {};
        sem_.types[type].parameters = declare_generics(id);
        for (auto attribute : c_.ast.children(node(id).attributes)) {
            if (name(node(attribute).name) != "needs_drop" ||
                sem_.types[type].kind != sem::TypeKind::Record) {
                continue;
            }
            auto arguments = c_.ast.children(attribute);
            std::vector<sem::TypeId> condition;
            for (auto argument : arguments) {
                auto value = node(node(argument).operand());
                auto parameter = node(argument).name || value.kind != NodeKind::Name
                                     ? sem::ParameterId{}
                                     : generic_parameter(value.name);
                if (!parameter || sem_.types.parameter(parameter).size) {
                    error(argument, "E0102",
                          "@needs_drop names type parameters of the struct it marks");
                    continue;
                }
                condition.push_back(sem_.types.parameter(parameter).type);
            }
            if (arguments.empty()) {
                error(attribute, "E0102", "@needs_drop names at least one type parameter");
            }
            sem_.types.record(type).drop_condition = std::move(condition);
        }
        const auto raw_syntax = raw_type_syntax(id);
        std::vector<std::pair<NodeId, const Extension*>> entries;
        for (auto conformance : c_.ast.children(node(id).annotation())) {
            entries.emplace_back(conformance, nullptr);
        }
        for (auto index : type_extensions_[type.value]) {
            for (auto conformance : c_.ast.children(node(extensions_[index].syntax).annotation())) {
                entries.emplace_back(conformance, &extensions_[index]);
            }
        }
        std::vector<std::pair<sem::ProtocolId, NodeId>> declared;
        for (auto [conformance, extension] : entries) {
            if (conformance == raw_syntax) {
                continue;
            }
            auto spelling = name(node(conformance).name);
            if (sem::reflection_marker(spelling).read && c_.ast.children(conformance).empty()) {
                if (extension) {
                    error(conformance, "E0251",
                          "reflection permissions belong in the type's declaration");
                    continue;
                }
                sem_.types[type].reflection.merge(sem::reflection_marker(spelling));
                continue;
            }
            if (spelling == "Send" || spelling == "Sync" || (node(conformance).marks & Negated)) {
                if (!extension) {
                    error(conformance, "E0251",
                          spelling + " is structural; assert it with 'unsafe extension " +
                              name(node(id).name) + ": " + spelling + " {}'");
                }
                continue;
            }
            if ((spelling == "ZeroValid" || spelling == "AnyBitsValid") &&
                c_.ast.children(conformance).empty()) {
                if (extension) {
                    error(conformance, "E0251",
                          "validity markers belong in the type's declaration");
                    continue;
                }
                bool any_bits = spelling == "AnyBitsValid";
                if (sem_.types[type].kind == sem::TypeKind::Record) {
                    auto& record = sem_.types.record(type);
                    record.zero_valid = true;
                    record.any_bits_valid |= any_bits;
                    // Byte images (raw.read_value) see declaration order.
                    record.declaration_order |= any_bits;
                }
                validity_markers_.push_back({type, conformance, any_bits});
                continue;
            }
            auto protocol = protocol_names_.find(lookup_key(spelling, conformance));
            bool iterator =
                protocol != protocol_names_.end() &&
                sem_.types.iterator_parameter(sem_.protocols[protocol->second.value].self);
            bool scoped_protocol =
                protocol != protocol_names_.end() && sem_.protocols[protocol->second.value].scoped;
            if ((node(id).modifiers & Scoped) && !iterator && !scoped_protocol) {
                error(conformance, "E0217",
                      "scoped structs require a '?Owned' protocol or core.Iterator refinement");
                continue;
            }
            auto previous = protocol == protocol_names_.end()
                                ? declared.end()
                                : std::find_if(declared.begin(), declared.end(), [&](auto& entry) {
                                      return entry.first == protocol->second;
                                  });
            if (protocol == protocol_names_.end() || !c_.ast.children(conformance).empty()) {
                Diagnostic diagnostic{Severity::Error,
                                      "E0251",
                                      "conformance must name a declared protocol",
                                      node(conformance).span,
                                      {},
                                      {},
                                      {}};
                // Qualifiers are per file: an extension in another file of the module needs
                // its own import of the protocol's module.
                auto dot = spelling.find('.');
                if (dot != std::string::npos && lookup_key(spelling, conformance).empty()) {
                    auto qualifier = spelling.substr(0, dot);
                    bool loaded =
                        std::any_of(c_.source_modules.begin(), c_.source_modules.end(),
                                    [&](const auto& module) { return module.name == qualifier; });
                    if (loaded) {
                        diagnostic.notes.push_back("'" + qualifier +
                                                   "' is not imported in this file; add 'import " +
                                                   qualifier + "'");
                    }
                }
                c_.diagnostics.emit(std::move(diagnostic));
            } else if (previous != declared.end()) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0267",
                                     "'" + type_name(type) +
                                         "' already declares a conformance to '" + spelling + "'",
                                     node(conformance).span,
                                     {{node(previous->second).span, "first declared here"}},
                                     {"a type declares each conformance once; one conditional "
                                      "conformance can cover every case"},
                                     {}});
            } else if (closed_numeric(protocol->second)) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0227",
                     "only built-in numeric types conform to '" + spelling + "'",
                     node(conformance).span,
                     {},
                     {"closed numeric protocols admit built-in operators in generic code; "
                      "give a struct operators through core.Add, core.Multiply and the other "
                      "operator protocols instead"},
                     {}});
            } else if (closed_marker(protocol->second) &&
                       !(protocol_names_.contains("core.Real") &&
                         protocol->second == protocol_names_.at("core.Real") &&
                         sem_.types[type].kind == sem::TypeKind::Record &&
                         sem_.types.record(type).simd &&
                         c_.source_modules[source_module(conformance).value].name == "simd")) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0227",
                     "only built-in types conform to '" + spelling + "'",
                     node(conformance).span,
                     {},
                     {"core.VectorElement and core.Real are closed: they name the lane types of "
                      "simd.Vector and the floating-point types the float functions accept"},
                     {}});
            } else if (columnar_protocol(protocol->second) && extension) {
                // Only the type declaration may grant Columnar access to every field.
                error(conformance, "E0251", "core.Columnar belongs in the type's declaration");
            } else {
                visible(sem_.protocols[protocol->second.value].syntax, conformance);
                if (iterator && sem_.types[type].kind == sem::TypeKind::Record) {
                    sem_.types.record(type).iterator_state = true;
                }
                if (columnar_protocol(protocol->second)) {
                    columnar_types_.emplace_back(type, conformance);
                    if (sem_.types[type].kind == sem::TypeKind::Record) {
                        sem_.types.record(type).columnar = true;
                    }
                }
                declared.emplace_back(protocol->second, conformance);
                sem_.types[type].reflection.merge(
                    sem_.types.reflection_permissions(sem_.protocols[protocol->second.value].self));
                if (extension && node(extension->syntax).constraints.count) {
                    conditional_sites_[type.value].push_back(
                        {protocol->second, conformance,
                         static_cast<uint32_t>(extension - extensions_.data())});
                } else {
                    sem_.types[type].protocols.push_back(protocol->second);
                }
            }
        }
    }
    declare_associated_bindings();
    if (halted()) {
        return;
    }
    declare_extension_scopes();
    declare_capability_assertions();
    constant_headers_ready_ = true;
    for (auto id : declarations_) {
        if (auto found = type_names_.find(qualified_name(id));
            found != type_names_.end() && sem_.types[found->second].declaration == id) {
            auto errors = c_.diagnostics.error_count();
            complete_nominal(found->second);
            sem_.types[found->second].poisoned |= c_.diagnostics.error_count() != errors;
        }
    }
    generic_context_.clear();
    self_type_ = {};
    if (halted()) {
        return;
    }
    check_representations();
    check_capability_assertions();
    check_simd_contract();
    check_columns_contract();
    check_columnar_types();
    check_matrix_contract();
    check_inline_types();
    // Recursive inline storage has no layout; nothing downstream can proceed.
    if (!c_.ok() && (!continuing() || inline_cycle_)) {
        return;
    }
    // Nominal fields are complete before metadata traversal can expand applications.
    for (const auto& [syntax_id, type] : records_) {
        for (auto field : sem_.types.record(type).fields) {
            if (meta::compile_only(sem_.types, field.type)) {
                error(NodeId{syntax_id}, "E0351",
                      "runtime stored fields cannot contain compile-time type metadata");
            }
        }
    }
    for (const auto& [syntax_id, type] : enums_) {
        for (auto variant : sem_.types.enumeration(type).variants) {
            if (meta::compile_only(sem_.types, variant.payload)) {
                error(NodeId{syntax_id}, "E0351",
                      "runtime enum payloads cannot contain compile-time type metadata");
            }
        }
    }
    for (uint32_t i = 1; i < sem_.protocols.size(); ++i) {
        auto protocol = sem_.protocols[i];
        auto errors = c_.diagnostics.error_count();
        for (auto member : c_.ast.children(protocol.syntax)) {
            if (node(member).kind == NodeKind::AssociatedType ||
                node(member).kind == NodeKind::Constant) {
                continue;
            }
            if (nested_kind(node(member).kind)) {
                continue;
            }
            if (node(member).kind == NodeKind::AssociatedBinding) {
                error(member, "E0253",
                      "protocol associated types require explicit bindings in each conformance");
            } else if (node(member).kind != NodeKind::Function) {
                error(member, "E0251",
                      "protocols contain methods, associated types and constant requirements");
            } else {
                signature(member, protocol.self, sem::ProtocolId{i});
            }
        }
        sem_.protocols[i].poisoned |=
            c_.diagnostics.error_count() != errors || recovered(protocol.syntax);
    }
    if (halted()) {
        return;
    }
    collect_protocol_requirements();
    if (halted()) {
        return;
    }
    iterator_requirements();
    check_effect_declarations();
    declare_operator_protocols();
    for (auto id : declarations_) {
        if (node(id).kind == NodeKind::Function) {
            signed_function(id, {});
        }
        if (auto found = records_.find(id.value); found != records_.end()) {
            for (auto member : c_.ast.children(id)) {
                if (node(member).kind == NodeKind::Function ||
                    node(member).kind == NodeKind::Deinit) {
                    // Destructors would make scoped descriptor transfers observable. SubRegion
                    // alone is noncopyable and its destructor keeps the views live.
                    if (sem_.types.record(found->second).scoped &&
                        node(member).kind == NodeKind::Deinit &&
                        c_.source_modules[source_module(id).value].name != "core") {
                        error(member, "E0217", "scoped structs cannot declare deinit");
                    } else {
                        signed_function(member, found->second);
                    }
                } else if (node(member).kind != NodeKind::Field &&
                           node(member).kind != NodeKind::AssociatedBinding &&
                           node(member).kind != NodeKind::Constant &&
                           node(member).kind != NodeKind::Extension &&
                           node(member).kind != NodeKind::Contract &&
                           !nested_kind(node(member).kind)) {
                    error(member, "E0102", "member is not implemented in this compiler stage");
                }
            }
        }
        if (auto found = enums_.find(id.value); found != enums_.end()) {
            for (auto member : c_.ast.children(id)) {
                if (node(member).kind == NodeKind::Function) {
                    signed_function(member, found->second);
                } else if (node(member).kind == NodeKind::Contract) {
                    error(member, "E0102", "type invariants apply to structs");
                } else if (node(member).kind != NodeKind::EnumCase &&
                           node(member).kind != NodeKind::AssociatedBinding &&
                           node(member).kind != NodeKind::Constant &&
                           node(member).kind != NodeKind::Extension &&
                           !nested_kind(node(member).kind)) {
                    error(member, "E0102", "enum members must be cases, methods or types");
                }
            }
            if (auto synthesized = synthesized_members_.find(id.value);
                synthesized != synthesized_members_.end()) {
                for (auto member : synthesized->second) {
                    signed_function(member, found->second);
                }
            }
        }
    }
    resolve_gpu_targets();
    sign_extension_members();
    for (auto [_, type] : records_) {
        if (sem_.types.record(type).repr_c && !sem_.types.record(type).c_layout.opaque &&
            !sem_.types.record(type).c_layout.flexible && !c_compatible(type)) {
            Diagnostic diagnostic{
                Severity::Error,
                "E0282",
                "C records require nonempty C-compatible fields and cannot have deinit",
                node(sem_.types[type].declaration).span,
                {},
                {},
                {}};
            for (const auto& field : sem_.types.record(type).fields) {
                if (sem_.types.floating(field.type) && sem_.types.numeric(field.type).bits == 16) {
                    diagnostic.labels.push_back(
                        {field.span, "'" + type_name(field.type) +
                                         "' has no portable C type; store its bit pattern as u16"});
                }
            }
            c_.diagnostics.emit(std::move(diagnostic));
        }
    }
    bind_scalar_conformances();
    bind_comparable_conformances();
    bind_numeric_conformances();
    bind_format_conformances();
    bind_structural_conformances();
    auto global_errors = c_.diagnostics.error_count();
    declare_globals();
    globals_failed_ = c_.diagnostics.error_count() != global_errors;
    mark_gpu_batch();
    headers_complete_ = true;
    for (auto [applied, use] : std::exchange(pending_sizes_, {})) {
        check_applied_sizes(applied, use);
    }
    sem_.types.constraints_complete = true;
    sem_.types.invalidate_normalization();
    for (uint32_t i = 1; i < value_predicates_.size() && !halted(); ++i) {
        auto syntax = value_predicates_[i].syntax;
        check_where_constraints({{syntax, {}, {}, {}, sem::PredicateId{i}, {}}}, {}, syntax, true);
    }
    if (halted()) {
        return;
    }
    for (auto constraint : pending_constraints_) {
        check_constraints(constraint.parameter, constraint.argument, constraint.where,
                          constraint.conformance);
    }
    for (auto [type, where] : pending_dynamic_types_) {
        check_dynamic_type(type, where);
    }
    check_opaque_headers();
    for (const auto& function : sem_.functions) {
        if (function.poisoned) {
            continue;
        }
        for (size_t i = 0; i < function.parameters.size(); ++i) {
            const auto& parameter = function.parameters[i];
            if (parameter.convention == mir::Convention::Owned && parameter.type &&
                !sem_.types.sized(parameter.type)) {
                error(function.syntax, "E0257", "an unsized parameter must use borrowing or inout");
            }
            if (parameter.convention == mir::Convention::Owned && parameter.type &&
                !sem_.types.movable(parameter.type)) {
                immovable_parameter(function, i);
            }
        }
        if (function.result && function.result != builtin(mir::Builtin::Never) &&
            !sem_.types.sized(function.result)) {
            error(function.syntax, "E0257", "an unsized result requires a reference or owner");
        }
        auto moved_out = [&](sem::TypeId held, const char* what) {
            if (held && !sem_.types.movable(held)) {
                immovable_error(node(function.syntax).span,
                                "'" + type_name(held) + "' is immovable, but " + what +
                                    " is moved out of its frame",
                                held,
                                {"return an owner such as a PinnedBox, or build the value in "
                                 "place with an 'out' function"});
            }
        };
        if (function.async) {
            moved_out(function.output, "an async function's result");
        } else if (function.generator) {
            moved_out(function.element, "a generator's element");
        } else if (function.yielding) {
            moved_out(function.element, "a yielded element");
            moved_out(function.output, "a yielding function's result");
        }
    }
    for (auto [_, type] : type_names_) {
        auto declaration = sem_.types[type].declaration;
        if (sem_.types[type].kind == sem::TypeKind::Record &&
            !sem_.types.record(type).drop_condition.empty() &&
            !sem_.types.record(type).destructor) {
            error(declaration, "E0102", "@needs_drop marks a struct that declares a deinit");
        }
        if (sem_.types[type].kind == sem::TypeKind::Record && sem_.types.record(type).scoped) {
            if (!(sem_.types.record(type).iterator_state
                      ? cfg::iterator_value_shape(sem_.types, type)
                      : cfg::descriptor_shape(sem_.types, type))) {
                error(declaration, "E0217",
                      "scoped structs contain view fields or Copyable owned metadata; "
                      "resource guards are not permitted");
            }
        } else if (sem_.types[type].kind == sem::TypeKind::Enum &&
                   sem_.types.enumeration(type).scoped) {
            if (!cfg::descriptor_shape(sem_.types, type)) {
                error(declaration, "E0217",
                      "scoped enum payloads contain views or Copyable owned values; resource "
                      "guards are not permitted");
            }
        } else if (sem_.types.scoped(type) && cfg::inline_views(sem_.types, type) &&
                   !cfg::iterator_state(sem_.types, type)) {
            error(declaration, "E0217",
                  "stored views require an explicit 'scoped struct' or a scoped wrapper");
        }
    }
    check_conversion_cases();
    for (uint32_t i = 1; i < sem_.types.size(); ++i) {
        auto type = sem::TypeId{i};
        auto kind = sem_.types[type].kind;
        check_type_storage(type, sem_.types[type].origin);
        if (auto definition = sem_.types[type].definition) {
            check_where_constraints(sem_.types[definition].constraints,
                                    sem_.types.environment(type), sem_.types[type].declaration);
        }
        if (kind == sem::TypeKind::ManualStorage &&
            sem_.types.scoped(sem_.types.manual_storage(type).element) &&
            (sem_.types.manual_storage(type).initialized ||
             !cfg::heap_view_shape(sem_.types, sem_.types.manual_storage(type).element))) {
            c_.diagnostics.error("E0281", sem_.types[type].origin,
                                 "manual storage cannot contain a scoped value");
        }
        if (kind == sem::TypeKind::Cell && sem_.types.scoped(sem_.types.cell(type).element)) {
            c_.diagnostics.error("E0271", sem_.types[type].origin,
                                 "cells cannot contain a scoped value");
        }
        if (kind == sem::TypeKind::Owner && sem_.types.scoped(sem_.types.owner(type).element) &&
            (!cfg::heap_view_owner(sem_.types.owner(type).kind) ||
             !cfg::heap_view_shape(sem_.types, sem_.types.owner(type).element))) {
            c_.diagnostics.error("E0270", sem_.types[type].origin,
                                 "heap owners hold owned values; Storage, Unique and Shared may "
                                 "also hold Copyable read-only views");
        }
        if (kind == sem::TypeKind::Function &&
            !cfg::function_contract_valid(sem_.types, sem_.types.function(type), true)) {
            c_.diagnostics.error("E0260", sem_.types[type].origin,
                                 "invalid function parameter conventions or result dependencies");
        }
        if ((kind == sem::TypeKind::Guard && sem_.types.scoped(sem_.types.guard(type).element)) ||
            (kind == sem::TypeKind::Span && sem_.types.scoped(sem_.types.span(type).element) &&
             !cfg::addressable_views(sem_.types, sem_.types.span(type).element)) ||
            (kind == sem::TypeKind::Array && sem_.types.scoped(sem_.types.array(type).element) &&
             !cfg::descriptor_shape(sem_.types, sem_.types.array(type).element)) ||
            (kind == sem::TypeKind::Reference &&
             sem_.types.scoped(sem_.types.pointer(type).element) &&
             !sem_.types.callable(sem_.types.pointer(type).element) &&
             !cfg::scoped_owner(sem_.types, sem_.types.pointer(type).element) &&
             !cfg::addressable_views(sem_.types, sem_.types.pointer(type).element))) {
            c_.diagnostics.error("E0217", sem_.types[type].origin,
                                 "unsupported scoped descriptor storage");
        }
    }
    for (uint32_t i = 1; i < sem_.types.size(); ++i) {
        auto type = sem::TypeId{i};
        if (sem_.types[type].kind != sem::TypeKind::Parameter) {
            continue;
        }
        auto parameter = std::get<sem::ParameterId>(sem_.types[type].data);
        auto metadata = sem_.types.parameter(parameter);
        if (metadata.equivalent && !metadata.binding_placeholder &&
            !sem_.types.holds({metadata.syntax, type, {}, parameter})) {
            error(metadata.syntax, "E0254",
                  "same-type relationship violates the type's required bounds");
        }
    }
    for (const auto& function : sem_.functions) {
        check_where_constraints(function.constraints, {}, function.syntax, true);
    }
    check_associated_bindings();
    check_associated_constants();
    check_protocol_constraints();
    check_conformances();
    inherit_allocation();
    check_default_handlers();
    check_references();
    check_contextual_types();
    check_restricted_code();
    sem_.methods = methods_;
    collect_tests();
    collect_kernels();
    if (c_.options.test) {
        synthesize_test_runner();
    }
    for (auto declaration : declarations_) {
        attributes_for(declaration);
        if (node(declaration).kind == NodeKind::Struct ||
            node(declaration).kind == NodeKind::Enum ||
            node(declaration).kind == NodeKind::Protocol) {
            for (auto member : c_.ast.children(declaration)) {
                if (!nested_kind(node(member).kind)) {
                    attributes_for(member);
                }
            }
        }
    }
    std::vector<std::string> constant_keys;
    for (const auto& [key, declaration] : c_.metaprogramming.declarations) {
        constant_keys.push_back(key);
    }
    for (const auto& key : constant_keys) {
        auto& declaration = c_.metaprogramming.declarations.at(key);
        if (declaration.owner && constant_members_.contains(declaration.syntax.value)) {
            if (sem_.types[declaration.owner].parameters.empty()) {
                try {
                    auto value = evaluate_member_constant(declaration.syntax, declaration.owner,
                                                          declaration.syntax);
                    if (c_.metaprogramming.valid(value)) {
                        declaration.value = value;
                        declaration.status = meta::Declaration::Status::Complete;
                    }
                } catch (const meta::Failure& failure) {
                    c_.diagnostics.emit({Severity::Error,
                                         "E0350",
                                         failure.what(),
                                         failure.span,
                                         failure.trace,
                                         {},
                                         {}});
                }
            }
            continue;
        }
        if (!declaration.owner || sem_.types[declaration.owner].parameters.empty()) {
            evaluate_constant_declaration(declaration);
        }
    }
    // Unused aliases report cycles and exposure too.
    std::vector<std::string> alias_keys;
    for (const auto& [key, alias] : aliases_) {
        alias_keys.push_back(key);
    }
    std::sort(alias_keys.begin(), alias_keys.end());
    for (const auto& key : alias_keys) {
        resolve_alias(key, aliases_.at(key).syntax);
    }
    // A bad default reports even when no call omits it.
    for (auto declaration : declarations_) {
        if (auto found = records_.find(declaration.value); found != records_.end()) {
            auto type = found->second;
            auto count = sem_.types.record(type).fields.size();
            for (size_t field = 0; field < count; ++field) {
                check_field_default(type, field);
            }
        }
    }
    for (uint32_t i = 1; i < sem_.functions.size(); ++i) {
        if (sem_.functions[i].defaults) {
            check_defaults(sem::FunctionId{i});
        }
    }
    if (c_.options.require_main && !sem_.main) {
        c_.diagnostics.error("E0213", {}, "no main function was declared");
    }
    for (auto& [name, function] : sem_.names) {
        if (type_names_.contains(name) || protocol_names_.contains(name)) {
            error(sem_.functions[function.value].syntax, "E0202",
                  "a function and a type cannot share a declaration name");
        }
    }
    if (halted()) {
        return;
    }
    for (uint32_t i = 1; i < sem_.functions.size() && !halted(); ++i) {
        check_cancelled(c_.options.cancel);
        auto syntax = sem_.functions[i].syntax;
        bool package = !syntax || c_.source_modules[source_module(syntax).value].root_package;
        auto start = std::chrono::steady_clock::now();
        check_body(sem::FunctionId{i});
        auto spent =
            std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start)
                .count();
        (package ? c_.scope_statistics.package_body_check
                 : c_.scope_statistics.dependency_body_check) += spent;
    }
    if (!halted()) {
        finish_opaque_results();
    }
    if (!halted()) {
        expand_group_programs();
    }
    for (uint32_t i = 1; i < sem_.functions.size() && (c_.ok() || continuing()); ++i) {
        const auto& function = sem_.functions[i];
        if (continuing() && (function.poisoned || function.body_errors)) {
            continue;
        }
        if (function.const_function) {
            if (function.result != builtin(mir::Builtin::Void) &&
                !meta::constant_capable(sem_.types, function.result, true)) {
                error(function.syntax, "E0351", "const function result is not constant-capable");
            }
            for (const auto& parameter : function.parameters) {
                if (cfg::exclusive(parameter.convention) ||
                    !meta::constant_capable(sem_.types, parameter.type, true)) {
                    error(function.syntax, "E0351",
                          "const functions require owned or borrowing constant-capable ConstValue "
                          "inputs; "
                          "add a ConstValue bound for a generic value type");
                }
            }
            if (function.external || function.exported || function.unsafe || function.closure ||
                function.coroutine() || !function.evidence.empty() ||
                (node(function.syntax).modifiers & (Mutating | Consuming))) {
                error(function.syntax, "E0351",
                      "const functions must be safe, synchronous and effect-free; "
                      "instance receivers must be read-only");
            }
            for (auto call : function.calls) {
                if (!sem_.functions[info(call).target].const_function &&
                    !c_.metaprogramming.map_queries.contains(call.value)) {
                    error(call, "E0351", "const functions may call only const-capable functions");
                }
            }
            // Trusted bodies were validated in the recorded compilation; defer building them until
            // constant evaluation needs them.
            if (!function.requirement && function.generics.empty() && (c_.ok() || continuing()) &&
                !trusted_module(function)) {
                constant_function_body(sem::FunctionId{i});
            }
        }
    }
}
void Collector::check_body(sem::FunctionId id) {
    auto errors = c_.diagnostics.error_count();
    auto silenced = silenced_;
    auto eager_errors = eager_errors_, eager_silenced = eager_silenced_;
    auto outer_warnings = std::move(body_warnings_);
    body_warnings_.clear();
    bool checked = sem_.functions[id.value].body_checked;
    ++body_depth_;
    check_body_impl(id);
    --body_depth_;
    auto& function = sem_.functions[id.value];
    // Errors of closure bodies checked early (infer_closure_result) are their own.
    function.body_errors |= c_.diagnostics.error_count() - errors != eager_errors_ - eager_errors ||
                            silenced_ - silenced != eager_silenced_ - eager_silenced ||
                            recovered(function.syntax);
    if (!checked && !function.body_errors && !c_.diagnostics.full()) {
        bool as_written = !function.unbuilt && !function.staged && !function.has_static_regions &&
                          !function.expansion_origin && !function.global_initializer() &&
                          !function.external && !function.requirement &&
                          function.primitive == sem::Primitive::None;
        for (auto& warning : body_warnings_) {
            if (as_written || warning.code == "W0001") {
                c_.diagnostics.emit(std::move(warning));
            }
        }
        if (as_written && function.body_checked) {
            unused_locals(id);
        }
    }
    body_warnings_ = std::move(outer_warnings);
}
void Collector::check_body_impl(sem::FunctionId id) {
    function_ = id;
    auto& function = sem_.functions[id.value];
    const auto& signature = function;
    if (function.body_checked || signature.external || signature.requirement ||
        signature.primitive != sem::Primitive::None) {
        return;
    }
    // Inactive GPU, CPU and paired assembly implementations have headers only.
    if (function.unbuilt) {
        function.body_checked = true;
        return;
    }
    // A failed signature leaves parameter types missing: nothing reliable to check. The
    // body has no locals, so it counts as erroneous for analysis and evaluation.
    if (function.poisoned && continuing()) {
        function.body_checked = true;
        function.body_errors = true;
        return;
    }
    function.body_checked = true;
    function.body_checking = true;
    scopes_ = {{}};
    evidence_scopes_.clear();
    evidence_used_.clear();
    constant_context_ = function.type_function ? 1 : 0;
    generic_context_ = function.expansion_origin ? expansion_parameters_ : function.generics;
    self_type_ =
        sem_.types.substitute(function.closure ? function.lexical_self : function.owner, {});
    if (function.global_initializer()) {
        silence(globals_failed_);
        check_global_initializers();
        return;
    }
    auto syntax = node(function.syntax);
    auto parameters = c_.ast.children(function.syntax);
    size_t offset = function.owner && !(syntax.modifiers & Static) ? 1 : 0;
    for (size_t p = 0; p < signature.parameters.size(); ++p) {
        const auto& parameter = signature.parameters[p];
        auto id = p < offset ? function.syntax : parameters[p - offset];
        add_local(id, c_.atoms.intern(parameter.name), parameter.type,
                  cfg::exclusive(parameter.convention), parameter.convention, true);
    }
    enter_evidence(function);
    closure_capture_bindings();
    enter_captured_evidence(sem_.functions[id.value]);
    unsafe_depth_ = function.unsafe ? 1 : 0;
    loops_.clear();
    defer_loop_depths_.clear();
    provide_depth_ = 0;
    if (auto statements = c_.ast.children(syntax.body());
        function.closure &&
        (function.coroutine() ? function.output : function.result) !=
            sem::builtin(mir::Builtin::Void) &&
        statements.size() == 1 && node(statements[0]).kind == NodeKind::ExpressionStatement &&
        !(node(statements[0]).marks & Discarded)) {
        info(statements[0]).resolution = sem::Resolution::ImplicitReturn;
    }
    bool returns = block(syntax.body(), false);
    check_column_rows(id);
    function.body_checking = false;
    if (inferring_result_ == id && !function.result && !unknown_results_.contains(id.value)) {
        function.result = sem_.types.tuple({});
    }
    unused_evidence(sem_.functions[id.value]);
    auto output = function.coroutine() ? function.output : signature.result;
    if (output != sem::builtin(mir::Builtin::Void) && !returns && !function.staged &&
        !unit_closure(function) && !function.has_static_regions &&
        !silence(recovered(function.syntax))) {
        error(function.syntax, "E0208", "not every path returns '" + sem_.types[output].name + "'");
    }
    if (function.async && function.has_static_regions) {
        error(function.syntax, "E0263", "async functions cannot contain static regions yet");
    }
    if (function.yields() && function.has_static_regions) {
        error(function.syntax, "E0230",
              "generators and functions that use Yield<T> cannot "
              "contain static regions");
    }
}
} // namespace yugo::detail
