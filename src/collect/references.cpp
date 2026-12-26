#include "agreement.h"
#include "asm_dialect.h"
#include "collect.h"

// `@reference(f)` pairs a function whose body uses assembly with a portable function of the
// same signature. The pair is resolved once every signature exists; Instances then serves
// requests for the paired function from its reference whenever the reference is active.
namespace yugo::detail {
namespace {
bool holds_asm_block(const Ast& ast, NodeId id, unsigned depth = 0) {
    if (!id || depth > 256) {
        return false;
    }
    if (ast[id].kind == NodeKind::AsmBlock) {
        return true;
    }
    bool found = false;
    ast.for_each_child(
        id, [&](NodeId child) { found = found || holds_asm_block(ast, child, depth + 1); });
    return found;
}
}

ReferenceSelection reference_selection(Compilation& c, NodeId attribute, NodeId body,
                                       const TargetFlags& flags) {
    auto args = c.ast.children(attribute);
    ReferenceSelection result;
    if (args.empty() || args.size() > 3 || c.ast[args[0]].name) {
        result.valid = false;
        return result;
    }
    NodeId condition;
    for (auto arg : args.subspan(1)) {
        auto label = c.atoms.get(c.ast[arg].name);
        if (label == "where" && !result.where) {
            result.where = c.ast[arg].operand();
        } else if (label == "asm_on" && !condition) {
            condition = c.ast[arg].operand();
        } else {
            result.valid = false;
            return result;
        }
    }
    auto architecture = c.module.target.architecture;
    bool structured = holds_asm_block(c.ast, body);
    // Prior to x86 blocks every unguarded structured pair was Arm64-only.
    result.unbuilt = structured && (!asm_dialect(architecture) ||
                                    (!condition && architecture != Architecture::Arm64));
    if (condition) {
        result.unbuilt |= !target_condition(c, condition, flags).value_or(false);
    }
    return result;
}

void Collector::check_references() {
    TargetFlags flags;

    for (auto [function_id, attribute] : pending_references_) {
        auto fail = [&](std::string message, std::vector<Label> labels = {}) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0868",
                                 std::move(message),
                                 node(attribute).span,
                                 std::move(labels),
                                 {},
                                 {}});
        };
        auto arguments = c_.ast.children(attribute);
        std::string spelling;
        if (arguments.size() > 1 && flags.empty()) {
            target_module_source(c_, flags);
        }
        auto selection = reference_selection(
            c_, attribute, node(sem_.functions[function_id.value].syntax).body(), flags);
        if (selection.valid) {
            const auto written = node(node(arguments[0]).operand());
            if (written.kind == NodeKind::Name) {
                spelling = name(written.name);
            } else if (written.kind == NodeKind::Member && written.base() &&
                       node(written.base()).kind == NodeKind::Name) {
                spelling = name(node(written.base()).name) + "." + name(written.name);
            }
        }
        if (spelling.empty()) {
            fail("@reference names one function with optional asm_on and where arguments: "
                 "@reference(portable_function, asm_on: target.is_arm64, where: condition)");
            continue;
        }
        auto target = named_function(spelling, attribute);
        if (!target) {
            fail("@reference names no function '" + spelling + "'");
            continue;
        }
        // Copies: signatures are compared, then one of them is updated.
        const auto paired = sem_.functions[function_id.value];
        const auto reference = sem_.functions[target.value];
        auto declared = [&](const sem::Function& function, std::string text) {
            return std::vector<Label>{{function.span, std::move(text)}};
        };
        if (target == function_id) {
            fail("a function cannot be its own reference");
            continue;
        }
        bool chained = std::any_of(pending_references_.begin(), pending_references_.end(),
                                   [&](const auto& other) { return other.first == target; });
        if (chained) {
            fail("the reference '" + spelling + "' has a reference of its own",
                 declared(reference, "a reference is the portable implementation, with no pair"));
            continue;
        }
        if (!paired.generics.empty() || !reference.generics.empty() || paired.owner ||
            reference.owner) {
            fail("@reference pairs two free functions that are not generic");
            continue;
        }
        if (paired.naked || paired.exported || paired.external || reference.external ||
            reference.naked) {
            fail("@reference cannot be combined with @naked, @export or @extern",
                 declared(reference, "the reference is declared here"));
            continue;
        }
        std::string difference;
        if (paired.parameters.size() != reference.parameters.size()) {
            difference = "it takes " + std::to_string(reference.parameters.size()) +
                         " parameters, not " + std::to_string(paired.parameters.size());
        }
        for (size_t i = 0; difference.empty() && i < paired.parameters.size(); ++i) {
            const auto& a = paired.parameters[i];
            const auto& b = reference.parameters[i];
            if (a.label != b.label) {
                difference = "parameter " + std::to_string(i + 1) + " is labelled '" + b.label +
                             "', not '" + a.label + "'";
            } else if (a.type != b.type || a.convention != b.convention) {
                difference = "parameter " + std::to_string(i + 1) + " has type '" +
                             type_name(b.type) + "', not '" + type_name(a.type) +
                             "', or another passing convention";
            }
        }
        if (difference.empty() && paired.result != reference.result) {
            difference = "it returns '" + type_name(reference.result) + "', not '" +
                         type_name(paired.result) + "'";
        }
        if (difference.empty() && paired.unsafe != reference.unsafe) {
            difference = std::string("it is ") + (reference.unsafe ? "" : "not ") + "unsafe";
        }
        if (difference.empty() && paired.variadic != reference.variadic) {
            difference = "one of them is variadic";
        }
        if (!difference.empty()) {
            fail("the reference '" + spelling + "' has a different signature: " + difference,
                 declared(reference, "the reference is declared here"));
            continue;
        }
        auto& function = sem_.functions[function_id.value];
        function.reference = target;
        function.unbuilt |= selection.unbuilt;
        function.reference_active = function.unbuilt || c_.options.asm_references;
    }
}
}
