#ifndef YUGO_VERIFY_SUBSCRIPTS_H
#define YUGO_VERIFY_SUBSCRIPTS_H
#include "yugo/frontend.h"

namespace yugo::proof {
// Collect gives operator calls a substituted requirement signature. A concrete
// Buffer subscript has a checked, statically selected witness with its own
// verified contract. Use that same witness for dependencies, calls and view
// summaries. Leave dynamic dispatch and protocol contracts alone.
inline cfg::FunctionId contract_definition(const Compilation& c, cfg::FunctionId signature) {
    const auto& context = c.semantics;
    auto original = context.body_definitions.at(signature.value);
    if (original.value >= context.functions.size() ||
        c.proofs.executables.contains(original.value)) {
        return original;
    }
    const auto& function = context.functions[original.value];
    if (!function.requirement ||
        (function.qualified_name != "core.IndexedCollection.at" &&
         function.qualified_name != "core.MutableIndexedCollection.at_mut")) {
        return original;
    }
    auto call = context.body_generic_calls.find(signature.value);
    if (call == context.body_generic_calls.end()) {
        return original;
    }
    const auto& arguments = context.info[call->second.value].arguments;
    if (arguments.empty() || !arguments.front().type) {
        return original;
    }
    auto witness = context.witness(arguments.front().type, sem::FunctionId{original.value});
    if (!witness || !c.proofs.executables.contains(witness.value)) {
        return original;
    }
    const auto& name = context.functions[witness.value].qualified_name;
    if (name != "core.Buffer.at" && name != "core.Buffer.at_mut") {
        return original;
    }
    return cfg::FunctionId{witness.value};
}
} // namespace yugo::proof
#endif
