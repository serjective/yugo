#include "collect.h"

namespace yugo::detail {
sem::TypeId Collector::resolved_result_type(sem::TypeId type) {
    return infers_wrapper_result() && !wrapper_result_->bindings.empty()
               ? sem_.types.substitute(type, wrapper_result_->bindings)
               : type;
}

bool Collector::result_holes(sem::TypeId type, unsigned depth) {
    if (!type || !infers_wrapper_result()) {
        return false;
    }
    auto& inference = *wrapper_result_;
    if (inference.exhausted) {
        return false;
    }
    if (++inference.work > 65536 || depth > 256) {
        error(sem_.functions[function_.value].syntax, "E0269",
              "callback result inference exceeds its comparison (65536) or depth (256) "
              "limit; write the result type");
        inference.exhausted = true;
        return false;
    }
    type = resolved_result_type(type);
    auto metadata = sem_.types[type];
    if (metadata.kind == sem::TypeKind::Parameter) {
        return wrapper_result_->holes.contains(std::get<sem::ParameterId>(metadata.data).value);
    }
    if (metadata.kind == sem::TypeKind::Enum &&
        sem_.types.enumeration(type).family != mir::EnumFamily::User) {
        auto variants = sem_.types.enumeration(type).variants;
        for (const auto& variant : variants) {
            auto fields = sem_.types.record(variant.payload).fields;
            for (const auto& field : fields) {
                if (result_holes(field.type, depth + 1)) {
                    return true;
                }
            }
        }
    }
    return false;
}

bool Collector::match_result_type(sem::TypeId pattern, sem::TypeId actual, NodeId origin,
                                  unsigned depth) {
    auto& inference = *wrapper_result_;
    if (inference.exhausted) {
        return false;
    }
    if (++inference.work > 65536 || depth > 256) {
        error(origin, "E0269",
              "callback result inference exceeds its comparison (65536) or "
              "depth (256) limit; write the result type");
        inference.exhausted = true;
        return false;
    }
    pattern = resolved_result_type(pattern);
    actual = resolved_result_type(actual);
    if (!pattern || !actual || pattern == actual || info(origin).no_completion) {
        return true;
    }
    auto metadata = sem_.types[pattern];
    if (metadata.kind == sem::TypeKind::Parameter &&
        inference.holes.contains(std::get<sem::ParameterId>(metadata.data).value)) {
        if (result_holes(actual)) {
            return true;
        }
        inference.bindings.emplace(std::get<sem::ParameterId>(metadata.data).value,
                                   sem::Argument{actual, {}});
        return true;
    }
    if (metadata.kind == sem::TypeKind::Enum && sem_.types[actual].kind == sem::TypeKind::Enum) {
        auto want = sem_.types.enumeration(pattern), have = sem_.types.enumeration(actual);
        if (want.family != mir::EnumFamily::User && want.family == have.family) {
            bool valid = true;
            for (size_t i = 0; i < want.variants.size(); ++i) {
                auto left = sem_.types.record(want.variants[i].payload).fields;
                auto right = sem_.types.record(have.variants[i].payload).fields;
                for (size_t j = 0; j < left.size(); ++j) {
                    valid &= match_result_type(left[j].type, right[j].type, origin, depth + 1);
                }
            }
            return valid;
        }
    }
    mismatch(origin, pattern, actual);
    return false;
}

sem::TypeId Collector::expression(NodeId id, sem::TypeId expected) {
    auto check = [&](sem::TypeId context) {
        // Never provides no literal or aggregate context of its own.
        if (context == builtin(mir::Builtin::Never)) {
            context = {};
        }
        if (!id) {
            return builtin(mir::Builtin::Void);
        }
        auto resolved = query_context_ ? c_.metaprogramming.resolved.find(id.value)
                                       : c_.metaprogramming.resolved.end();
        sem::TypeId actual;
        if (resolved != c_.metaprogramming.resolved.end()) {
            actual = info(id).type = c_.metaprogramming[resolved->second].type;
        } else if (inferred_inputs_.contains(id.value)) {
            actual = info(id).type;
        } else if (expression_depth_ >= 256) {
            // Diagnose before entering expression_impl's large dispatch frame. The
            // error itself needs stack space, including in sanitizer builds.
            error(id, "E0204", "expression nesting exceeds the semantic limit of 256");
        } else {
            struct Depth {
                unsigned& value;
                explicit Depth(unsigned& value) : value(value) {
                    ++value;
                }
                ~Depth() {
                    --value;
                }
            } depth(expression_depth_);
            actual = expression_impl(id, context);
        }
        if (id) {
            info(id).no_completion = diverges(id);
        }
        return actual == builtin(mir::Builtin::Never) && context ? context : actual;
    };
    if (!infers_wrapper_result()) {
        return check(expected);
    }
    expected = resolved_result_type(expected);
    bool partial = result_holes(expected);
    // A bare hole gives no numeric literal context. Wrapper shapes still reach case
    // construction, including nested cases, with their already-known payload types.
    auto context =
        partial && sem_.types[expected].kind == sem::TypeKind::Parameter ? sem::TypeId{} : expected;
    auto actual = check(context);
    if (partial) {
        match_result_type(expected, actual, id);
    }
    // Contextual acceptance of a Never call must not replace its declared result
    // with a wrapper hole: lowering still needs to emit a resultless call.
    if (id && info(id).type != builtin(mir::Builtin::Never) && (partial || result_holes(actual))) {
        wrapper_result_->expressions.push_back(id);
        info(id).type = resolved_result_type(actual);
    }
    return resolved_result_type(actual);
}
}
