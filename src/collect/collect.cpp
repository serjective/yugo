#include "collect.h"
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <unordered_set>

namespace yugo::detail {
void Collector::error(NodeId id, std::string code, std::string message) {
    c_.diagnostics.error(std::move(code), node(id).span, std::move(message));
}
void Collector::value_mismatch(NodeId id, sem::TypeId expected, sem::TypeId actual) {
    auto want = resolved_result_type(expected);
    auto have = resolved_result_type(actual);
    // Erasing an extent in a value position cannot change the count of an existing span.
    if (want && have && want != have && sem_.types[want].kind == sem::TypeKind::Span &&
        sem_.types[have].kind == sem::TypeKind::Span) {
        auto plain = sem_.types.span(want), branded = sem_.types.span(have);
        if (!plain.brand && branded.brand && plain.element == branded.element &&
            plain.writable == branded.writable) {
            return;
        }
    }
    mismatch(id, expected, actual);
}
void Collector::mismatch(NodeId id, sem::TypeId expected, sem::TypeId actual) {
    expected = resolved_result_type(expected);
    actual = resolved_result_type(actual);
    if (expected && actual && expected != actual && actual != builtin(mir::Builtin::Never)) {
        if (marker_mismatch(id, expected, actual, {})) {
            return;
        }
        if (sem_.types.invalid_sizes() && (!sem_.types.invalid_size(expected).empty() ||
                                           !sem_.types.invalid_size(actual).empty())) {
            return;
        }
        auto extent_of =
            [&](sem::TypeId type) -> std::optional<std::pair<sem::TypeId, sem::TypeId>> {
            if (sem_.types[type].kind == sem::TypeKind::Span) {
                auto span = sem_.types.span(type);
                return std::pair{sem_.types.span(span.element, span.writable), span.brand};
            }
            if (auto brand = index_brand(type)) {
                return std::pair{sem_.types[type].definition, brand};
            }
            return std::nullopt;
        };
        auto want = extent_of(expected), have = extent_of(actual);
        if (want && have && want->first == have->first && want->second != have->second) {
            std::vector<std::string> notes;
            auto extent = [&](sem::TypeId brand) {
                return brand ? "extent '" + sem_.types[brand].name + "'" : std::string("no extent");
            };
            notes.push_back("this value has " + extent(have->second) + "; " + extent(want->second) +
                            " is expected");
            if (!have->second && sem_.types[expected].kind == sem::TypeKind::Span) {
                notes.push_back("view the span in an extent first: 'extent n of (s) { ... }' or "
                                "'n.view(s)'");
            } else if (sem_.types[expected].kind == sem::TypeKind::Span) {
                notes.push_back("spans of different extents need not have the same count");
            }
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0293",
                 "expected '" + type_name(expected) + "', found '" + type_name(actual) + "'",
                 node(id).span,
                 {},
                 std::move(notes),
                 {}});
            return;
        }
        std::vector<std::string> notes;
        if (expected == sem::builtin(mir::Builtin::Char) ||
            actual == sem::builtin(mir::Builtin::Char)) {
            notes.push_back("use a single-quoted character literal or an explicit Char/integer "
                            "conversion; core.char_from_u32 provides fallible construction");
        }
        if ((sem_.types.integer(expected) || sem_.types.floating(expected)) &&
            (sem_.types.integer(actual) || sem_.types.floating(actual))) {
            notes.push_back("numeric conversions must be explicit");
        }
        bool effects = false;
        if (sem_.types[expected].kind == sem::TypeKind::Function &&
            sem_.types[actual].kind == sem::TypeKind::Function) {
            auto want = sem_.types.function(expected), have = sem_.types.function(actual);
            auto strip = [](sem::FunctionType signature) {
                signature.parameters.resize(signature.parameters.size() - signature.evidence);
                if (!signature.conventions.empty()) {
                    signature.conventions.resize(signature.parameters.size());
                }
                signature.evidence = 0;
                signature.canonicalize();
                return signature;
            };
            effects = (want.evidence || have.evidence) && strip(want) == strip(have);
            if (effects) {
                notes.push_back(have.evidence > want.evidence
                                    ? "this function uses effects the expected type does not "
                                      "allow; wrap the call in a closure that provides them"
                                    : "function types must list the same effects in `uses`");
            }
        }
        c_.diagnostics.emit(
            {Severity::Error,
             effects ? "E0705" : "E0203",
             "expected '" + type_name(expected) + "', found '" + type_name(actual) + "'",
             node(id).span,
             {},
             std::move(notes),
             {}});
    }
}
bool Collector::reserved_type_name(std::string_view spelling) {
    static constexpr std::string_view names[] = {"_",
                                                 "Char",
                                                 "Never",
                                                 "Tuple",
                                                 "FixedArray",
                                                 "Optional",
                                                 "Result",
                                                 "Ref",
                                                 "MutRef",
                                                 "Local",
                                                 "UnsafePointer",
                                                 "UnsafeMutablePointer",
                                                 "CVolatilePointer",
                                                 "CVolatileMutablePointer",
                                                 "Shared",
                                                 "AtomicShared",
                                                 "AtomicWeak",
                                                 "Unique",
                                                 "Weak",
                                                 "ReadSpan",
                                                 "WriteSpan",
                                                 "Reflectable",
                                                 "ReflectMutable",
                                                 "ReflectConstructible",
                                                 "Copyable",
                                                 "Call",
                                                 "CallMut",
                                                 "CallOnce",
                                                 "Sized",
                                                 "Movable",
                                                 "BitwiseCopyable",
                                                 "ConstValue",
                                                 "Uninit",
                                                 "Manual",
                                                 "Send",
                                                 "Sync",
                                                 "Self",
                                                 "Function",
                                                 "Allocator",
                                                 "Storage",
                                                 "Arena",
                                                 "Kutu",
                                                 "Mutex",
                                                 "KutuReadGuard",
                                                 "KutuWriteGuard",
                                                 "MutexGuard",
                                                 "Thread",
                                                 "ScopedThread",
                                                 "GpuPending",
                                                 "AtomicStorage",
                                                 "UnsafeCell",
                                                 "AtomicValue",
                                                 "AtomicInteger",
                                                 "IntegerBits",
                                                 "FloatingBits",
                                                 "ZeroValid",
                                                 "AnyBitsValid",
                                                 "Thin"};
    return std::find(std::begin(names), std::end(names), spelling) != std::end(names);
}
void Collector::require_unsafe(NodeId id) {
    if (!unsafe_depth_) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0210",
             "this operation requires an unsafe context",
             node(id).span,
             {},
             {"use an unsafe block or an unsafe function to state the required contract"},
             {}});
    }
}
} // namespace yugo::detail

namespace yugo {
void collect(Compilation& compilation) {
    try {
        compilation.collect_state = std::make_shared<detail::Collector>(compilation);
        compilation.collect_state->run();
    } catch (const sem::ConstraintError& error) {
        std::vector<Label> labels;
        for (auto related : error.related) {
            labels.push_back({compilation.ast[related].span, "related type requirement"});
        }
        compilation.diagnostics.emit({Severity::Error,
                                      "E0254",
                                      error.what(),
                                      compilation.ast[error.syntax].span,
                                      std::move(labels),
                                      {"check the declared bounds and same-type relationships"},
                                      {}});
    } catch (const std::length_error& error) {
        auto origin =
            compilation.ast.declarations.empty() ? NodeId{} : compilation.ast.declarations.front();
        compilation.diagnostics.error("E0252", compilation.ast[origin].span, error.what());
    }
}
} // namespace yugo
