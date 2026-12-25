#include "identities.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <stdexcept>
#include <variant>

namespace yugo::detail {
namespace {
template <class... Cases> struct Overloaded : Cases... {
    using Cases::operator()...;
};
template <class... Cases> Overloaded(Cases...) -> Overloaded<Cases...>;
std::string flag(bool value) {
    return value ? "1" : "0";
}
} // namespace
const std::string& TypeIdentities::of(sem::TypeId type, unsigned depth) {
    if (auto found = memo_.find(type.value); found != memo_.end()) {
        return found->second;
    }
    if (depth > 4096) {
        throw std::length_error("type identity exceeds the nesting limit (4096)");
    }
    auto identity = sha256_hex(describe(type, depth)).substr(0, 32);
    return memo_.emplace(type.value, std::move(identity)).first->second;
}
std::string TypeIdentities::argument(const sem::Argument& argument, unsigned depth) {
    if (argument.type) {
        return of(argument.type, depth);
    }
    const auto& types = c_.semantics.types;
    // A symbolic size only names a declaration's own parameter; concrete instances have none.
    return argument.size.parameter ? "p" + types.parameter(argument.size.parameter).display_name
                                   : "n" + std::to_string(argument.size.value);
}
// Every field that distinguishes two types in Types' interning keys appears here; fields
// derived from those (display names, layouts, capabilities of nominal types) do not.
std::string TypeIdentities::describe(sem::TypeId id, unsigned depth) {
    const auto& types = c_.semantics.types;
    if (!types.valid(id)) {
        return "none";
    }
    const auto& type = types[id];
    auto child = [&](sem::TypeId inner) { return inner ? of(inner, depth + 1) : std::string("-"); };
    std::string text = "k" + std::to_string(static_cast<int>(type.kind)) + ":";
    if (auto result = types.opaque_id(id)) {
        text += "opaque(" + types.opaque(result).symbol;
        for (const auto& argument : type.arguments) {
            text += "," + this->argument(argument, depth + 1);
        }
        return text + ")";
    }
    if (type.definition && !type.arguments.empty()) {
        text += "apply(" + child(type.definition);
        for (const auto& argument : type.arguments) {
            text += "," + this->argument(argument, depth + 1);
        }
        return text + ")";
    }
    auto nominal = [&] { return "nominal(" + type.name + ")"; };
    text += std::visit(
        Overloaded{
            [&](std::monostate) { return nominal(); },
            [&](const mir::ScalarType& scalar) {
                return "scalar(" + type.name + "," + std::to_string(scalar.bits) + "," +
                       flag(scalar.is_signed) + "," + std::to_string(scalar.precision) + ")";
            },
            [&](const sem::RecordType& record) {
                if (type.kind != sem::TypeKind::Tuple) {
                    return nominal();
                }
                std::string tuple = "tuple(";
                for (const auto& field : record.fields) {
                    tuple += child(field.type) + ",";
                }
                return tuple + ")";
            },
            [&](const sem::EnumType& enumeration) {
                if (enumeration.family == mir::EnumFamily::User) {
                    return nominal();
                }
                std::string built =
                    "family" + std::to_string(static_cast<int>(enumeration.family)) + "(";
                for (const auto& variant : enumeration.variants) {
                    built += child(variant.payload) + ",";
                }
                return built + ")";
            },
            [&](const sem::ArrayType& array) {
                return "array(" + child(array.element) + "," +
                       argument(sem::Argument{{}, array.count}, depth + 1) + ")";
            },
            [&](const sem::PointerType& pointer) {
                return "pointer(" + child(pointer.element) + "," + flag(pointer.writable) + "," +
                       flag(pointer.volatile_access) + ")";
            },
            [&](sem::ParameterId parameter) {
                return "parameter(" + types.parameter(parameter).display_name + ")";
            },
            [&](const sem::FunctionType& signature) {
                std::string function = "function(" + flag(signature.unsafe) + "," +
                                       flag(signature.variadic) +
                                       (signature.stdcall ? ",stdcall;" : ";");
                for (size_t i = 0; i < signature.parameters.size(); ++i) {
                    function += child(signature.parameters[i]) + ":" +
                                std::to_string(static_cast<int>(signature.convention(i))) + ",";
                }
                function += "->" + child(signature.result) + ";" +
                            flag(signature.borrows_environment) + ";" +
                            std::to_string(signature.evidence) + ";" + child(signature.row) + ";";
                for (const auto& input : signature.borrow_contract.sources) {
                    function += "s" + std::to_string(input.input) + input.suffix() + ",";
                }
                function += ";" + signature.borrow_contract.describe(
                                      [](uint32_t input) { return std::to_string(input); });
                return function + ")";
            },
            [&](const sem::OwnerType& owner) {
                return "owner(" + std::to_string(static_cast<int>(owner.kind)) + "," +
                       child(owner.element) + ")";
            },
            [&](const sem::SpanType& span) {
                return "span(" + child(span.element) + "," + flag(span.writable) + ")";
            },
            [&](const sem::GuardType& guard) {
                return "guard(" + std::to_string(static_cast<int>(guard.kind)) + "," +
                       child(guard.element) + ")";
            },
            [&](const sem::ManualStorageType& storage) {
                return "manual(" + child(storage.element) + "," + flag(storage.initialized) + ")";
            },
            [&](const sem::DynamicType& dynamic) {
                std::string any = "dynamic(" + dynamic.protocol_name + "," + flag(dynamic.send) +
                                  flag(dynamic.sync) + "," +
                                  std::to_string(static_cast<int>(dynamic.call_mode)) + "," +
                                  child(dynamic.callable_signature) + ";";
                // The table sorts bindings by Atom, a traversal number: sort by spelling here.
                std::vector<std::string> bindings;
                for (auto [member, bound] : dynamic.bindings) {
                    bindings.push_back(std::string(c_.atoms.get(member)) + "=" + child(bound));
                }
                std::sort(bindings.begin(), bindings.end());
                for (const auto& binding : bindings) {
                    any += binding + ",";
                }
                return any + ")";
            },
            [&](const sem::CellType& cell) {
                return "cell(" + child(cell.element) + "," + flag(cell.atomic) + ")";
            },
            [&](const sem::EffectSetType& set) {
                std::string effects = "effects(";
                for (size_t i = 0; i < set.handlers.size(); ++i) {
                    effects += child(set.handlers[i]) + ":" +
                               std::to_string(static_cast<int>(set.conventions[i])) + ",";
                }
                return effects + ";" + child(set.row) + ")";
            }},
        type.data);
    return text;
}
} // namespace yugo::detail
