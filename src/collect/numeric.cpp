#include "collect.h"
#include "yugo/cfg/scalar.h"
#include <algorithm>
#include <array>

namespace yugo::detail {
namespace {
constexpr std::array numeric_protocol_names{"core.Numeric", "core.Integer", "core.SignedInteger",
                                            "core.UnsignedInteger", "core.Floating"};
constexpr std::array marker_protocol_names{"core.VectorElement", "core.Real"};
}

bool Collector::closed_marker(sem::ProtocolId protocol) {
    const auto& closure = sem_.protocols[protocol.value].closure;
    for (auto spelling : marker_protocol_names) {
        auto found = protocol_names_.find(spelling);
        if (found != protocol_names_.end() &&
            (found->second == protocol ||
             std::find(closure.begin(), closure.end(), found->second) != closure.end())) {
            return true;
        }
    }
    return false;
}

bool Collector::closed_numeric(sem::ProtocolId protocol) {
    const auto& closure = sem_.protocols[protocol.value].closure;
    for (auto spelling : numeric_protocol_names) {
        auto found = protocol_names_.find(spelling);
        if (found == protocol_names_.end()) {
            continue;
        }
        if (found->second == protocol ||
            std::find(closure.begin(), closure.end(), found->second) != closure.end()) {
            return true;
        }
    }
    return false;
}

Collector::NumericFamily Collector::numeric_family(sem::TypeId type) {
    NumericFamily family;
    if (!type || sem_.types[type].kind != sem::TypeKind::Parameter) {
        return family;
    }
    auto bound = [&](const char* spelling) {
        auto found = protocol_names_.find(spelling);
        return found != protocol_names_.end() && sem_.types.conforms(type, found->second);
    };
    if (bound("core.Floating")) {
        family.floats = true;
    } else if (bound("core.SignedInteger")) {
        family.integers = true;
        family.sign = 1;
    } else if (bound("core.UnsignedInteger")) {
        family.integers = true;
        family.sign = -1;
    } else if (bound("core.Integer")) {
        family.integers = true;
    } else if (bound("core.Numeric")) {
        family.integers = family.floats = true;
    }
    return family;
}

bool Collector::local_parameter(sem::TypeId type) const {
    if (!type || sem_.types[type].kind != sem::TypeKind::Parameter) {
        return false;
    }
    auto id = std::get<sem::ParameterId>(sem_.types[type].data);
    if (std::find(generic_context_.begin(), generic_context_.end(), id) != generic_context_.end()) {
        return true;
    }
    auto base = sem_.types.parameter(id).projection_base;
    return base && base != type && local_parameter(base);
}

bool Collector::numeric_cast_allowed(sem::TypeId from, sem::TypeId to) {
    auto classify = [&](sem::TypeId type) -> NumericFamily {
        if (sem_.types.integer(type)) {
            return {true, false, 0};
        }
        if (sem_.types.floating(type)) {
            return {false, true, 0};
        }
        return numeric_family(type);
    };
    auto source = classify(from), target = classify(to);
    bool character_from = from == builtin(mir::Builtin::Char);
    bool character_to = to == builtin(mir::Builtin::Char);
    if (character_from || character_to) {
        auto other = character_from ? target : source;
        return (character_from && character_to) || (other.integers && !other.floats);
    }
    return source.any() && target.any();
}

sem::TypeId Collector::generic_integer_literal(NodeId id, sem::TypeId expected,
                                               NumericFamily family, bool negative) {
    bool valid;
    uint64_t value = magnitude(id, valid);
    info(id).type = expected;
    info(id).integer = negative ? uint64_t{0} - value : value;
    info(id).floating = negative ? -static_cast<double>(value) : static_cast<double>(value);
    info(id).constant = true;
    if (!valid) {
        return expected;
    }
    const auto name = type_name(expected);
    if (family.integers) {
        uint64_t limit = negative          ? uint64_t{1} << 63
                         : family.sign > 0 ? (uint64_t{1} << 63) - 1
                                           : UINT64_MAX;
        if ((negative && family.sign < 0) || value > limit) {
            error(id, "E0204",
                  "integer literal is outside the range of every type satisfying '" + name + "'");
            return expected;
        }
    } else if (static_cast<double>(value) > 9007199254740992.0 &&
               static_cast<uint64_t>(static_cast<double>(value)) != value) {
        error(id, "E0204",
              "integer literal is not exactly representable by any type satisfying '" + name + "'");
        return expected;
    }
    bool universal;
    if (!family.integers) {
        universal = value <= 256; // bf16 holds every integer up to 2^8
    } else if (family.floats || family.sign == 0) {
        universal = !negative && value <= 127;
    } else if (family.sign > 0) {
        universal = value <= (negative ? 128u : 127u);
    } else {
        universal = !negative && value <= 255;
    }
    if (!universal) {
        record_generic_literal({id, expected, value, negative});
    }
    return expected;
}

// An integer literal typed by a floating type must convert exactly.
sem::TypeId Collector::floating_integer_literal(NodeId id, sem::TypeId expected, bool negative) {
    bool valid;
    uint64_t value = magnitude(id, valid);
    double converted = negative ? -static_cast<double>(value) : static_cast<double>(value);
    auto format = cfg::float_format_of(sem_.types, expected);
    info(id).type = expected;
    info(id).integer = negative ? uint64_t{0} - value : value;
    info(id).floating = cfg::narrow_float(format)
                            ? cfg::round_integer_to_format(value, negative, format)
                        : format == cfg::FloatFormat::Binary32 ? static_cast<float>(converted)
                                                               : converted;
    info(id).constant = true;
    if (valid) {
        if (!cfg::integer_exact_in_format(value, format)) {
            error(id, "E0204",
                  "integer literal is not exactly representable as '" + type_name(expected) +
                      "'; write a floating literal to round explicitly");
        }
    }
    return expected;
}

void Collector::declare_numeric_conformances() {
    struct Member {
        mir::Builtin type;
        bool integer, is_signed;
    };
    constexpr std::array members{
        Member{mir::Builtin::I8, true, true},    Member{mir::Builtin::I16, true, true},
        Member{mir::Builtin::I32, true, true},   Member{mir::Builtin::I64, true, true},
        Member{mir::Builtin::U8, true, false},   Member{mir::Builtin::U16, true, false},
        Member{mir::Builtin::U32, true, false},  Member{mir::Builtin::U64, true, false},
        Member{mir::Builtin::F32, false, false}, Member{mir::Builtin::F64, false, false},
        Member{mir::Builtin::F16, false, false}, Member{mir::Builtin::BF16, false, false}};
    for (auto spelling : {"core.Integer", "core.SignedInteger", "core.UnsignedInteger"}) {
        if (auto found = protocol_names_.find(spelling); found != protocol_names_.end()) {
            sem_.types.integer_protocols.push_back(found->second);
        }
    }
    if (auto found = protocol_names_.find("core.Floating"); found != protocol_names_.end()) {
        sem_.types.floating_protocols.push_back(found->second);
    }
    if (auto found = protocol_names_.find("core.VectorElement"); found != protocol_names_.end()) {
        sem_.types[sem::builtin(mir::Builtin::Bool)].protocols.push_back(found->second);
    }
    for (auto member : members) {
        const char* leaf = !member.integer    ? "core.Floating"
                           : member.is_signed ? "core.SignedInteger"
                                              : "core.UnsignedInteger";
        for (auto spelling : {"core.Numeric", member.integer ? "core.Integer" : "", leaf}) {
            if (auto found = protocol_names_.find(spelling); found != protocol_names_.end()) {
                auto& protocols = sem_.types[sem::builtin(member.type)].protocols;
                if (std::find(protocols.begin(), protocols.end(), found->second) ==
                    protocols.end()) {
                    protocols.push_back(found->second);
                }
            }
        }
    }
}

void Collector::bind_numeric_conformances() {
    struct Witness {
        mir::Builtin type;
        const char* suffix;
        const char* protocol;
    };
    constexpr std::array witnesses{Witness{mir::Builtin::I8, "i8", "core.Integer"},
                                   Witness{mir::Builtin::I16, "i16", "core.Integer"},
                                   Witness{mir::Builtin::I32, "i32", "core.Integer"},
                                   Witness{mir::Builtin::I64, "int", "core.Integer"},
                                   Witness{mir::Builtin::U8, "u8", "core.Integer"},
                                   Witness{mir::Builtin::U16, "u16", "core.Integer"},
                                   Witness{mir::Builtin::U32, "u32", "core.Integer"},
                                   Witness{mir::Builtin::U64, "uint", "core.Integer"},
                                   Witness{mir::Builtin::F32, "f32", "core.Floating"},
                                   Witness{mir::Builtin::F64, "f64", "core.Floating"},
                                   Witness{mir::Builtin::F16, "f16", "core.Floating"},
                                   Witness{mir::Builtin::BF16, "bf16", "core.Floating"}};
    for (auto witness : witnesses) {
        auto found = protocol_names_.find(witness.protocol);
        if (found == protocol_names_.end()) {
            continue;
        }
        const auto& protocol = sem_.protocols[found->second.value];
        auto type = sem::builtin(witness.type);
        for (auto requirement : protocol.inherited_requirements) {
            if (sem_.conformances[type.value].contains(requirement.value)) {
                continue;
            }
            const auto method = name(sem_.functions[requirement.value].name);
            auto implementation = sem_.names.find("core.numeric_" + method + "_" + witness.suffix);
            if (implementation == sem_.names.end() ||
                !sem_.functions[implementation->second.value].generics.empty() ||
                !same_requirement(requirement, implementation->second, type, true)) {
                error(protocol.syntax, "E0251",
                      "missing or incompatible standard numeric implementation for '" +
                          type_name(type) + "." + method + "'");
                continue;
            }
            sem_.conformances[type.value][requirement.value] = implementation->second;
            sem_.functions[implementation->second.value].builtin_witness = true;
        }
    }
}

void Collector::record_generic_literal(sem::GenericLiteral literal) {
    if (checking_constant_member_ && !function_) {
        constant_members_.at(checking_constant_member_.value).literals.push_back(literal);
    } else {
        sem_.generic_literals[function_.value].push_back(literal);
    }
}

void Collector::check_instance_literals(sem::FunctionId function,
                                        const sem::Substitution& substitutions,
                                        const std::vector<SourceSpan>& requested) {
    auto found = sem_.generic_literals.find(function.value);
    if (found == sem_.generic_literals.end()) {
        return;
    }
    check_literals(found->second, substitutions, requested);
}

void Collector::check_literals(std::span<const sem::GenericLiteral> literals,
                               const sem::Substitution& substitutions,
                               const std::vector<SourceSpan>& requested) {
    for (const auto& literal : literals) {
        auto concrete = sem_.types.substitute(literal.type, substitutions);
        if (!concrete || sem_.types.symbolic(concrete) ||
            !checked_literals_.insert({literal.node.value, concrete.value}).second) {
            continue;
        }
        bool fits = true;
        if (literal.floating) {
            double value;
            if (!cfg::parse_float_literal(c_.sources.text(node(literal.node).span),
                                          cfg::float_format_of(sem_.types, concrete), value)) {
                Diagnostic diagnostic{Severity::Error,
                                      "E0204",
                                      "floating-point literal is outside the range of '" +
                                          type_name(concrete) + "' when '" +
                                          type_name(literal.type) + "' is '" + type_name(concrete) +
                                          "': it rounds to infinity",
                                      node(literal.node).span,
                                      {},
                                      {"use a value every conforming type represents"},
                                      {}};
                for (size_t i = 0; i < requested.size() && i < 8; ++i) {
                    diagnostic.labels.push_back({requested[i], "requested by this instantiation"});
                }
                c_.diagnostics.emit(std::move(diagnostic));
            }
            continue;
        }
        if (sem_.types.integer(concrete)) {
            auto scalar = sem_.types.numeric(concrete);
            uint64_t maximum =
                scalar.is_signed
                    ? (uint64_t{1} << (scalar.bits - 1)) - (literal.negative ? 0 : 1)
                    : (scalar.bits == 64 ? UINT64_MAX : (uint64_t{1} << scalar.bits) - 1);
            fits = literal.magnitude <= maximum && !(literal.negative && !scalar.is_signed);
        } else if (sem_.types.floating(concrete)) {
            fits = cfg::integer_exact_in_format(literal.magnitude,
                                                cfg::float_format_of(sem_.types, concrete));
        }
        if (fits) {
            continue;
        }
        Diagnostic diagnostic{Severity::Error,
                              "E0204",
                              "integer literal is outside the range of '" + type_name(concrete) +
                                  "' when '" + type_name(literal.type) + "' is '" +
                                  type_name(concrete) + "'",
                              node(literal.node).span,
                              {},
                              {"use a value every conforming type represents, or convert "
                               "explicitly with '" +
                               type_name(literal.type) + "(value)'"},
                              {}};
        for (size_t i = 0; i < requested.size() && i < 8; ++i) {
            diagnostic.labels.push_back({requested[i], "requested by this instantiation"});
        }
        c_.diagnostics.emit(std::move(diagnostic));
    }
}
}
