#include "yugo/mir.h"
#include <algorithm>

// Foreign code and raw memory may introduce untracked callees. Types exposed to either
// cannot use closed-world target sets for no-trap or no-allocation reasoning.
namespace yugo::mir {

CallTargets::CallTargets(const Module& module)
    : module_(module), exposed_(module.types.size(), 0),
      exposed_interfaces_(module.interfaces.size(), 0), nullable_(module.types.size(), 0) {
    const auto& types = module.types;
    std::vector<uint8_t> seen(types.size(), 0);
    // Raw memory: whatever a raw pointer's element holds may have been written by anyone.
    for (uint32_t t = 1; t < types.size(); ++t) {
        if (types[TypeId{t}].kind == TypeKind::Pointer) {
            expose(types.pointer(TypeId{t}).element, seen, 0);
        }
    }
    // Foreign code: what crosses a C signature or a C-visible global. Dynamic entries have no
    // body, but they are signatures of witness tables, not foreign functions.
    for (const auto& function : module.functions) {
        if ((function.external || function.exported) && !function.dynamic_interface) {
            for (const auto& parameter : function.parameters) {
                expose(parameter.type, seen, 0);
            }
            expose(function.result, seen, 0);
        }
    }
    for (const auto& global : module.globals) {
        if (global.external || global.exported) {
            expose(global.type, seen, 0);
        }
    }
    std::vector<uint8_t> taken(module.functions.size(), 0);
    auto take = [&](uint32_t function) {
        if (function && function < taken.size() && !taken[function]) {
            taken[function] = 1;
            taken_.push_back(FunctionId{function});
        }
    };
    for (const auto& function : module.functions) {
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == Op::FunctionAddress) {
                    take(in.callee.value);
                } else if (in.op == Op::Constant && in.result &&
                           in.result.value < function.locals.size()) {
                    auto type = function.locals[in.result.value].type;
                    if (types.valid(type) && types[type].kind == TypeKind::Function) {
                        nullable_[type.value] = 1;
                    }
                }
            }
        }
    }
    for (const auto& data : module.statics) {
        for (const auto& relocation : data.relocations) {
            if (relocation.kind == Relocation::Kind::Function) {
                take(relocation.target);
            }
        }
    }
    for (uint32_t f = 1; f < module.functions.size(); ++f) {
        const auto& function = module.functions[f];
        const auto& symbol = function.symbol;
        if (function.exported && !function.external &&
            (symbol == "memcpy" || symbol == "memmove" || symbol == "memset" ||
             symbol == "memcmp" || symbol == "bcmp")) {
            memory_.push_back(FunctionId{f});
        }
    }
    for (size_t w = 1; w < module.witnesses.size(); ++w) {
        const auto& witness = module.witnesses[w];
        for (uint32_t slot = 1; slot < witness.methods.size(); ++slot) {
            if (witness.methods[slot]) {
                methods_[{witness.interface.value, slot}].push_back(witness.methods[slot]);
            }
        }
    }
}

void CallTargets::expose(TypeId type, std::vector<uint8_t>& seen, unsigned depth) {
    const auto& types = module_.types;
    if (!types.valid(type) || type.value >= seen.size() || seen[type.value] || depth > 64) {
        return;
    }
    seen[type.value] = 1;
    exposed_[type.value] = 1;
    auto within = [&](TypeId element) { expose(element, seen, depth + 1); };
    switch (types[type].kind) {
    case TypeKind::Record:
    case TypeKind::Tuple:
        for (const auto& field : types.record(type).fields) {
            within(field.type);
        }
        break;
    case TypeKind::Enum:
        for (const auto& variant : types.enumeration(type).variants) {
            within(variant.payload);
        }
        break;
    case TypeKind::Array:
        within(types.array(type).element);
        break;
    case TypeKind::Pointer:
    case TypeKind::Reference:
        within(types.pointer(type).element);
        break;
    case TypeKind::Owner:
        within(types.owner(type).element);
        break;
    case TypeKind::Span:
        within(types.span(type).element);
        break;
    case TypeKind::Guard:
        within(types.guard(type).element);
        break;
    case TypeKind::ManualStorage:
        within(types.manual_storage(type).element);
        break;
    case TypeKind::Cell:
        within(types.cell(type).element);
        break;
    case TypeKind::Function: {
        // Foreign code behind a function value returns its own values, and takes ours.
        const auto& signature = types.function(type);
        for (auto parameter : signature.parameters) {
            within(parameter);
        }
        within(signature.result);
        break;
    }
    case TypeKind::Dynamic:
        expose_interface(types.dynamic(type).interface, 0);
        break;
    default:
        break;
    }
}

void CallTargets::expose_interface(InterfaceId interface, unsigned depth) {
    if (!interface || interface.value >= exposed_interfaces_.size() ||
        exposed_interfaces_[interface.value] || depth > 64) {
        return;
    }
    exposed_interfaces_[interface.value] = 1;
    for (auto ancestor : module_.interfaces[interface.value].ancestors) {
        expose_interface(ancestor, depth + 1);
    }
}

bool CallTargets::matches(TypeId type, const Function& target) const {
    const auto& signature = module_.types.function(type);
    if (target.dynamic_interface || target.gpu_entry || target.coroutine ||
        signature.unsafe != target.unsafe || signature.result != target.result ||
        signature.stdcall != target.stdcall || signature.variadic != target.variadic ||
        signature.parameters.size() != target.parameters.size() ||
        signature.borrow_contract != target.borrow_contract || signature.borrows_environment) {
        return false;
    }
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        if (signature.parameters[i] != target.parameters[i].type ||
            signature.convention(i) != target.parameters[i].convention) {
            return false;
        }
    }
    return true;
}

const std::vector<FunctionId>* CallTargets::of(const Function& function,
                                               const Instruction& in) const {
    static const std::vector<FunctionId> none;
    const auto& types = module_.types;
    if ((in.op != Op::IndirectCall && in.op != Op::DynamicCall && in.op != Op::CallableConsume) ||
        in.operands.empty() || in.operands[0].value >= function.locals.size()) {
        return nullptr;
    }
    auto type = function.locals[in.operands[0].value].type;
    if (!types.valid(type)) {
        return nullptr;
    }
    if (in.op == Op::IndirectCall) {
        if (types[type].kind != TypeKind::Function || exposed_[type.value]) {
            return nullptr;
        }
        auto [entry, added] = values_.try_emplace(type.value);
        if (added) {
            for (auto candidate : taken_) {
                if (matches(type, module_.functions[candidate.value])) {
                    entry->second.push_back(candidate);
                }
            }
        }
        return &entry->second;
    }
    auto dynamic = types[type].kind == TypeKind::Dynamic ? type : types.dynamic_payload(type);
    if (!dynamic || !in.callee || in.callee.value >= module_.functions.size()) {
        return nullptr;
    }
    auto interface = types.dynamic(dynamic).interface;
    if (!interface || interface.value >= exposed_interfaces_.size() ||
        exposed_interfaces_[interface.value]) {
        return nullptr;
    }
    auto slot = module_.functions[in.callee.value].dynamic_slot.value;
    auto found = methods_.find({interface.value, slot});
    return found == methods_.end() ? &none : &found->second;
}

bool CallTargets::nullable(TypeId type) const {
    return type.value < nullable_.size() && nullable_[type.value];
}
} // namespace yugo::mir
