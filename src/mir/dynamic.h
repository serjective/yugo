#ifndef YUGO_MIR_DYNAMIC_INTERNAL_H
#define YUGO_MIR_DYNAMIC_INTERNAL_H
#include "yugo/cfg/scoped.h"
#include "yugo/mir.h"
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace yugo::mir {
template <class Reject> bool verify_dynamic(const Module& module, Reject reject) {
    const auto& types = module.types;
    auto fail = [&](std::string message) {
        reject({}, std::move(message));
        return false;
    };
    if (module.interfaces.empty() || module.witnesses.empty() || module.interfaces[0].type ||
        module.witnesses[0].interface) {
        return fail("dynamic tables require canonical empty sentinel entries");
    }
    size_t work = module.interfaces.size() + module.witnesses.size();
    if (work > 65536) {
        return fail("dynamic metadata exceeds 65536 entries");
    }
    // Index names once. Dense inheritance must not introduce a quadratic search
    // through methods for every ancestor edge. Bound repeated signature work too.
    std::vector<std::unordered_map<std::string, size_t>> slots(module.interfaces.size());
    std::vector<std::unordered_map<std::string, TypeId>> bindings(module.interfaces.size());
    size_t comparisons = 0;
    auto signature = [&](const Function& requirement, const Function& target,
                         bool adapt_mode = false) {
        comparisons += 1 + target.parameters.size();
        if (comparisons > 1048576) {
            return false;
        }
        if (requirement.result != target.result || requirement.unsafe != target.unsafe ||
            !target.borrow_contract.satisfies(requirement.borrow_contract) ||
            requirement.parameters.size() != target.parameters.size() ||
            target.parameters.empty()) {
            return false;
        }
        for (size_t i = 0; i < target.parameters.size(); ++i) {
            const auto& a = requirement.parameters[i];
            const auto& b = target.parameters[i];
            if ((i && a.type != b.type) || ((i || !adapt_mode) && a.convention != b.convention) ||
                a.label != b.label) {
                return false;
            }
        }
        return true;
    };
    for (uint32_t i = 1; i < module.interfaces.size(); ++i) {
        const auto& interface = module.interfaces[i];
        if (!types.valid(interface.type) || types[interface.type].kind != TypeKind::Dynamic ||
            types.dynamic(interface.type).interface != InterfaceId{i} ||
            interface.methods.empty() || interface.methods[0]) {
            return fail("invalid dynamic interface identity or method sentinel");
        }
        if (interface.call_mode < cfg::CallMode::None ||
            interface.call_mode > cfg::CallMode::Consuming ||
            (interface.scoped_views && interface.call_mode != cfg::CallMode::None) ||
            (interface.call_mode != cfg::CallMode::None &&
             (interface.methods.size() != 2 || !interface.bindings.empty()))) {
            return fail("invalid callable interface mode or shape");
        }
        auto capabilities = types.dynamic(interface.type);
        if (capabilities.bitwise_copyable && !capabilities.copyable) {
            return fail("dynamic BitwiseCopyable must imply Copyable");
        }
        work += interface.methods.size() + interface.ancestors.size() + interface.bindings.size();
        if (work > 65536) {
            return fail("dynamic metadata exceeds 65536 entries");
        }
        std::unordered_set<std::string> names;
        for (const auto& [name, type] : interface.bindings) {
            if (name.empty() || !names.insert(name).second || !types.valid(type) ||
                type == builtin(Builtin::Void) || !types.sized(type) || types.scoped(type)) {
                return fail("invalid dynamic associated binding");
            }
            bindings[i].emplace(name, type);
        }
        names.clear();
        for (uint32_t slot = 1; slot < interface.methods.size(); ++slot) {
            auto id = interface.methods[slot];
            if (!id || id.value >= module.functions.size()) {
                return fail("dynamic interface contains an invalid method signature");
            }
            const auto& method = module.functions[id.value];
            bool receiver = !method.parameters.empty();
            if (receiver && interface.call_mode == cfg::CallMode::Consuming) {
                auto type = method.parameters[0].type;
                receiver = types.valid(type) && types[type].kind == TypeKind::Owner &&
                           types.owner(type).kind == OwnerKind::Unique &&
                           types.owner(type).element == interface.type &&
                           method.parameters[0].convention == Convention::Owned &&
                           !method.borrow_contract.contains(0);
            } else if (receiver) {
                receiver =
                    method.parameters[0].type == interface.type &&
                    method.parameters[0].convention != Convention::Owned &&
                    (interface.call_mode == cfg::CallMode::None ||
                     method.parameters[0].convention == cfg::call_convention(interface.call_mode));
            }
            if (interface.scoped_views && receiver) {
                receiver = method.parameters[0].convention == Convention::Borrowing &&
                           cfg::readonly_view_shape(types, method.result);
            }
            if (method.dynamic_interface != InterfaceId{i} ||
                method.dynamic_slot != MethodSlot{slot} || method.dynamic_name.empty() ||
                !names.insert(method.dynamic_name).second || !method.external || method.exported ||
                !method.blocks.empty() || method.locals.size() != 1 || !receiver) {
                return fail("dynamic method signature metadata is not canonical");
            }
            slots[i].emplace(method.dynamic_name, slot);
        }
        std::unordered_set<uint32_t> ancestors;
        for (auto ancestor : interface.ancestors) {
            if (!ancestor || ancestor.value >= module.interfaces.size() || ancestor.value == i ||
                !ancestors.insert(ancestor.value).second) {
                return fail("invalid or duplicate dynamic ancestor");
            }
        }
    }
    for (uint32_t i = 1; i < module.functions.size(); ++i) {
        const auto& function = module.functions[i];
        if (!function.dynamic_interface) {
            if (function.dynamic_slot || !function.dynamic_name.empty()) {
                return fail("ordinary function contains dynamic method metadata");
            }
            continue;
        }
        auto interface = function.dynamic_interface;
        if (interface.value >= module.interfaces.size() || !function.dynamic_slot ||
            function.dynamic_slot.value >= module.interfaces[interface.value].methods.size() ||
            module.interfaces[interface.value].methods[function.dynamic_slot.value] !=
                FunctionId{i}) {
            return fail("dynamic signature is missing from its interface");
        }
    }
    std::vector<uint8_t> state(module.interfaces.size());
    std::vector<unsigned> heights(module.interfaces.size());
    std::function<bool(InterfaceId, unsigned)> visit = [&](InterfaceId id, unsigned depth) {
        if (depth > 256 || state[id.value] == 1) {
            return false;
        }
        if (state[id.value] == 2) {
            return depth + heights[id.value] <= 256;
        }
        state[id.value] = 1;
        const auto& child = module.interfaces[id.value];
        const auto child_capabilities = types.dynamic(child.type);
        for (auto ancestor : child.ancestors) {
            if (!visit(ancestor, depth + 1)) {
                return false;
            }
            heights[id.value] = std::max(heights[id.value], 1 + heights[ancestor.value]);
            const auto& parent = module.interfaces[ancestor.value];
            const auto capabilities = types.dynamic(parent.type);
            bool callable = child.call_mode != cfg::CallMode::None;
            if (callable != (parent.call_mode != cfg::CallMode::None) ||
                (callable && child.call_mode > parent.call_mode) ||
                child.scoped_views != parent.scoped_views) {
                return false;
            }
            if ((capabilities.send && !child_capabilities.send) ||
                (capabilities.sync && !child_capabilities.sync) ||
                (capabilities.copyable && !child_capabilities.copyable) ||
                (capabilities.bitwise_copyable && !child_capabilities.bitwise_copyable)) {
                return false;
            }
            for (const auto& [name, type] : parent.bindings) {
                if (++comparisons > 1048576) {
                    return false;
                }
                auto found = bindings[id.value].find(name);
                if (found == bindings[id.value].end() || found->second != type) {
                    return false;
                }
            }
            for (size_t slot = 1; slot < parent.methods.size(); ++slot) {
                const auto& method = module.functions[parent.methods[slot].value];
                auto found = slots[id.value].find(method.dynamic_name);
                if (found == slots[id.value].end() ||
                    !signature(method, module.functions[child.methods[found->second].value],
                               callable)) {
                    return false;
                }
            }
        }
        state[id.value] = 2;
        return true;
    };
    for (uint32_t i = 1; i < module.interfaces.size(); ++i) {
        if (!visit(InterfaceId{i}, 0)) {
            return fail("dynamic ancestors cycle, exceed verification work/depth limits, "
                        "or strengthen the interface contract");
        }
    }
    for (uint32_t i = 1; i < module.witnesses.size(); ++i) {
        const auto& witness = module.witnesses[i];
        if (!witness.interface || witness.interface.value >= module.interfaces.size() ||
            !types.valid(witness.concrete) || witness.concrete == builtin(Builtin::Void) ||
            !types.sized(witness.concrete)) {
            return fail("witness requires a valid interface and concrete owned payload");
        }
        const auto& interface = module.interfaces[witness.interface.value];
        const auto capabilities = types.dynamic(interface.type);
        if (types.scoped(witness.concrete)) {
            bool closure = cfg::closure_environment(types, witness.concrete);
            bool callable = closure && interface.call_mode != cfg::CallMode::None &&
                            interface.call_mode != cfg::CallMode::Consuming;
            bool scoped = interface.scoped_views &&
                          (closure || (cfg::descriptor_shape(types, witness.concrete) &&
                                       cfg::readonly_view_shape(types, witness.concrete)));
            if (!callable && !scoped) {
                return fail("scoped witnesses require a readonly opted-in protocol or "
                            "a repeatable closure interface");
            }
        }
        if ((capabilities.send && !types.sendable(witness.concrete)) ||
            (capabilities.sync && !types.shareable(witness.concrete)) ||
            (capabilities.copyable && !types.copyable(witness.concrete)) ||
            (capabilities.bitwise_copyable && !types.bitwise_copyable(witness.concrete)) ||
            witness.methods.size() != interface.methods.size() || witness.methods[0] ||
            witness.ancestors.size() != interface.ancestors.size()) {
            return fail("witness capabilities or table shape do not match its interface");
        }
        work += witness.methods.size() + witness.ancestors.size();
        if (work > 65536) {
            return fail("dynamic metadata exceeds 65536 entries");
        }
        for (size_t slot = 1; slot < witness.methods.size(); ++slot) {
            auto target = witness.methods[slot];
            if (!target || target.value >= module.functions.size()) {
                return fail("witness method target is invalid");
            }
            const auto& concrete = module.functions[target.value];
            const auto& method = module.functions[interface.methods[slot].value];
            bool receiver = !concrete.parameters.empty();
            if (receiver && interface.call_mode == cfg::CallMode::Consuming) {
                auto type = concrete.parameters[0].type;
                receiver = types.valid(type) && types[type].kind == TypeKind::Owner &&
                           types.owner(type).kind == OwnerKind::Unique &&
                           types.owner(type).element == witness.concrete;
            } else if (receiver) {
                receiver = concrete.parameters[0].type == witness.concrete;
            }
            if (concrete.dynamic_interface || concrete.external || !signature(method, concrete) ||
                !receiver) {
                return fail("witness target differs from its receiver or method contract");
            }
        }
        for (size_t a = 0; a < witness.ancestors.size(); ++a) {
            auto id = witness.ancestors[a];
            if (!id && types.scoped(witness.concrete) &&
                module.interfaces[interface.ancestors[a].value].call_mode ==
                    cfg::CallMode::Consuming) {
                continue;
            }
            if (!id || id.value >= module.witnesses.size() ||
                module.witnesses[id.value].interface != interface.ancestors[a] ||
                module.witnesses[id.value].concrete != witness.concrete) {
                return fail("witness ancestor changes the payload or interface identity");
            }
            const auto& parent = module.witnesses[id.value];
            const auto& parent_interface = module.interfaces[parent.interface.value];
            if (parent.methods.size() != parent_interface.methods.size()) {
                return fail("ancestor witness has an invalid method table shape");
            }
            for (size_t slot = 1; slot < parent.methods.size(); ++slot) {
                if (++comparisons > 1048576) {
                    return fail("dynamic verification exceeds 1048576 signature work steps");
                }
                const auto& method = module.functions[parent_interface.methods[slot].value];
                auto own = slots[witness.interface.value].at(method.dynamic_name);
                if (parent.methods[slot] != witness.methods[own] &&
                    (interface.call_mode == cfg::CallMode::None ||
                     interface.call_mode == parent_interface.call_mode)) {
                    return fail("ancestor witness changes a concrete method implementation");
                }
            }
        }
    }
    return true;
}
}
#endif
