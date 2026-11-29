#ifndef YUGO_CFG_CAPABILITIES_H
#define YUGO_CFG_CAPABILITIES_H
#include "yugo/cfg.h"
#include <unordered_map>
#include <utility>
#include <vector>

namespace yugo::cfg {
enum class Capability { Send, Sync };
template <class TypeId> struct AssertedCapability {
    bool holds = true;
    std::vector<std::pair<TypeId, Capability>> obligations;
};
// How a capability check moved from one type to a type it holds.
enum class CapabilityEdge : uint8_t { Field, Resident, Variant, Element, Payload, Held, Asserted };
template <class TypeId> struct CapabilityStep {
    TypeId parent;
    CapabilityEdge edge = CapabilityEdge::Field;
    uint32_t index = 0;
    TypeId child;
};
// One reason a root type lacks a capability: `type` lacks `capability`, reached from the
// root through `path`. `repeated` marks a type whose own reasons were recorded earlier.
template <class TypeId> struct CapabilityFailure {
    std::vector<CapabilityStep<TypeId>> path;
    TypeId type;
    Capability capability = Capability::Send;
    bool repeated = false;
};
// Invariant: failures.size() <= limit; `omitted` counts the reasons beyond it.
template <class TypeId> struct CapabilityExplanation {
    size_t limit = 8;
    std::vector<CapabilityFailure<TypeId>> failures;
    size_t omitted = 0;
};
// A query proves a conjunction of structural requirements. An in-progress node
// provisionally satisfies a recursive edge; any failing leaf propagates to the
// root. Memoization is local to this root query, never shared after a cycle fails.
// This permits finite owner-linked graphs without blessing an unsafe leaf.
template <class Types, class TypeId, class ParameterQuery> class CapabilityQuery {
    Types& types_;
    ParameterQuery parameter_;
    enum class State { Visiting, Yes, No };
    std::unordered_map<uint64_t, State> memo_;
    // Set only by explain(): aggregates then visit every member instead of stopping at
    // the first failure, and each failing leaf is recorded with the path that reached it.
    CapabilityExplanation<TypeId>* explanation_ = nullptr;
    std::vector<CapabilityStep<TypeId>> path_;
    size_t recorded_ = 0;

    void record(TypeId id, Capability capability, bool repeated) {
        ++recorded_;
        if (explanation_->failures.size() < explanation_->limit) {
            explanation_->failures.push_back({path_, id, capability, repeated});
        } else {
            ++explanation_->omitted;
        }
    }

  public:
    CapabilityQuery(Types& types, ParameterQuery parameter)
        : types_(types), parameter_(parameter) {}
    // Answers like check() and fills `explanation` when the answer is no. The work is
    // bounded like check(): each (type, capability) pair is expanded once.
    bool explain(TypeId id, Capability capability, CapabilityExplanation<TypeId>& explanation) {
        explanation_ = &explanation;
        bool result = check(id, capability);
        explanation_ = nullptr;
        return result;
    }
    bool check(TypeId id, Capability capability, unsigned depth = 0) {
        using Kind = decltype(types_[id].kind);
        if (!types_.valid(id) || depth > 256 || memo_.size() > 131072) {
            return false;
        }
        uint64_t key = (uint64_t(id.value) << 1) | (capability == Capability::Sync);
        if (auto found = memo_.find(key); found != memo_.end()) {
            if (explanation_ && found->second == State::No) {
                record(id, capability, true);
            }
            return found->second != State::No;
        }
        memo_[key] = State::Visiting;
        const size_t recorded_before = recorded_;
        auto into = [&](CapabilityEdge edge, size_t index, TypeId child, Capability needed) {
            if (!explanation_) {
                return check(child, needed, depth + 1);
            }
            path_.push_back({id, edge, uint32_t(index), child});
            bool held = check(child, needed, depth + 1);
            path_.pop_back();
            return held;
        };
        auto compute = [&]() -> bool {
            auto kind = types_[id].kind;
            if (kind == Kind::Dynamic) {
                const auto& data = types_.dynamic(id);
                return capability == Capability::Send ? data.send : data.sync;
            }
            if constexpr (requires { Kind::Parameter; }) {
                if (kind == Kind::Parameter) {
                    return parameter_(id, capability);
                }
            }
            if (kind == Kind::Guard) {
                // A pending GPU submission names runtime work any thread may wait for or
                // poll; every other guard belongs to the thread that acquired it.
                return types_.guard(id).kind == GuardKind::GpuPending;
            }
            if (kind == Kind::Pointer || kind == Kind::Error) {
                return false;
            }
            // A view crossing to another thread shares its pointee: read-only views
            // need a Sync pointee, exclusive views transfer access and need Send.
            // Views stay scoped, so only joined (scoped) threads can carry them.
            if (kind == Kind::Reference || kind == Kind::Span) {
                bool writable = kind == Kind::Reference ? types_.pointer(id).writable
                                                        : types_.span(id).writable;
                auto element =
                    kind == Kind::Reference ? types_.pointer(id).element : types_.span(id).element;
                if (capability == Capability::Send && writable) {
                    return into(CapabilityEdge::Element, 0, element, Capability::Send);
                }
                return into(CapabilityEdge::Element, 0, element, Capability::Sync);
            }
            if (kind == Kind::ManualStorage) {
                return into(CapabilityEdge::Element, 0, types_.manual_storage(id).element,
                            capability);
            }
            if (kind == Kind::Cell) {
                // Atomic values are exchanged whole by synchronized operations, so
                // even raw pointer payloads may move between threads. Dereferencing
                // them remains unsafe. Unsafe cells follow the Mutex rule: shared
                // access can transfer the payload, so Sync requires only Send.
                auto cell = types_.cell(id);
                return cell.atomic ||
                       into(CapabilityEdge::Payload, 0, cell.element, Capability::Send);
            }
            if (kind == Kind::Owner) {
                auto owner = types_.owner(id);
                switch (owner.kind) {
                case OwnerKind::Allocator:
                case OwnerKind::Arena:
                    return true;
                // Plain handles count without atomics, so every copy stays on the thread
                // that made the first one, whatever the payload.
                case OwnerKind::Shared:
                case OwnerKind::Weak:
                    return false;
                case OwnerKind::AtomicShared:
                case OwnerKind::AtomicWeak:
                    return into(CapabilityEdge::Payload, 0, owner.element, Capability::Send) &&
                           into(CapabilityEdge::Payload, 0, owner.element, Capability::Sync);
                case OwnerKind::Kutu:
                    return capability == Capability::Send &&
                           into(CapabilityEdge::Payload, 0, owner.element, Capability::Send);
                case OwnerKind::Mutex:
                case OwnerKind::Thread:
                    return into(CapabilityEdge::Payload, 0, owner.element, Capability::Send);
                case OwnerKind::Unique:
                case OwnerKind::Storage:
                    return into(CapabilityEdge::Payload, 0, owner.element, capability);
                }
            }
            if constexpr (requires { Kind::Coroutine; }) {
                // A frame moves between threads with everything it holds across
                // suspension; internal views follow the ordinary view rules.
                if (kind == Kind::Coroutine) {
                    const auto frame = types_.coroutine(id);
                    bool holds = true;
                    size_t index = 0;
                    for (auto held : {frame.inputs, frame.resident}) {
                        for (auto type : held) {
                            if (!into(CapabilityEdge::Held, index++, type, capability)) {
                                holds = false;
                                if (!explanation_) {
                                    return false;
                                }
                            }
                        }
                    }
                    return holds;
                }
            }
            if constexpr (requires { types_.asserted_capability(id, capability); }) {
                if (kind == Kind::Record || kind == Kind::Enum) {
                    if (auto asserted = types_.asserted_capability(id, capability)) {
                        if (!asserted->holds) {
                            return false;
                        }
                        size_t index = 0;
                        for (const auto& [type, needed] : asserted->obligations) {
                            if (!into(CapabilityEdge::Asserted, index++, type, needed)) {
                                return false;
                            }
                        }
                        return true;
                    }
                }
            }
            if (kind == Kind::Record || kind == Kind::Tuple) {
                bool holds = true;
                auto fields = types_.record(id).fields;
                for (size_t index = 0; index < fields.size(); ++index) {
                    if (!into(CapabilityEdge::Field, index, fields[index].type, capability)) {
                        holds = false;
                        if (!explanation_) {
                            return false;
                        }
                    }
                }
                if constexpr (requires { types_.record(id).resident; }) {
                    auto resident = types_.record(id).resident;
                    for (size_t index = 0; index < resident.size(); ++index) {
                        if (!into(CapabilityEdge::Resident, index, resident[index], capability)) {
                            holds = false;
                            if (!explanation_) {
                                return false;
                            }
                        }
                    }
                }
                return holds;
            } else if (kind == Kind::Enum) {
                bool holds = true;
                auto variants = types_.enumeration(id).variants;
                for (size_t index = 0; index < variants.size(); ++index) {
                    if (!into(CapabilityEdge::Variant, index, variants[index].payload,
                              capability)) {
                        holds = false;
                        if (!explanation_) {
                            return false;
                        }
                    }
                }
                return holds;
            } else if (kind == Kind::Array) {
                return into(CapabilityEdge::Element, 0, types_.array(id).element, capability);
            }
            return true;
        };
        auto result = compute();
        // A failing type with no failing member below it is itself the reason.
        if (!result && explanation_ && recorded_ == recorded_before) {
            record(id, capability, false);
        }
        memo_[key] = result ? State::Yes : State::No;
        return result;
    }
};
} // namespace yugo::cfg
#endif
