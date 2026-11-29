#ifndef YUGO_COLLECT_BORROW_TYPES_H
#define YUGO_COLLECT_BORROW_TYPES_H
#include "yugo/cfg.h"
#include "yugo/cfg/borrow/budget.h"
#include "yugo/semantic.h"
#include <algorithm>
#include <deque>
#include <utility>

namespace yugo::detail {
// Semantic type queries can expand applications and mutate summaries. Parallel borrow
// checking may use only complete, settled snapshots; an unprepared query throws Unshared
// and falls back to the sequential pass. Settling must preserve lazy-query results.
class BorrowTypes {
  public:
    using TypeId = sem::TypeId;
    using Function = cfg::Function<TypeId>;
    BorrowTypes(sem::Types& types, const std::deque<Function>& functions,
                const std::vector<cfg::Global<TypeId>>& globals)
        : types_(types), functions_(functions), globals_(globals) {}
    // Shared proofs may not expand types. Check transitive readiness before sharing;
    // defer this work so sequential proofs do not pay for it.
    bool share(const std::vector<uint32_t>& functions) {
        if (!explored_) {
            settle(functions);
            explore();
        }
        auto ready = [&](TypeId id) {
            return !types_.valid(id) || (id.value < ready_.size() && ready_[id.value]);
        };
        for (auto f : functions) {
            const auto& function = functions_[f];
            if (!ready(function.result) ||
                !std::all_of(function.locals.begin(), function.locals.end(),
                             [&](const auto& local) { return ready(local.type); })) {
                return false;
            }
        }
        if (answers_.empty()) {
            answer();
        }
        shared_ = true;
        return true;
    }
    void unshare() {
        shared_ = false;
    }
    const sem::Type& operator[](TypeId id) const {
        return table()[id];
    }
    bool valid(TypeId id) const {
        return types_.valid(id);
    }
    const sem::RecordType& record(TypeId id) const {
        if (!shared_) {
            return types_.record(id);
        }
        require(id);
        return std::get<sem::RecordType>(table()[id].data);
    }
    const sem::EnumType& enumeration(TypeId id) const {
        if (!shared_) {
            return types_.enumeration(id);
        }
        require(id);
        return std::get<sem::EnumType>(table()[id].data);
    }
    bool scoped(TypeId id, unsigned depth = 0) const {
        return answer(id, depth, Scoped, [&] { return types_.scoped(id, depth); });
    }
    bool needs_drop(TypeId id, unsigned depth = 0) const {
        return answer(id, depth, NeedsDrop, [&] { return types_.needs_drop(id, depth); });
    }
    bool copyable(TypeId id, unsigned depth = 0) const {
        return answer(id, depth, Copyable, [&] { return types_.copyable(id, depth); });
    }
    // May create a type, so it is never answered while shared.
    TypeId callable(TypeId type) const {
        if (shared_) {
            throw cfg::borrow::Unshared{};
        }
        return types_.callable(type);
    }
    sem::PointerType pointer(TypeId id) const {
        return table().pointer(id);
    }
    sem::ArrayType array(TypeId id) const {
        return table().array(id);
    }
    sem::SpanType span(TypeId id) const {
        return table().span(id);
    }
    sem::OwnerType owner(TypeId id) const {
        return table().owner(id);
    }
    sem::GuardType guard(TypeId id) const {
        return table().guard(id);
    }
    sem::ManualStorageType manual_storage(TypeId id) const {
        return table().manual_storage(id);
    }
    sem::CellType cell(TypeId id) const {
        return table().cell(id);
    }
    const sem::FunctionType& function(TypeId id) const {
        return table().function(id);
    }
    mir::ScalarType numeric(TypeId id) const {
        return table().numeric(id);
    }
    bool integer(TypeId id) const {
        return table().integer(id);
    }
    const sem::GenericParameter& parameter(sem::ParameterId id) const {
        return table().parameter(id);
    }
    bool maybe_scoped_parameter(TypeId id) const {
        return table().maybe_scoped_parameter(id);
    }
    bool any_scoped_parameter(TypeId id) const {
        return table().any_scoped_parameter(id);
    }
    bool view_only_parameter(TypeId id) const {
        return table().view_only_parameter(id);
    }
    bool readonly_views_parameter(TypeId id) const {
        return table().readonly_views_parameter(id);
    }
    bool iterator_parameter(TypeId id) const {
        return table().iterator_parameter(id);
    }

  private:
    enum : uint8_t { Prepared = 1, Scoped = 2, NeedsDrop = 4, Copyable = 8 };
    sem::Types& types_;
    const std::deque<Function>& functions_;
    const std::vector<cfg::Global<TypeId>>& globals_;
    std::vector<uint8_t> answers_;
    std::vector<uint32_t> order_;
    std::vector<uint8_t> ready_;
    bool explored_ = false, shared_ = false;

    const sem::Types& table() const {
        return types_;
    }
    void require(TypeId id) const {
        if (id.value >= answers_.size() || !(answers_[id.value] & Prepared)) {
            throw cfg::borrow::Unshared{};
        }
    }
    template <class Live> bool answer(TypeId id, unsigned depth, uint8_t flag, Live live) const {
        if (!shared_) {
            return live();
        }
        if (depth) {
            throw cfg::borrow::Unshared{}; // Only top-level answers are prepared.
        }
        require(id);
        return answers_[id.value] & flag;
    }
    bool children(TypeId id, std::vector<TypeId>& out) const {
        const auto& type = table()[id];
        if (!type.complete) {
            return false;
        }
        if (type.definition) {
            out.push_back(type.definition);
        }
        const auto& data = type.data;
        if (const auto* record = std::get_if<sem::RecordType>(&data)) {
            // record() would refresh this frame's summary or update its destructor from
            // the definition: a change, so not prepared.
            if (record->coroutine && !record->summarized) {
                return false;
            }
            if (type.definition) {
                const auto* base = std::get_if<sem::RecordType>(&table()[type.definition].data);
                if (!base || base->destructor != record->destructor) {
                    return false;
                }
            }
            for (const auto& field : record->fields) {
                out.push_back(field.type);
            }
            out.insert(out.end(), record->drop_condition.begin(), record->drop_condition.end());
            out.insert(out.end(), record->resident.begin(), record->resident.end());
            out.push_back(record->callable);
        } else if (const auto* enumeration = std::get_if<sem::EnumType>(&data)) {
            for (const auto& variant : enumeration->variants) {
                out.push_back(variant.payload);
            }
        } else if (const auto* array = std::get_if<sem::ArrayType>(&data)) {
            out.push_back(array->element);
        } else if (const auto* pointer = std::get_if<sem::PointerType>(&data)) {
            out.push_back(pointer->element);
        } else if (const auto* span = std::get_if<sem::SpanType>(&data)) {
            out.push_back(span->element);
        } else if (const auto* owner = std::get_if<sem::OwnerType>(&data)) {
            out.push_back(owner->element);
        } else if (const auto* guard = std::get_if<sem::GuardType>(&data)) {
            out.push_back(guard->element);
        } else if (const auto* storage = std::get_if<sem::ManualStorageType>(&data)) {
            out.push_back(storage->element);
        } else if (const auto* cell = std::get_if<sem::CellType>(&data)) {
            out.push_back(cell->element);
        } else if (const auto* function = std::get_if<sem::FunctionType>(&data)) {
            out.insert(out.end(), function->parameters.begin(), function->parameters.end());
            out.push_back(function->result);
            out.push_back(function->row);
        } else if (const auto* dynamic = std::get_if<sem::DynamicType>(&data)) {
            for (const auto& [name, binding] : dynamic->bindings) {
                out.push_back(binding);
            }
        }
        return true;
    }
    void settle(const std::vector<uint32_t>& functions) {
        const auto start = table().size();
        const auto budget = 64 + start / 16;
        std::vector<uint8_t> seen;
        std::vector<uint32_t> order;
        auto visit = [&](TypeId id) {
            if (!table().valid(id)) {
                return;
            }
            if (id.value >= seen.size()) {
                seen.resize(table().size());
            }
            if (!seen[id.value]) {
                seen[id.value] = 1;
                order.push_back(id.value);
            }
        };
        for (auto f : functions) {
            for (const auto& local : functions_[f].locals) {
                visit(local.type);
            }
            visit(functions_[f].result);
        }
        std::vector<TypeId> found;
        for (size_t i = 0; i < order.size() && table().size() - start <= budget; ++i) {
            TypeId id{order[i]};
            auto kind = table()[id].kind;
            if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
                types_.record(id);
            } else if (kind == sem::TypeKind::Enum) {
                types_.enumeration(id);
            }
            found.clear();
            if (children(id, found)) {
                for (auto child : found) {
                    visit(child);
                }
            }
        }
    }
    void explore() {
        explored_ = true;
        const auto count = table().size();
        auto& order = order_;
        std::vector<uint8_t> seen(count);
        auto visit = [&](TypeId id) {
            if (table().valid(id) && !seen[id.value]) {
                seen[id.value] = 1;
                order.push_back(id.value);
            }
        };
        for (const auto& function : functions_) {
            for (const auto& local : function.locals) {
                visit(local.type);
            }
            for (const auto& parameter : function.parameters) {
                visit(parameter.type);
            }
            visit(function.result);
        }
        for (const auto& global : globals_) {
            visit(global.type);
        }
        std::vector<std::vector<uint32_t>> parents(count);
        auto& ready = ready_;
        ready.assign(count, 0);
        std::vector<uint32_t> blocked;
        std::vector<TypeId> found;
        for (size_t i = 0; i < order.size(); ++i) {
            auto id = TypeId{order[i]};
            found.clear();
            if (!children(id, found)) {
                blocked.push_back(id.value);
                continue;
            }
            ready[id.value] = 1;
            for (auto child : found) {
                if (!table().valid(child)) {
                    continue;
                }
                parents[child.value].push_back(id.value);
                visit(child);
            }
        }
        while (!blocked.empty()) {
            auto id = blocked.back();
            blocked.pop_back();
            for (auto parent : parents[id]) {
                if (ready[parent]) {
                    ready[parent] = 0;
                    blocked.push_back(parent);
                }
            }
        }
    }
    void answer() {
        answers_.assign(ready_.size(), 0);
        for (auto id : order_) {
            if (!ready_[id]) {
                continue;
            }
            TypeId type{id};
            // Everything these visit is complete and current, so they change nothing.
            answers_[id] = Prepared | (types_.scoped(type) ? Scoped : 0) |
                           (types_.needs_drop(type) ? NeedsDrop : 0) |
                           (types_.copyable(type) ? Copyable : 0);
        }
    }
};
// Template capability probes must see the same members as sem::Types; otherwise
// helpers silently select different branches.
static_assert(requires(BorrowTypes& types, sem::TypeId id) {
    types.maybe_scoped_parameter(id);
    types.view_only_parameter(id);
    types.readonly_views_parameter(id);
    types.iterator_parameter(id);
    types.callable(id);
    types.record(id).coroutine;
    types.record(id).resident;
});
struct BorrowProgram {
    using TypeId = sem::TypeId;
    using TypeKind = sem::TypeKind;
    using Function = cfg::Function<TypeId>;
    BorrowTypes& types;
    std::deque<Function>& functions;
    const std::vector<cfg::FunctionId>& definitions;
    const std::vector<std::vector<std::pair<cfg::LocalId, sem::ParameterId>>>& scalar_inputs;
    const std::vector<cfg::Global<TypeId>>& globals;
    std::unordered_map<uint32_t, SourceSpan> borrow_refinements = {};
};
}
#endif
