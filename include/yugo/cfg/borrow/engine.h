#ifndef YUGO_CFG_BORROW_ENGINE_H
#define YUGO_CFG_BORROW_ENGINE_H
#include "yugo/cfg/access.h"
#include "yugo/cfg/availability.h"
#include "yugo/cfg/borrow/budget.h"
#include "yugo/cfg/borrow/demand.h"
#include "yugo/cfg/borrow/facts.h"
#include "yugo/cfg/places.h"
#include "yugo/cfg/scoped.h"
#include <algorithm>
#include <deque>
#include <iterator>
#include <optional>
#include <stdexcept>
#include <tuple>

namespace yugo::cfg::borrow {

template <class Program> class TypeCache {
    using TypeId = typename Program::TypeId;
    const Program& module_;
    std::vector<uint8_t> scoped_, addressable_, resource_, drop_; // 0 unknown, 1 no, 2 yes

    template <class Query> bool cached(std::vector<uint8_t>& cache, TypeId type, Query query) {
        if (!module_.types.valid(type)) {
            return query();
        }
        if (type.value >= cache.size()) {
            cache.resize(type.value + 1);
        }
        if (!cache[type.value]) {
            bool value = query();
            cache[type.value] = value ? 2 : 1;
        }
        return cache[type.value] == 2;
    }

  public:
    explicit TypeCache(const Program& module) : module_(module) {}
    bool scoped(TypeId type) {
        return cached(scoped_, type, [&] { return module_.types.scoped(type); });
    }
    bool addressable(TypeId type) {
        return cached(addressable_, type, [&] { return addressable_views(module_.types, type); });
    }
    bool needs_drop(TypeId type) {
        return cached(drop_, type, [&] { return module_.types.needs_drop(type); });
    }
    bool resource(TypeId type) {
        return cached(resource_, type,
                      [&] { return needs_drop(type) || !module_.types.copyable(type); });
    }
};
// Each state retains branch correlations; exact repetitions close the worklist.
// Reissued definitions retire old authorities and index snapshots before reuse.
template <class Program> class Engine {
    using TypeId = typename Program::TypeId;
    using TypeKind = typename Program::TypeKind;
    using Function = typename Program::Function;
    struct Site {
        DefinitionId definition;
        std::vector<std::pair<Path, Loan>> leaves;
        std::vector<std::pair<SplitPair, PartitionId>> partitions;
    };
    struct Point {
        BlockId block;
        uint32_t instruction = 0;
        State state;
        std::vector<PointId> next;
        Live live;
    };
    const Program& module_;
    const Function& function_;
    FunctionId function_id_;
    const std::vector<Summary>& summaries_;
    const std::vector<AccessSummary>& accesses_;
    const std::vector<RetentionSummary>& retentions_;
    Limits limits_;
    Report& report_;
    TypeCache<Program>& type_cache_;
    ScalarDemands<Program> scalar_demand_;
    size_t work_ = 0, cells_ = 0;
    Stage stage_ = Stage::Sites;
    SourceSpan current_span_ = {};
    size_t max_variants_ = 0, report_slot_ = SIZE_MAX;
    bool conservative_ = false;
    [[noreturn]] void exhaust(Resource resource, size_t used, size_t limit) const {
        throw Exhausted{resource, used, limit, stage_, current_span_};
    }
    void charge_cells(size_t count) {
        auto next = budget_sum(cells_, count);
        if (count > limits_.cells - std::min(cells_, limits_.cells)) {
            exhaust(Resource::Cells, next, limits_.cells);
        }
        cells_ = next;
        report_.cells = budget_sum(report_.cells, count);
    }
    uint32_t next_definition_ = 1, next_authority_ = 2, next_partition_ = 1;
    std::vector<Loan> loans_{Loan{}};
    ValueTable table_;
    // Zero denotes an unknown normal form; other entries hold its value ID plus one.
    std::vector<uint32_t> normal_;
    std::map<Loan, LoanId> interned_;
    std::vector<std::vector<Site>> sites_;
    // Dense analysis slots omit integer/Bool temporaries whose scalar data is never
    // demanded. Large fixed-array initializers otherwise create quadratic liveness
    // tables for constants that cannot affect any borrow. Locals observed by Drop
    // always retain a slot, independently of scalar demand.
    std::vector<uint32_t> local_slots_;
    size_t slot_count_ = 1;
    void set_live(Bits& bits, uint32_t local, bool value) const {
        if (auto slot = local_slots_[local]) {
            bits[slot] = value;
        }
    }
    bool is_live(const Bits& bits, uint32_t local) const {
        return bits[local_slots_[local]];
    }
    std::vector<std::vector<Bits>> needed_;
    std::vector<std::vector<Bits>> drop_needed_;
    // A deque: growing it moves no point, and a Point reference stays valid.
    std::deque<Point> points_{Point{}};
    // Per instruction position: its points, ordered by state, so each state is stored
    // once (in points_) and found by binary search. Needed only while building.
    std::vector<std::vector<std::vector<PointId>>> states_;
    std::vector<Term> rewrite_terms_, rewritten_;
    std::vector<LoanId> edge_loans_;
    // After the distinct-state limit, loop heads join incoming states instead of enumerating them.
    std::vector<std::optional<State>> widened_;
    // The retry forgets scalar distinctions only within identical loan/presence
    // states. Keep a separate representative from the existing loop widening.
    std::vector<std::optional<State>> merged_;
    static constexpr size_t loop_states = 16;
    static constexpr size_t origin_depth = 32;
    std::map<std::pair<uint32_t, uint32_t>, DefinitionId> mutations_;
    PropertyMemo guard_types_;
    mutable PropertyMemo local_drops_;
    const Instruction* current_ = nullptr;
    // Integer results whose value may reach an index or an equality test; only their
    // additions and subtractions of constants record affine relations.
    std::vector<bool> affine_candidate_;
    // Strongly connected block components; a loop head is a block entered from its
    // own component. `defined_in_` maps each definition to its block (0 for inputs).
    std::vector<uint32_t> component_;
    std::vector<bool> loop_head_;
    std::vector<uint32_t> defined_in_;

    bool fact_type(TypeId type) const {
        return module_.types.integer(type) || module_.types[type].kind == TypeKind::Bool;
    }
    bool holds_guard(TypeId type, unsigned depth = 0) {
        if (depth > limits_.type_depth) {
            exhaust(Resource::TypeDepth, depth, limits_.type_depth);
        }
        if (auto found = guard_types_.find(type.value); found != guard_types_.end()) {
            return found->second;
        }
        guard_types_[type.value] = false;
        auto kind = module_.types[type].kind;
        if constexpr (requires { TypeKind::Parameter; }) {
            // A callable or future may hold guards; a view-only payload holds only views.
            if (kind == TypeKind::Parameter && type_cache_.scoped(type) &&
                !view_only_parameter(module_.types, type)) {
                return guard_types_[type.value] = true;
            }
        }
        if (kind == TypeKind::Owner) {
            return guard_types_[type.value] = false; // Owners never hold guards.
        }
        // A container of views with a destructor may use its views while dropped.
        if (destructor_views(type) || destroys_local(type)) {
            return guard_types_[type.value] = true;
        }
        if (kind == TypeKind::Guard) {
            return guard_types_[type.value] = true;
        }
        if (frame(type)) {
            return guard_types_[type.value] = type_cache_.scoped(type);
        }
        if (kind == TypeKind::Tuple || kind == TypeKind::Record) {
            for (auto field : module_.types.record(type).fields) {
                if (holds_guard(field.type, depth + 1)) {
                    return guard_types_[type.value] = true;
                }
            }
        } else if (kind == TypeKind::Array) {
            return guard_types_[type.value] =
                       holds_guard(module_.types.array(type).element, depth + 1);
        } else if (kind == TypeKind::Enum) {
            for (auto variant : module_.types.enumeration(type).variants) {
                if (holds_guard(variant.payload, depth + 1)) {
                    return guard_types_[type.value] = true;
                }
            }
        }
        return false;
    }

    bool tail_call_at(SourceSpan span) const {
        for (const auto& block : function_.blocks) {
            for (const auto& in : block.instructions) {
                if (in.tail && in.span == span) {
                    return true;
                }
            }
        }
        return false;
    }
    bool region_local(const Origin& origin) const {
        if (origin.kind != RootKind::Local || origin.root >= function_.locals.size()) {
            return false;
        }
        const auto& name = module_.types[function_.locals[origin.root].type].name;
        return name == "core.Region" || name == "core.SubRegion" || name == "core.FixedRegion" ||
               name == "core.Scratch";
    }
    static std::string region_label(const std::string& name) {
        return name.starts_with("$") ? std::string("the scratch block") : "region '" + name + "'";
    }
    bool destructor_views(TypeId type) const {
        auto kind = module_.types[type].kind;
        return (kind == TypeKind::Record || kind == TypeKind::Tuple) &&
               module_.types.record(type).destructor && type_cache_.scoped(type);
    }
    // Whether dropping a value destroys a Local's payload: that cleanup runs in the region's
    // storage, so the drop uses the Local's loan.
    bool destroys_local(TypeId type, unsigned depth = 0) const {
        if (depth > limits_.type_depth) {
            exhaust(Resource::TypeDepth, depth, limits_.type_depth);
        }
        if (!module_.types.valid(type)) {
            return false;
        }
        if (auto found = local_drops_.find(type.value); found != local_drops_.end()) {
            return found->second;
        }
        if (!type_cache_.scoped(type)) {
            return false;
        }
        local_drops_[type.value] = false;
        auto kind = module_.types[type].kind;
        bool result = false;
        if (kind == TypeKind::Reference) {
            result = module_.types.pointer(type).owning &&
                     module_.types.needs_drop(module_.types.pointer(type).element);
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            for (const auto& field : module_.types.record(type).fields) {
                result = result || destroys_local(field.type, depth + 1);
            }
        } else if (kind == TypeKind::Enum) {
            for (const auto& variant : module_.types.enumeration(type).variants) {
                result = result || destroys_local(variant.payload, depth + 1);
            }
        } else if (kind == TypeKind::Array) {
            result = destroys_local(module_.types.array(type).element, depth + 1);
        }
        local_drops_[type.value] = result;
        return result;
    }
    void step(size_t count = 1) {
        auto next = budget_sum(work_, count);
        if (count > limits_.work - std::min(work_, limits_.work)) {
            exhaust(Resource::Work, next, limits_.work);
        }
        if ((work_ >> 12) != (next >> 12)) {
            check_cancelled(limits_.cancel);
        }
        work_ = next;
        report_.work = budget_sum(report_.work, count);
    }
    const Value& value_of(const State& state, uint32_t local) const {
        return table_[state.values[local]];
    }
    void set(State& state, uint32_t local, Value value) {
        state.values.edit(local) = table_.intern(std::move(value));
    }
    template <class Change> void modify(State& state, uint32_t local, Change change) {
        Value value = value_of(state, local);
        change(value);
        set(state, local, std::move(value));
    }
    LoanId intern(Loan loan) {
        // A loan reborrowed through itself in a loop, such as a walk down a linked list,
        // would add one link to its origin path per iteration. A longer origin keeps its
        // prefix through the last dereference within the bound; a prefix overlaps every
        // path below it, so the shorter origin claims more, and every later iteration
        // interns the same loan.
        for (auto& origin : loan.origins) {
            if (origin.path.size() > origin_depth) {
                auto cut = origin_depth;
                while (cut > 0 && origin.path[cut - 1].kind != Selector::Kind::Deref) {
                    --cut;
                }
                origin.path.resize(cut ? cut : origin_depth);
            }
        }
        canonical(loan.origins);
        canonical(loan.parents);
        if (auto found = interned_.find(loan); found != interned_.end()) {
            return found->second;
        }
        if (loans_.size() >= limits_.loans) {
            exhaust(Resource::Loans, loans_.size(), limits_.loans);
        }
        size_t cells = loan.parents.size() + loan.origins.size() + 1;
        for (auto& origin : loan.origins) {
            cells += origin.path.size() + origin.partitions.size();
            if (origin.path.size() > limits_.origin_path) {
                exhaust(Resource::OriginDepth, origin.path.size(), limits_.origin_path);
            }
            if (origin.partitions.size() > limits_.facts) {
                exhaust(Resource::Partitions, origin.partitions.size(), limits_.facts);
            }
        }
        charge_cells(cells);
        step(cells);
        LoanId id{static_cast<uint32_t>(loans_.size())};
        loans_.push_back(loan);
        interned_.emplace(std::move(loan), id);
        ++report_.loans;
        return id;
    }
    // A frame's borrowed inputs stay pinned until the frame's actual cleanup: the
    // cancellation path of a dropped frame may still use them.
    bool frame(TypeId type) const {
        auto kind = module_.types[type].kind;
        if constexpr (requires { TypeKind::Coroutine; }) {
            if (kind == TypeKind::Coroutine) {
                return true;
            }
        }
        if constexpr (requires { module_.types.record(type).coroutine; }) {
            if (kind == TypeKind::Record) {
                auto definition =
                    module_.types[type].definition ? module_.types[type].definition : type;
                return bool(module_.types.record(definition).coroutine);
            }
        }
        return false;
    }
    std::vector<TypeId> frame_inputs(TypeId type) {
        std::vector<TypeId> result;
        if constexpr (requires { TypeKind::Coroutine; }) {
            if (module_.types[type].kind == TypeKind::Coroutine) {
                return module_.types.coroutine(type).inputs;
            }
        }
        for (const auto& field : module_.types.record(type).fields) {
            result.push_back(field.type);
        }
        return result;
    }
    void leaves(TypeId type, Path path, SourceSpan span, std::vector<std::pair<Path, Loan>>& result,
                unsigned depth = 0) {
        step();
        if (!type_cache_.scoped(type)) {
            return;
        }
        if (depth > limits_.type_depth) {
            exhaust(Resource::TypeDepth, depth, limits_.type_depth);
        }
        if (frame(type)) {
            auto inputs = frame_inputs(type);
            for (uint32_t i = 0; i < inputs.size(); ++i) {
                auto child = path;
                child.push_back(Selector::member(i));
                auto first = result.size();
                leaves(inputs[i], std::move(child), span, result, depth + 1);
                for (auto l = first; l < result.size(); ++l) {
                    result[l].second.guard = true;
                    result[l].second.future = true;
                }
            }
            return;
        }
        auto kind = module_.types[type].kind;
        if constexpr (requires { TypeKind::Parameter; }) {
            if (kind == TypeKind::Parameter) {
                // A view-only payload is at most a read-only view; any other maybe-scoped
                // parameter may be an exclusive view or hold guards until its cleanup.
                bool view = view_only_parameter(module_.types, type);
                Loan loan;
                loan.authority = AuthorityId{next_authority_};
                next_authority_ += 2;
                loan.span = span;
                loan.guard = !view;
                loan.writable = !view && !readonly_views_parameter(module_.types, type);
                result.push_back({std::move(path), std::move(loan)});
                return;
            }
        }
        if (kind == TypeKind::Owner || kind == TypeKind::ManualStorage) {
            path.push_back(Selector::opaque());
            leaves(kind == TypeKind::Owner ? module_.types.owner(type).element
                                           : module_.types.manual_storage(type).element,
                   std::move(path), span, result, depth + 1);
            return;
        }
        if (kind == TypeKind::Reference || kind == TypeKind::Span || kind == TypeKind::Guard) {
            Loan loan;
            loan.authority = AuthorityId{next_authority_};
            next_authority_ += 2;
            loan.span = span;
            loan.guard = kind == TypeKind::Guard;
            loan.thread = kind == TypeKind::Guard && pinning_guard(module_.types.guard(type).kind);
            loan.gpu =
                kind == TypeKind::Guard && module_.types.guard(type).kind == GuardKind::GpuPending;
            loan.span_view = kind == TypeKind::Span;
            loan.writable = kind == TypeKind::Reference ? module_.types.pointer(type).writable
                            : kind == TypeKind::Span    ? module_.types.span(type).writable
                                                        : false;
            // A view of scoped storage also carries the views that storage holds.
            auto pointee = kind == TypeKind::Reference ? module_.types.pointer(type).element
                           : kind == TypeKind::Span    ? module_.types.span(type).element
                                                       : TypeId{};
            // A Local's payload is summarized by the Local's own leaf: the views stored in
            // it are held beside its loan, so recursive payloads have one leaf.
            bool owning = kind == TypeKind::Reference && module_.types.pointer(type).owning;
            loan.detached = owning;
            loan.top = !owning && pointee && type_cache_.addressable(pointee);
            bool nested = loan.top;
            result.push_back({path, std::move(loan)});
            if (nested) {
                path.push_back(Selector::deref());
                if (kind == TypeKind::Span) {
                    path.push_back(Selector::element({}));
                }
                leaves(pointee, std::move(path), span, result, depth + 1);
            }
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            auto fields = module_.types.record(type).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                auto child = path;
                child.push_back(Selector::member(i));
                leaves(fields[i].type, std::move(child), span, result, depth + 1);
            }
        } else if (kind == TypeKind::Enum) {
            auto variants = module_.types.enumeration(type).variants;
            for (uint32_t i = 0; i < variants.size(); ++i) {
                auto child = path;
                child.push_back(Selector::member(i));
                leaves(variants[i].payload, std::move(child), span, result, depth + 1);
            }
        } else if (kind == TypeKind::Array && type_cache_.scoped(type)) {
            // A parameter/call array uses one wildcard per element shape, not N
            // eagerly allocated loans. Constructed arrays retain concrete slots.
            path.push_back(Selector::element({}));
            leaves(module_.types.array(type).element, std::move(path), span, result, depth + 1);
        }
    }
    static Value prefixed(Value value, Selector selector) {
        for (auto& edge : value.views) {
            edge.path.insert(edge.path.begin(), selector);
        }
        for (auto* data : {&value.scalars, &value.tags}) {
            for (auto& datum : *data) {
                datum.path.insert(datum.path.begin(), selector);
            }
        }
        return value;
    }
    static void append(Value& into, const Value& value) {
        include(into.views, value.views);
        include(into.scalars, value.scalars);
        include(into.tags, value.tags);
    }
    // Scalar and tag data are must-information: a datum holds wherever its path
    // certainly selects the component. A datum at an unknown index would mean
    // "some element", so it and every datum it may overlap are forgotten. Two
    // different values for one component (alternative writes that equality facts
    // later identified) are contradictory, so neither is kept.
    static void settle(std::vector<Datum>& data, const Facts& facts) {
        std::vector<Path> unknown;
        for (const auto& datum : data) {
            if (unknown_index(datum.path)) {
                unknown.push_back(datum.path);
            }
        }
        if (!unknown.empty()) {
            std::erase_if(data, [&](const Datum& datum) {
                return std::any_of(unknown.begin(), unknown.end(), [&](const Path& path) {
                    return paths_overlap(path, datum.path, facts);
                });
            });
        }
        canonical(data);
        for (size_t i = 0; i < data.size();) {
            auto end = i + 1;
            while (end < data.size() && data[end].path == data[i].path) {
                ++end;
            }
            if (end - i > 1) {
                data.erase(data.begin() + static_cast<ptrdiff_t>(i),
                           data.begin() + static_cast<ptrdiff_t>(end));
            } else {
                i = end;
            }
        }
    }
    Value selected(Value value, Selector selector, const Facts& facts) {
        auto original = value.views;
        std::erase_if(value.views, [&](const Edge& edge) {
            return !matches(original, edge, Path{selector}, facts);
        });
        auto select = [&](auto& elements) {
            std::erase_if(elements, [&](auto& element) {
                return element.path.empty() || !selectors_overlap(element.path[0], selector, facts);
            });
            for (auto& element : elements) {
                element.path.erase(element.path.begin());
            }
        };
        // A datum that only possibly describes the selected component makes every
        // selected datum uncertain: the selection may denote another component.
        auto select_data = [&](std::vector<Datum>& data) {
            bool certain = true;
            std::erase_if(data, [&](const Datum& datum) {
                if (datum.path.empty() || !selectors_overlap(datum.path[0], selector, facts)) {
                    return true;
                }
                certain = certain && selectors_must_equal(datum.path[0], selector, facts);
                return false;
            });
            if (!certain) {
                data.clear();
                return;
            }
            for (auto& datum : data) {
                datum.path.erase(datum.path.begin());
            }
            settle(data, facts);
        };
        for (auto& edge : value.views) {
            if (!edge.path.empty() && edge.path[0].kind == Selector::Kind::Index &&
                !edge.path[0].index.known() && selector.kind == Selector::Kind::Index) {
                auto loan = loans_[edge.loan.value];
                for (auto& origin : loan.origins) {
                    if (origin.kind == RootKind::Input) {
                        for (auto& part : origin.path) {
                            if (part.kind == Selector::Kind::Index && !part.index.known()) {
                                part.index = selector.index;
                                break;
                            }
                        }
                    }
                }
                edge.loan = intern(std::move(loan));
            }
        }
        select(value.views);
        select_data(value.scalars);
        select_data(value.tags);
        return value;
    }
    static Scalar scalar(const Value& value) {
        for (auto datum : value.scalars) {
            if (datum.path.empty()) {
                return datum.scalar;
            }
        }
        return {};
    }
    Selector selector(const State& state, Projection projection) const {
        if (projection.kind == ProjectionKind::Field ||
            projection.kind == ProjectionKind::Payload) {
            return Selector::member(projection.field);
        }
        if (projection.kind == ProjectionKind::Index ||
            projection.kind == ProjectionKind::SpanIndex) {
            return Selector::element(scalar(value_of(state, projection.index.value)).term);
        }
        return Selector::opaque();
    }
    bool owning(TypeId type) const {
        return module_.types.valid(type) && module_.types[type].kind == TypeKind::Reference &&
               module_.types.pointer(type).owning;
    }
    Value place_value(const State& state, const Place& place) {
        if (place.base.is_global()) {
            return {}; // Globals cannot store scoped descriptors or local scalar facts.
        }
        auto value = value_of(state, place.base.value);
        Place prefix{place.base, {}};
        for (auto projection : place.projections) {
            if (projection.kind == ProjectionKind::Dereference &&
                owning(cfg::place_type(module_, function_, prefix))) {
                std::vector<Path> paths;
                leaf_paths(cfg::place_type(module_, function_, place), {}, paths);
                Value held;
                for (const auto& edge : value.views) {
                    if (edge.path.empty()) {
                        for (const auto& path : paths) {
                            held.views.push_back({path, edge.loan});
                        }
                    }
                }
                canonical(held.views);
                return held;
            }
            prefix.projections.push_back(projection);
            if (projection.kind == ProjectionKind::Field ||
                projection.kind == ProjectionKind::Payload ||
                projection.kind == ProjectionKind::Index) {
                value = selected(std::move(value), selector(state, projection), state.facts);
            } else if (projection.kind == ProjectionKind::Dereference ||
                       projection.kind == ProjectionKind::SpanIndex) {
                value.scalars.clear();
                value.tags.clear();
                value = selected(std::move(value), Selector::deref(), state.facts);
                if (projection.kind == ProjectionKind::SpanIndex) {
                    value = selected(std::move(value), selector(state, projection), state.facts);
                }
            } else if (projection.kind == ProjectionKind::OwnerPayload) {
                value.scalars.clear();
                value.tags.clear();
                value = selected(std::move(value), Selector::opaque(), state.facts);
            } else {
                return {};
            }
        }
        return value;
    }
    static Edges top_edges(const Edges& edges) {
        Edges result;
        for (const auto& edge : edges) {
            if (!has_deref(edge.path)) {
                result.push_back(edge);
            }
        }
        return result;
    }
    void loan_access(Access& access, const Edges& edges) const {
        for (const auto& edge : edges) {
            const auto& loan = loans_[edge.loan.value];
            include(access.origins, loan.origins);
            if (loan.detached && loan.authority) {
                include(access.origins,
                        std::vector<Origin>{{RootKind::Detached, loan.authority.value, {}, {}}});
            }
            if (loan.authority) {
                include(access.through, std::vector<AuthorityId>{loan.authority});
            }
            include(access.through, loan.parents);
        }
    }
    Access access(const State& state, const Place& place) {
        Origin origin{RootKind::Global, place.base.value, {}, {}};
        auto type = cfg::place_type(module_, function_, Place{place.base, {}});
        if (place.base.is_local()) {
            const auto& local = function_.locals[place.base.value];
            origin.kind = RootKind::Local;
            if (local.parameter && local.convention != Convention::Owned) {
                origin.kind = RootKind::Input;
                origin.root = place.base.value - 1;
            }
        }
        Access result{{origin}, {}};
        Place prefix{place.base, {}};
        for (auto projection : place.projections) {
            if (projection.kind == ProjectionKind::Dereference ||
                projection.kind == ProjectionKind::SpanIndex) {
                auto holder = std::move(result.origins);
                result = {};
                if (module_.types[type].kind == TypeKind::Pointer) {
                    result.origins.push_back({RootKind::Raw, place.base.value, {}, {}});
                } else if (owning(type)) {
                    // The storage holding the Local, shared: dropping, replacing or moving the
                    // Local destroys or may destroy its payload, so it conflicts with every
                    // view of the payload, while reads of other parts do not.
                    for (auto& origin : holder) {
                        origin.shared = true;
                    }
                    include(result.origins, holder);
                    // A Local's payload: the storage its detached loans hold. The other
                    // views beside them are held in that storage, not designated by it.
                    for (const auto& edge : top_edges(place_value(state, prefix).views)) {
                        const auto& loan = loans_[edge.loan.value];
                        if (!loan.detached || !loan.authority) {
                            continue;
                        }
                        include(result.origins,
                                std::vector<Origin>{
                                    {RootKind::Detached, loan.authority.value, {}, {}}});
                        // What the Local borrows for its lifetime (its region) bounds every
                        // view of its payload too; these origins are shared, so only read.
                        include(result.origins, loan.origins);
                        include(result.through, std::vector<AuthorityId>{loan.authority});
                        include(result.through, loan.parents);
                    }
                } else {
                    loan_access(result, top_edges(place_value(state, prefix).views));
                }
                if (projection.kind == ProjectionKind::SpanIndex) {
                    for (auto& root : result.origins) {
                        root.path.push_back(selector(state, projection));
                    }
                    type = module_.types.span(type).element;
                } else {
                    type = module_.types.pointer(type).element;
                }
            } else {
                // Guard payloads pin the descriptor's storage. Its own loan pins
                // the container until the guard's actual cleanup/transfer.
                for (auto& root : result.origins) {
                    root.path.push_back(projection.kind == ProjectionKind::Payload
                                            ? Selector::opaque()
                                            : selector(state, projection));
                }
                if (projection.kind == ProjectionKind::Field) {
                    type = module_.types.record(type).fields[projection.field].type;
                } else if (projection.kind == ProjectionKind::Payload) {
                    type = module_.types.enumeration(type).variants[projection.field].payload;
                } else if (projection.kind == ProjectionKind::Index) {
                    type = module_.types.array(type).element;
                } else if (projection.kind == ProjectionKind::GuardPayload) {
                    Access held;
                    loan_access(held, place_value(state, prefix).views);
                    include(result.through, held.through);
                    type = module_.types.guard(type).element;
                } else if (projection.kind == ProjectionKind::OwnerPayload) {
                    type = module_.types.owner(type).element;
                }
            }
            prefix.projections.push_back(projection);
        }
        return result;
    }
    std::vector<LocalId> consumed(const Instruction& in) const {
        return cfg::consumed_operands(module_, function_, in,
                                      [this](TypeId type) { return type_cache_.resource(type); });
    }
    bool raw_view_load(const Instruction& in) const {
        if (in.op != Op::Load || !in.result ||
            !type_cache_.scoped(function_.locals[in.result.value].type)) {
            return false;
        }
        Place prefix{in.place.base, {}};
        for (auto projection : in.place.projections) {
            auto type = cfg::place_type(module_, function_, prefix);
            if (projection.kind == ProjectionKind::Dereference &&
                module_.types[type].kind == TypeKind::Pointer) {
                return true;
            }
            prefix.projections.push_back(projection);
        }
        return false;
    }
    template <class Target, class Visit> static void each_term(Target& value, Visit visit) {
        for (auto* data : {&value.scalars, &value.tags}) {
            for (auto& datum : *data) {
                for (auto& part : datum.path) {
                    if (part.kind == Selector::Kind::Index) {
                        visit(part.index);
                    }
                }
                visit(datum.scalar.term);
                if (datum.scalar.predicate) {
                    visit(datum.scalar.predicate->left);
                    visit(datum.scalar.predicate->right);
                }
            }
        }
        for (auto& edge : value.views) {
            for (auto& part : edge.path) {
                if (part.kind == Selector::Kind::Index) {
                    visit(part.index);
                }
            }
        }
    }
    template <class Rewrite> void rewrite(State& state, Rewrite rewrite_term) {
        for (auto& [local, id] : state.values.entries) {
            if (!id) {
                continue;
            }
            const Value& value = table_[id];
            rewritten_.clear();
            edge_loans_.clear();
            bool changed = false;
            auto visit = [&](const Term& term) {
                auto copy = term;
                rewrite_term(copy);
                changed |= copy != term;
                rewritten_.push_back(copy);
            };
            for (const auto* data : {&value.scalars, &value.tags}) {
                for (const auto& datum : *data) {
                    for (const auto& part : datum.path) {
                        if (part.kind == Selector::Kind::Index) {
                            visit(part.index);
                        }
                    }
                    visit(datum.scalar.term);
                    if (datum.scalar.predicate) {
                        visit(datum.scalar.predicate->left);
                        visit(datum.scalar.predicate->right);
                    }
                }
            }
            for (const auto& edge : value.views) {
                for (const auto& part : edge.path) {
                    if (part.kind == Selector::Kind::Index) {
                        visit(part.index);
                    }
                }
                rewrite_terms_.clear();
                bool renewed = false;
                for (const auto& origin : loans_[edge.loan.value].origins) {
                    for (const auto& part : origin.path) {
                        if (part.kind == Selector::Kind::Index) {
                            auto term = part.index;
                            rewrite_term(term);
                            renewed |= term != part.index;
                            rewrite_terms_.push_back(term);
                        }
                    }
                }
                if (!renewed) {
                    edge_loans_.push_back(edge.loan);
                    continue;
                }
                auto loan = loans_[edge.loan.value];
                size_t next = 0;
                for (auto& origin : loan.origins) {
                    for (auto& part : origin.path) {
                        if (part.kind == Selector::Kind::Index) {
                            part.index = rewrite_terms_[next++];
                        }
                    }
                }
                edge_loans_.push_back(intern(std::move(loan)));
                changed = true;
            }
            if (!changed) {
                continue;
            }
            Value copy = value;
            size_t next = 0;
            each_term(copy, [&](Term& term) { term = rewritten_[next++]; });
            for (size_t e = 0; e < copy.views.size(); ++e) {
                copy.views[e].loan = edge_loans_[e];
            }
            id = table_.intern(std::move(copy));
        }
    }
    void invalidate(State& state, DefinitionId definition) {
        auto term = Term::symbol(definition);
        rewrite(state, [&](Term& value) {
            if (value == term) {
                value = {};
            }
        });
        std::erase_if(state.facts.relations, [&](auto relation) {
            return relation.left == term || relation.right == term;
        });
        std::erase_if(state.facts.affine, [&](const Affine& relation) {
            return relation.result == term || relation.base == term;
        });
    }
    // Whether retire() may change `loan`: it names an authority a leaf of `site` reissues
    // (current or previous generation) or one of the site's partitions. May over-approximate.
    static bool retires(const Loan& loan, const Site& site) {
        auto reissued = [&](uint32_t authority) {
            for (const auto& leaf : site.leaves) {
                auto current = leaf.second.authority.value;
                if (authority == current || authority == current + 1) {
                    return true;
                }
            }
            return false;
        };
        if (reissued(loan.authority.value)) {
            return true;
        }
        for (auto parent : loan.parents) {
            if (reissued(parent.value)) {
                return true;
            }
        }
        for (const auto& origin : loan.origins) {
            if (origin.kind == RootKind::Detached && reissued(origin.root)) {
                return true;
            }
            for (const auto& selector : origin.path) {
                if (selector.kind == Selector::Kind::Range && reissued(selector.field)) {
                    return true;
                }
            }
            for (const auto& [group, lane] : origin.partitions) {
                for (const auto& [pair, partition] : site.partitions) {
                    if (group == partition) {
                        return true;
                    }
                }
            }
        }
        return false;
    }
    void retire(State& state, const Site& site) {
        invalidate(state, site.definition);
        if (site.leaves.empty() && site.partitions.empty()) {
            return;
        }
        for (auto& [local, id] : state.values.entries) {
            if (!id) {
                continue;
            }
            const Value& value = table_[id];
            std::optional<Value> copy;
            for (size_t e = 0; e < value.views.size(); ++e) {
                const auto& edge = value.views[e];
                // A loan naming none of the site's authorities or partitions is unchanged,
                // and interning it again would return its own id.
                if (!retires(loans_[edge.loan.value], site)) {
                    continue;
                }
                auto loan = loans_[edge.loan.value];
                for (const auto& [path, issued] : site.leaves) {
                    auto current = issued.authority;
                    AuthorityId previous{current.value + 1};
                    // Older generations retain origins but grant no authority.
                    // This prevents a loop from treating an old alias as its new parent.
                    std::erase(loan.parents, previous);
                    if (loan.authority == previous) {
                        loan.authority = {};
                    }
                    if (loan.authority == current) {
                        loan.authority = previous;
                    }
                    for (auto& parent : loan.parents) {
                        if (parent == current) {
                            parent = previous;
                        }
                    }
                    for (auto& origin : loan.origins) {
                        // Storage an older generation's Local holds stays that generation's.
                        if (origin.kind == RootKind::Detached && origin.root == current.value) {
                            origin.root = previous.value;
                        }
                        for (auto& selector : origin.path) {
                            if (selector.kind == Selector::Kind::Range &&
                                selector.field == current.value) {
                                selector.field = 0;
                            }
                        }
                    }
                }
                for (auto& origin : loan.origins) {
                    for (auto [pair, partition] : site.partitions) {
                        std::erase_if(origin.partitions,
                                      [&](auto old) { return old.first == partition; });
                    }
                }
                auto renewed = intern(std::move(loan));
                if (renewed == edge.loan) {
                    continue;
                }
                if (!copy) {
                    copy = value;
                }
                copy->views[e].loan = renewed;
            }
            if (copy) {
                id = table_.intern(std::move(*copy));
            }
        }
    }
    // An affine relation relates its used result to its base. The relation can
    // matter only when the base is itself used, is a constant, is shared by another
    // used result, or takes part in an inequality. A loop counter's relation to its
    // dead previous value is otherwise forgotten, so loop heads converge as they did
    // without relations. Retained bases count as used. `used` is sorted and stays so.
    static void retain_affine(const Facts& old, const Representatives& representative,
                              std::vector<Term>& used, Facts& facts) {
        auto in_use = [&](Term term) { return std::binary_search(used.begin(), used.end(), term); };
        std::vector<Affine> affine;
        std::map<Term, unsigned> shared;
        for (auto relation : old.affine) {
            relation.result = representative(relation.result);
            relation.base = representative(relation.base);
            if (relation.result.kind == Term::Kind::Symbol && relation.base.known() &&
                in_use(relation.result)) {
                affine.push_back(relation);
                ++shared[relation.base];
            }
        }
        if (affine.empty()) {
            return;
        }
        std::set<Term> compared;
        for (const auto& relation : old.relations) {
            if (!relation.equal) {
                auto left = representative(relation.left);
                auto right = representative(relation.right);
                if ((in_use(left) || shared.contains(left) || left.kind == Term::Kind::Constant) &&
                    (in_use(right) || shared.contains(right) ||
                     right.kind == Term::Kind::Constant)) {
                    compared.insert(left);
                    compared.insert(right);
                }
            }
        }
        std::vector<Term> bases;
        for (const auto& relation : affine) {
            if (in_use(relation.base) || relation.base.kind == Term::Kind::Constant ||
                shared[relation.base] > 1 || compared.contains(relation.base)) {
                facts.affine.push_back(relation);
                bases.push_back(relation.base);
            }
        }
        include(used, bases);
        canonical(facts.affine);
    }
    void normalize(State& state) {
        // Without relations every term is its own representative and nothing is filtered by
        // use, so only the per-value canonical forms below can change.
        if (!state.facts.relations.empty() || !state.facts.affine.empty()) {
            normalize_facts(state);
        }
        normalize_values(state);
    }
    void normalize_facts(State& state) {
        // Preserve implications between live snapshots before discarding dead facts.
        // The rewrite reads no facts, so the old ones move aside first.
        auto old = std::move(state.facts);
        state.facts = {};
        Representatives representative(old);
        std::vector<Term> used;
        rewrite(state, [&](Term& term) {
            term = representative(term);
            if (term.known()) {
                used.push_back(term);
            }
        });
        canonical(used);
        if (!old.affine.empty()) {
            retain_affine(old, representative, used, state.facts);
        }
        auto in_use = [&](Term term) { return std::binary_search(used.begin(), used.end(), term); };
        for (auto relation : old.relations) {
            relation.left = representative(relation.left);
            relation.right = representative(relation.right);
            // A constant can be materialized again after its original local dies.
            // Keep comparisons against it while the other snapshot remains live.
            // Comparisons between two constants add no information and would keep
            // otherwise identical paths distinct after a chain of equality tests.
            if (!relation.equal &&
                (relation.left.kind != Term::Kind::Constant ||
                 relation.right.kind != Term::Kind::Constant) &&
                (in_use(relation.left) || relation.left.kind == Term::Kind::Constant) &&
                (in_use(relation.right) || relation.right.kind == Term::Kind::Constant)) {
                state.facts.relations.push_back(relation);
            }
        }
        canonical(state.facts.relations);
    }
    static void normalize_value(Value& value, const Facts& facts) {
        settle(value.scalars, facts);
        settle(value.tags, facts);
        // An absent enum payload contributes no active loans on this path.
        for (const auto& tag : value.tags) {
            if (tag.scalar.term.kind != Term::Kind::Constant) {
                continue;
            }
            std::erase_if(value.views, [&](const Edge& edge) {
                return edge.path.size() > tag.path.size() &&
                       std::equal(tag.path.begin(), tag.path.end(), edge.path.begin()) &&
                       edge.path[tag.path.size()].kind == Selector::Kind::Field &&
                       edge.path[tag.path.size()].field != tag.scalar.term.value;
            });
        }
        canonical(value.views);
        canonical(value.scalars);
        canonical(value.tags);
    }
    // Normal forms are remembered by value id where the facts cannot change them: for a
    // value without data at unknown indices, or under facts without relations.
    void normalize_values(State& state) {
        bool plain = state.facts.relations.empty() && state.facts.affine.empty();
        auto unknown = [](const std::vector<Datum>& data) {
            return std::any_of(data.begin(), data.end(),
                               [](const Datum& datum) { return unknown_index(datum.path); });
        };
        for (auto& [local, id] : state.values.entries) {
            if (!id) {
                continue;
            }
            const Value& value = table_[id];
            bool memo = plain || (!unknown(value.scalars) && !unknown(value.tags));
            if (memo && id.value < normal_.size() && normal_[id.value]) {
                id = ValueId{normal_[id.value] - 1};
                continue;
            }
            Value copy = value;
            normalize_value(copy, state.facts);
            auto normal = table_.intern(std::move(copy));
            if (memo) {
                if (id.value >= normal_.size()) {
                    normal_.resize(table_.size());
                }
                normal_[id.value] = normal.value + 1;
            }
            id = normal;
        }
    }
    bool same_provenance(const State& a, const State& b) {
        step(a.alive.cells() + b.alive.cells());
        if (a.alive != b.alive) {
            return false;
        }
        auto views = [&](auto entry) -> const Edges& { return table_[entry->second].views; };
        auto left = a.values.entries.begin(), right = b.values.entries.begin();
        while (true) {
            while (left != a.values.entries.end() && views(left).empty()) {
                step();
                ++left;
            }
            while (right != b.values.entries.end() && views(right).empty()) {
                step();
                ++right;
            }
            if (left == a.values.entries.end() || right == b.values.entries.end()) {
                return left == a.values.entries.end() && right == b.values.entries.end();
            }
            step(1 + views(left).size() + views(right).size());
            if (left->first != right->first ||
                (left->second != right->second && views(left) != views(right))) {
                return false;
            }
            ++left;
            ++right;
        }
    }
    size_t state_cells(const State& state) const {
        size_t cells = state.values.entries.size() + state.alive.capacity_cells() +
                       state.facts.relations.size();
        for (const auto& [local, id] : state.values.entries) {
            const auto& value = table_[id];
            cells += value.views.size() + value.scalars.size() + value.tags.size();
        }
        return cells;
    }
    // Over-approximates two states at one point: any loan either holds, ownership either
    // keeps, and only the scalar data, tags and facts both agree on.
    State join(const State& a, const State& b) {
        State result;
        step(a.alive.cells() + b.alive.cells());
        result.alive = a.alive;
        result.alive.unite(b.alive);
        auto common = [](std::vector<Datum> left, std::vector<Datum> right) {
            canonical(left);
            canonical(right);
            std::vector<Datum> both;
            std::set_intersection(left.begin(), left.end(), right.begin(), right.end(),
                                  std::back_inserter(both));
            return both;
        };
        auto merge = [&](const Value& left, const Value& right) {
            Value merged;
            merged.views = left.views;
            include(merged.views, right.views);
            merged.scalars = common(left.scalars, right.scalars);
            merged.tags = common(left.tags, right.tags);
            return merged;
        };
        for (const auto& [local, id] : a.values.entries) {
            set(result, local, merge(table_[id], value_of(b, local)));
        }
        for (const auto& [local, id] : b.values.entries) {
            if (!a.values.contains(local)) {
                set(result, local, merge(Value{}, table_[id]));
            }
        }
        auto relations = a.facts.relations, other_relations = b.facts.relations;
        canonical(relations);
        canonical(other_relations);
        std::set_intersection(relations.begin(), relations.end(), other_relations.begin(),
                              other_relations.end(), std::back_inserter(result.facts.relations));
        auto affine = a.facts.affine, other_affine = b.facts.affine;
        canonical(affine);
        canonical(other_affine);
        std::set_intersection(affine.begin(), affine.end(), other_affine.begin(),
                              other_affine.end(), std::back_inserter(result.facts.affine));
        return result;
    }
    void initialize_sites() {
        sites_.resize(function_.blocks.size());
        states_.resize(function_.blocks.size());
        widened_.resize(function_.blocks.size());
        if (conservative_) {
            merged_.resize(function_.blocks.size());
        }
        next_definition_ = static_cast<uint32_t>(function_.parameters.size() + 1);
        for (size_t b = 1; b < function_.blocks.size(); ++b) {
            states_[b].resize(function_.blocks[b].instructions.size() + 1);
            for (const auto& in : function_.blocks[b].instructions) {
                current_span_ = in.span;
                Site site;
                site.definition = DefinitionId{next_definition_++};
                if (in.result &&
                    (in.op == Op::Address || in.op == Op::Call || in.op == Op::IndirectCall ||
                     in.op == Op::DynamicCall || in.op == Op::CallableConsume ||
                     in.op == Op::DynamicBorrow || in.op == Op::DynamicUpcast ||
                     (in.op == Op::Raw && (raw_view(in.raw) || in.raw == RawOp::AnchoredTake ||
                                           in.raw == RawOp::Anchor)) ||
                     in.op == Op::SpanFromArray || in.op == Op::StorageSpan ||
                     in.op == Op::StoragePop || in.op == Op::StoragePopFront ||
                     in.op == Op::StorageAppend || in.op == Op::GuardAcquire ||
                     in.op == Op::SpanSplit || in.op == Op::SpanReadOnly ||
                     in.op == Op::SpanReborrow || in.op == Op::ThreadSpawn ||
                     in.op == Op::GpuSubmit || raw_view_load(in))) {
                    leaves(function_.locals[in.result.value].type, {}, in.span, site.leaves);
                    if (in.op == Op::Address) {
                        for (auto& [path, loan] : site.leaves) {
                            loan.call_access = in.call_access;
                        }
                    }
                }
                Summary pairs;
                if (in.op == Op::SpanSplit && site.leaves.size() == 2) {
                    pairs.push_back({site.leaves[0].first, site.leaves[1].first});
                } else if (in.op == Op::Call) {
                    pairs = summaries_[definition(module_, in.callee).value];
                }
                const bool disjoint_call =
                    (in.op == Op::Call && module_.functions[in.callee.value].disjoint_result) ||
                    (in.op == Op::Call && in.result &&
                     cfg::disjoint_columns(module_.types,
                                           function_.locals[in.result.value].type)) ||
                    ((in.op == Op::Call || in.op == Op::IndirectCall || in.op == Op::DynamicCall) &&
                     in.result &&
                     iterator_state(module_.types, function_.locals[in.result.value].type));
                if (disjoint_call) {
                    for (size_t a = 0; a < site.leaves.size(); ++a) {
                        for (size_t b = a + 1; b < site.leaves.size(); ++b) {
                            step();
                            const auto& left = site.leaves[a];
                            const auto& right = site.leaves[b];
                            if (left.first != right.first &&
                                (left.second.writable || right.second.writable) &&
                                !left.second.top && !right.second.top) {
                                pairs.push_back({left.first, right.first});
                            }
                        }
                    }
                    canonical(pairs);
                }
                for (auto pair : pairs) {
                    for (const auto& path : {pair.first, pair.second}) {
                        if (std::any_of(site.leaves.begin(), site.leaves.end(),
                                        [&](const auto& leaf) { return leaf.first == path; })) {
                            continue;
                        }
                        auto shape = std::find_if(
                            site.leaves.begin(), site.leaves.end(), [&](const auto& leaf) {
                                return leaf.first.size() == path.size() &&
                                       paths_overlap(leaf.first, path, Facts{});
                            });
                        if (shape != site.leaves.end()) {
                            auto loan = shape->second;
                            loan.authority = AuthorityId{next_authority_};
                            next_authority_ += 2;
                            site.leaves.push_back({path, std::move(loan)});
                            step();
                        }
                    }
                    site.partitions.push_back({std::move(pair), PartitionId{next_partition_++}});
                }
                sites_[b].push_back(std::move(site));
            }
        }
    }
    State initial_state() {
        State state;
        for (uint32_t i = 1; i <= function_.parameters.size(); ++i) {
            Value value;
            set_live(state.alive, i, true);
            auto type = function_.locals[i].type;
            std::vector<std::pair<Path, Loan>> issued;
            leaves(type, {}, function_.locals[i].span, issued);
            // A descriptor's loan designates the memory it points to: the input's
            // path to the descriptor followed by Deref, never the input's storage.
            for (auto [path, loan] : issued) {
                auto referent = path;
                referent.push_back(Selector::deref());
                loan.origins.push_back(
                    {RootKind::Input, i - 1, std::move(referent), {}, loan.detached});
                value.views.push_back({path, intern(std::move(loan))});
            }
            if (fact_type(type)) {
                value.scalars.push_back({{}, {Term::symbol(DefinitionId{i}), {}}});
            }
            if (module_.types[type].kind == TypeKind::Enum) {
                value.tags.push_back({{}, {Term::symbol(DefinitionId{i}), {}}});
            }
            set(state, i, std::move(value));
        }
        if constexpr (requires { module_.scalar_inputs; }) {
            std::map<uint32_t, DefinitionId> definitions;
            for (auto [local, parameter] : module_.scalar_inputs[function_id_.value]) {
                auto [it, fresh] =
                    definitions.try_emplace(parameter.value, DefinitionId{next_definition_});
                if (fresh) {
                    ++next_definition_;
                }
                set_live(state.alive, local.value, true);
                modify(state, local.value, [&](Value& value) {
                    value.scalars.push_back({{}, {Term::symbol(it->second), {}}});
                });
            }
        }
        return state;
    }
    static std::vector<uint32_t> members(const Path& path) {
        std::vector<uint32_t> result;
        for (auto part : path) {
            if (part.kind != Selector::Kind::Field) {
                break;
            }
            result.push_back(part.field);
        }
        return result;
    }
    TypeId type_at(TypeId type, const Path& path, size_t count) {
        bool span_element = false;
        for (size_t i = 0; i < count && type && module_.types.valid(type); ++i) {
            auto kind = module_.types[type].kind;
            auto part = path[i];
            if (part.kind == Selector::Kind::Deref) {
                span_element = kind == TypeKind::Span;
                type = kind == TypeKind::Reference ? module_.types.pointer(type).element
                       : kind == TypeKind::Span    ? module_.types.span(type).element
                                                   : TypeId{};
                continue;
            }
            if (part.kind == Selector::Kind::Index) {
                if (span_element) {
                    span_element = false;
                } else if (kind == TypeKind::Array) {
                    type = module_.types.array(type).element;
                } else {
                    return {};
                }
                continue;
            }
            span_element = false;
            if (part.kind == Selector::Kind::Union && kind == TypeKind::Owner) {
                type = module_.types.owner(type).element;
                continue;
            }
            if (part.kind == Selector::Kind::Union && kind == TypeKind::ManualStorage) {
                type = module_.types.manual_storage(type).element;
                continue;
            }
            if (part.kind != Selector::Kind::Field) {
                return {};
            }
            if (frame(type)) {
                auto inputs = frame_inputs(type);
                type = part.field < inputs.size() ? inputs[part.field] : TypeId{};
            } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
                const auto& fields = module_.types.record(type).fields;
                type = part.field < fields.size() ? fields[part.field].type : TypeId{};
            } else if (kind == TypeKind::Enum) {
                const auto& variants = module_.types.enumeration(type).variants;
                type = part.field < variants.size() ? variants[part.field].payload : TypeId{};
            } else {
                return {};
            }
        }
        return type;
    }
    void leaf_paths(TypeId type, Path path, std::vector<Path>& out, unsigned depth = 0) {
        step();
        if (!type || !module_.types.valid(type) || !type_cache_.scoped(type)) {
            return;
        }
        if (depth > limits_.type_depth) {
            exhaust(Resource::TypeDepth, depth, limits_.type_depth);
        }
        auto kind = module_.types[type].kind;
        std::vector<std::pair<Selector, TypeId>> children;
        if (frame(type)) {
            auto inputs = frame_inputs(type);
            for (uint32_t i = 0; i < inputs.size(); ++i) {
                children.push_back({Selector::member(i), inputs[i]});
            }
        } else if (kind == TypeKind::Reference || kind == TypeKind::Span ||
                   kind == TypeKind::Guard) {
            out.push_back(path);
            auto pointee = kind == TypeKind::Reference ? module_.types.pointer(type).element
                           : kind == TypeKind::Span    ? module_.types.span(type).element
                                                       : TypeId{};
            bool owning = kind == TypeKind::Reference && module_.types.pointer(type).owning;
            if (!owning && pointee && type_cache_.addressable(pointee)) {
                path.push_back(Selector::deref());
                if (kind == TypeKind::Span) {
                    path.push_back(Selector::element({}));
                }
                leaf_paths(pointee, std::move(path), out, depth + 1);
            }
            return;
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& fields = module_.types.record(type).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                children.push_back({Selector::member(i), fields[i].type});
            }
        } else if (kind == TypeKind::Enum) {
            const auto& variants = module_.types.enumeration(type).variants;
            for (uint32_t i = 0; i < variants.size(); ++i) {
                children.push_back({Selector::member(i), variants[i].payload});
            }
        } else if (kind == TypeKind::Array) {
            children.push_back({Selector::element({}), module_.types.array(type).element});
        } else if (kind == TypeKind::Owner) {
            children.push_back({Selector::opaque(), module_.types.owner(type).element});
        } else if (kind == TypeKind::ManualStorage) {
            children.push_back({Selector::opaque(), module_.types.manual_storage(type).element});
        } else {
            out.push_back(path);
            return;
        }
        for (auto [selector, child] : children) {
            auto next = path;
            next.push_back(selector);
            leaf_paths(child, std::move(next), out, depth + 1);
        }
    }
    static bool covers(const Path& store, const Path& path, const Facts& facts) {
        if (path.size() < store.size()) {
            return false;
        }
        for (size_t i = 0; i < store.size(); ++i) {
            if (!selectors_must_equal(store[i], path[i], facts)) {
                return false;
            }
        }
        return true;
    }
    // Adds `incoming` beneath `at` without removing anything. A path whose indices
    // may denote existing concrete slots also reaches each of them: a later read of a
    // concrete slot, which hides the wildcard, must still see the new loans.
    // Two read-only loans that differ only in identity (authority, span) restrict the
    // same storage in the same way; a weakly updated region keeps one of them, so
    // repeated insertions (a buffer appended to in a loop or a long run) stay bounded.
    bool equivalent(const Loan& a, const Loan& b) const {
        return !a.writable && !b.writable && !a.guard && !b.guard && a.origins == b.origins &&
               a.parents == b.parents && a.span_view == b.span_view && a.thread == b.thread &&
               a.gpu == b.gpu && a.future == b.future && a.top == b.top &&
               a.call_access == b.call_access;
    }
    void add_weak(Value& target, const Path& at, const Edges& incoming, const Facts& facts) {
        if (incoming.empty()) {
            return;
        }
        std::vector<Path> prefixes{at};
        for (const auto& edge : target.views) {
            if (edge.path.size() < at.size()) {
                continue;
            }
            Path prefix(edge.path.begin(), edge.path.begin() + static_cast<ptrdiff_t>(at.size()));
            if (prefix != at && paths_overlap(at, prefix, facts)) {
                prefixes.push_back(std::move(prefix));
            }
        }
        canonical(prefixes);
        Edges added;
        for (const auto& prefix : prefixes) {
            for (const auto& edge : incoming) {
                auto path = prefix;
                path.insert(path.end(), edge.path.begin(), edge.path.end());
                const auto& loan = loans_[edge.loan.value];
                bool present = std::any_of(
                    target.views.begin(), target.views.end(), [&](const Edge& existing) {
                        return existing.path == path &&
                               (existing.loan == edge.loan ||
                                equivalent(loans_[existing.loan.value], loan));
                    });
                if (!present) {
                    added.push_back({std::move(path), edge.loan});
                }
            }
        }
        include(target.views, added);
    }
    // A storage origin as a path in its root local's value: a span coordinate becomes
    // an unknown element of the array it ranges over.
    static Path value_path(const Path& origin) {
        Path result;
        for (auto part : origin) {
            if (part.kind == Selector::Kind::Range) {
                result.push_back(Selector::element({}));
                break;
            }
            result.push_back(part);
        }
        return result;
    }
    // The local whose value models an origin's root: a local, or a by-reference
    // parameter's local for an input. Globals and raw memory hold no tracked views.
    LocalId root_local(const Origin& origin) const {
        if (origin.kind == RootKind::Local) {
            return LocalId{origin.root};
        }
        if (origin.kind == RootKind::Input && origin.root + 1 < function_.locals.size()) {
            return LocalId{origin.root + 1};
        }
        return {};
    }
    // A write of `incoming` into the storage `origins` designate (as access() computes
    // them through references and spans): each storage's own value gains the views.
    void write_back(State& state, const std::vector<Origin>& origins, const Edges& incoming) {
        for (const auto& origin : origins) {
            if (origin.kind == RootKind::Detached) {
                hold(state, origin.root, incoming);
                continue;
            }
            auto local = root_local(origin);
            if (!local || origin.shared) {
                continue;
            }
            modify(state, local.value, [&](Value& value) {
                add_weak(value, value_path(origin.path), incoming, state.facts);
            });
        }
    }
    // Views stored into the storage a Local holds: every value carrying that Local's loan
    // gains them beside it, so whatever is later read through the Local depends on them.
    void hold(State& state, uint32_t authority, const Edges& incoming) {
        std::vector<std::pair<uint32_t, Path>> holders;
        for (const auto& [local, id] : state.values.entries) {
            for (const auto& edge : table_[id].views) {
                step();
                const auto& loan = loans_[edge.loan.value];
                if (loan.detached && loan.authority.value == authority) {
                    holders.push_back({local, edge.path});
                }
            }
        }
        for (const auto& [local, path] : holders) {
            modify(state, local,
                   [&](Value& value) { add_weak(value, path, incoming, state.facts); });
        }
    }
    struct Absorption {
        const Loan* target;
        Edges incoming;
    };
    std::vector<Absorption> absorption(const State& state, const Instruction& in) {
        if (in.op != Op::Call && in.op != Op::DynamicCall && in.op != Op::CallableConsume &&
            in.op != Op::IndirectCall && in.op != Op::StorageAppend && in.op != Op::StorageMove) {
            return {};
        }
        std::vector<std::pair<uint32_t, LoanId>> sources, targets;
        std::set<LoanId> writable;
        for (uint32_t j = 0; j < in.operands.size(); ++j) {
            const auto& views = value_of(state, in.operands[j].value).views;
            for (const auto& edge : views) {
                step();
                const auto& loan = loans_[edge.loan.value];
                if (loan.writable && loan.top) {
                    targets.push_back({j, edge.loan});
                    writable.insert(edge.loan);
                }
            }
            if (by_reference_views(in, j)) {
                for (const auto& edge : views) {
                    if (has_deref(edge.path)) {
                        sources.push_back({j, edge.loan});
                    }
                }
            } else if (by_reference_plain(in, j)) {
                // Borrowing plain input storage cannot lend a storable view: the
                // callee's own sink checks reject that escape.
            } else if (type_cache_.scoped(function_.locals[in.operands[j].value].type) &&
                       !(in.op == Op::IndirectCall && j == 0)) {
                for (const auto& edge : views) {
                    sources.push_back({j, edge.loan});
                }
            }
        }
        const auto* summary =
            in.op == Op::Call ? &retentions_[definition(module_, in.callee).value] : nullptr;
        std::vector<Absorption> result;
        for (auto [target_input, id] : targets) {
            const auto& target = loans_[id.value];
            // Deferred dispatches still check everything their submission pins,
            // independently of synchronous retention precision.
            bool broad = !summary || deferred_target(target);
            Edges incoming;
            for (auto [source_input, loan] : sources) {
                step();
                if (!writable.contains(loan) &&
                    (broad || summary->retains(target_input, source_input))) {
                    incoming.push_back({{}, loan});
                }
            }
            canonical(incoming);
            if (!incoming.empty()) {
                result.push_back({&target, std::move(incoming)});
            }
        }
        return result;
    }
    // Whether a writable target designates gpu.Batch storage: a deferred sink, which checks
    // the views passed with it (check_deferred) but never holds them, so dependent dispatches
    // in one batch may view the same storage. The pending submission pins what they view.
    bool deferred_target(const Loan& target) {
        for (const auto& origin : target.origins) {
            auto local = root_local(origin);
            if (!local) {
                continue;
            }
            auto at = value_path(origin.path);
            auto type = type_at(function_.locals[local.value].type, at, at.size());
            if (type && module_.types.valid(type) && module_.types[type].kind == TypeKind::Record &&
                module_.types.record(type).deferred_sink) {
                return true;
            }
        }
        return false;
    }
    void absorb(State& state, const Instruction& in) {
        for (const auto& [target, absorbable] : absorption(state, in)) {
            if (deferred_target(*target)) {
                continue;
            }
            for (const auto& origin : target->origins) {
                if (origin.kind == RootKind::Detached) {
                    hold(state, origin.root, absorbable);
                    continue;
                }
                auto local = root_local(origin);
                if (!local || origin.shared) {
                    continue;
                }
                auto at = value_path(origin.path);
                auto type = type_at(function_.locals[local.value].type, at, at.size());
                std::vector<Path> paths;
                leaf_paths(type, at, paths);
                for (const auto& path : paths) {
                    modify(state, local.value,
                           [&](Value& value) { add_weak(value, path, absorbable, state.facts); });
                }
            }
        }
    }
    // How a created leaf draws on an input's loans. A storage-pointer top (a view of
    // scoped storage) designates storage; a leaf nested beneath one designates what
    // that storage's views reach. A plain leaf from a by-reference aggregate of views
    // likewise reaches only the aggregate's referents, never its storage.
    enum class Draw { All, Storage, Referents };
    bool by_reference_views(const Instruction& in, uint32_t index) const {
        if (in.op == Op::Call || in.op == Op::DynamicCall || in.op == Op::CallableConsume) {
            const auto& callee = module_.functions[in.callee.value];
            if (index >= callee.parameters.size()) {
                return false;
            }
            const auto& parameter = callee.parameters[index];
            return parameter.convention != Convention::Owned &&
                   type_cache_.addressable(parameter.type);
        }
        if (in.op == Op::IndirectCall && index > 0) {
            const auto& signature =
                module_.types.function(function_.locals[in.operands[0].value].type);
            return index - 1 < signature.parameters.size() &&
                   signature.convention(index - 1) != Convention::Owned &&
                   type_cache_.addressable(signature.parameters[index - 1]);
        }
        if (in.op == Op::IndirectCall || index >= in.operands.size()) {
            return false;
        }
        auto type = function_.locals[in.operands[index].value].type;
        return module_.types[type].kind == TypeKind::Reference &&
               type_cache_.addressable(module_.types.pointer(type).element);
    }
    bool by_reference_plain(const Instruction& in, uint32_t index) const {
        if (in.op != Op::Call && in.op != Op::DynamicCall && in.op != Op::CallableConsume) {
            return false;
        }
        const auto& callee = module_.functions[in.callee.value];
        if (index >= callee.parameters.size()) {
            return false;
        }
        const auto& parameter = callee.parameters[index];
        return (parameter.convention == Convention::Borrowing ||
                parameter.convention == Convention::Inout) &&
               !type_cache_.scoped(parameter.type) && !type_cache_.addressable(parameter.type);
    }
    bool by_reference_owner(const Instruction& in, uint32_t index) const {
        if (in.op == Op::Call || in.op == Op::DynamicCall || in.op == Op::CallableConsume) {
            const auto& callee = module_.functions[in.callee.value];
            return index < callee.parameters.size() &&
                   callee.parameters[index].convention != Convention::Owned &&
                   scoped_owner(module_.types, callee.parameters[index].type);
        }
        if (in.op == Op::IndirectCall && index > 0) {
            const auto& signature =
                module_.types.function(function_.locals[in.operands[0].value].type);
            return index - 1 < signature.parameters.size() &&
                   signature.convention(index - 1) != Convention::Owned &&
                   scoped_owner(module_.types, signature.parameters[index - 1]);
        }
        if (in.op == Op::Raw && index < in.operands.size()) {
            auto type = function_.locals[in.operands[index].value].type;
            return module_.types[type].kind == TypeKind::Reference &&
                   scoped_owner(module_.types, module_.types.pointer(type).element);
        }
        return false;
    }
    void draw(Access& into, const Edges& views, Draw mode, bool strict = false) const {
        if (mode == Draw::All) {
            loan_access(into, views);
            return;
        }
        Edges selected_edges;
        for (const auto& edge : views) {
            if (has_deref(edge.path) == (mode == Draw::Referents)) {
                selected_edges.push_back(edge);
            }
        }
        // An input without the requested part (a plain view) contributes everything.
        loan_access(into, selected_edges.empty() && !strict ? views : selected_edges);
    }
    Value created(const State& state, const Instruction& in, const Site& site) {
        Access source;
        Edges input_edges;
        // A labelled contract gives each result component its own inputs (an async
        // frame's field i depends on parameter i only); otherwise all share `source`.
        const BorrowContract* contract = nullptr;
        uint32_t shift = 0;
        std::vector<BorrowSource> inputs;
        bool precise = false;
        Edges nested;
        if (in.op == Op::SpanReborrow) {
            auto views = place_value(state, in.place).views;
            loan_access(source, top_edges(views));
            for (const auto& edge : views) {
                if (has_deref(edge.path)) {
                    nested.push_back(edge);
                }
            }
        } else if (in.op == Op::Address) {
            source = access(state, in.place);
            auto type = cfg::place_type(module_, function_, in.place);
            if (type_cache_.addressable(type)) {
                // A reference to storage holding views carries those views' loans
                // beneath it, unchanged; its own loan borrows only the storage.
                nested = prefixed(place_value(state, in.place), Selector::deref()).views;
            } else if (type_cache_.scoped(type)) {
                // Borrowing an environment keeps both its storage and every
                // captured dependency alive; erasure cannot discard those loans.
                loan_access(source, place_value(state, in.place).views);
            }
        } else if (raw_view_load(in)) {
            source.origins.push_back({RootKind::Raw, in.place.base.value, {}, {}});
        } else {
            inputs = {0};
            if (in.op == Op::Call || in.op == Op::DynamicCall || in.op == Op::CallableConsume) {
                contract = &module_.functions[in.callee.value].borrow_contract;
            } else if (in.op == Op::IndirectCall) {
                contract = &module_.types.function(function_.locals[in.operands[0].value].type)
                                .borrow_contract;
                shift = 1;
            } else if (in.op == Op::Raw) {
                inputs = raw_borrow_contract(in.raw).sources;
            } else if (in.op == Op::ThreadSpawn || in.op == Op::GpuSubmit ||
                       in.op == Op::StorageAppend) {
                inputs = {1};
            }
            if (contract) {
                inputs = contract->sources;
                for (auto& input : inputs) {
                    input.input += shift;
                }
            }
            precise =
                contract && (!contract->components.empty() || !contract->referent_sources.empty() ||
                             !contract->lending_sources.empty() ||
                             std::any_of(inputs.begin(), inputs.end(),
                                         [](const auto& input) { return !input.path.empty(); }));
            for (auto [path, loan] : site.leaves) {
                precise = precise || loan.top || has_deref(path);
            }
            for (auto input : inputs) {
                precise = precise || by_reference_views(in, input.input);
            }
            for (auto input : inputs) {
                auto local = in.operands[input.input];
                const auto& views = value_of(state, local.value).views;
                loan_access(source, views);
                input_edges.insert(input_edges.end(), views.begin(), views.end());
                if (module_.types[function_.locals[local.value].type].kind == TypeKind::Pointer) {
                    source.origins.push_back({RootKind::Raw, local.value, {}, {}});
                }
            }
        }
        auto leaf_access = [&](const Path& path, const Loan& loan) {
            Access access;
            const auto& chosen = contract && !contract->components.empty()
                                     ? contract->inputs_for(members(path))
                                 : contract ? contract->sources
                                            : inputs;
            for (auto input : chosen) {
                auto operand = input.input + (contract ? shift : 0);
                auto local = in.operands[operand];
                if (!input.path.empty()) {
                    auto convention =
                        in.op == Op::IndirectCall
                            ? module_.types.function(function_.locals[in.operands[0].value].type)
                                  .convention(input.input)
                            : module_.functions[in.callee.value].parameters[input.input].convention;
                    Place selected_place{local, {}};
                    if (convention != Convention::Owned) {
                        selected_place.projections.push_back({ProjectionKind::Dereference, 0, {}});
                    }
                    for (auto field : input.path) {
                        selected_place.projections.push_back({ProjectionKind::Field, field, {}});
                    }
                    auto type = cfg::place_type(module_, function_, selected_place);
                    auto views = place_value(state, selected_place).views;
                    bool referents = contract->referents_only(input);
                    bool captured = type_cache_.scoped(type) && !scoped_owner(module_.types, type);
                    if (convention == Convention::Owned || referents ||
                        (captured && (!loan.top || has_deref(path)))) {
                        loan_access(access, views);
                    } else {
                        auto storage = this->access(state, selected_place);
                        include(access.origins, storage.origins);
                        include(access.through, storage.through);
                        if (scoped_owner(module_.types, type) || contract->lends_storage(input)) {
                            loan_access(access, views);
                        }
                    }
                    continue;
                }
                auto mode = by_reference_owner(in, operand)   ? Draw::All
                            : has_deref(path)                 ? Draw::Referents
                            : loan.top                        ? Draw::Storage
                            : by_reference_views(in, operand) ? Draw::Referents
                                                              : Draw::All;
                // Erasure points at the descriptor itself. Its opaque reference
                // must retain both that storage and the descriptor's backing data.
                if (in.op == Op::DynamicBorrow || in.op == Op::DynamicUpcast) {
                    mode = Draw::All;
                }
                bool referents = contract && contract->referents_only(input);
                if (referents) {
                    // By-reference operands carry a storage loan above the captured
                    // loans. By-value operands already contain only captured loans.
                    auto convention =
                        in.op == Op::IndirectCall
                            ? module_.types.function(function_.locals[in.operands[0].value].type)
                                  .convention(input.input)
                            : module_.functions[in.callee.value].parameters[input.input].convention;
                    mode = convention == Convention::Owned ? Draw::All : Draw::Referents;
                } else if (contract && contract->lends_storage(input)) {
                    mode = Draw::All;
                }
                draw(access, value_of(state, local.value).views, mode, referents);
                if (module_.types[function_.locals[local.value].type].kind == TypeKind::Pointer) {
                    access.origins.push_back({RootKind::Raw, local.value, {}, {}});
                }
            }
            return access;
        };
        Value result;
        for (auto [path, loan] : site.leaves) {
            // A scoped thread handle (or pending GPU submission) pins every loan its worker
            // captured until actual cleanup (join or wait), whether it comes directly from a
            // spawn or submission or through calls returning the handle. Each captured loan keeps
            // its own exclusivity; the pinned copies share the handle's authority, so no state
            // grows per visit.
            if (loan.thread) {
                std::set<LoanId> seen;
                for (const auto& edge : input_edges) {
                    if (!seen.insert(edge.loan).second) {
                        continue;
                    }
                    const auto& captured = loans_[edge.loan.value];
                    Loan pinned = loan;
                    pinned.writable = captured.writable;
                    pinned.origins = captured.origins;
                    pinned.parents = captured.parents;
                    if (captured.authority) {
                        pinned.parents.push_back(captured.authority);
                    }
                    result.views.push_back({path, intern(std::move(pinned))});
                }
                if (seen.empty()) {
                    result.views.push_back({path, intern(std::move(loan))});
                }
                continue;
            }
            // Views copied beneath a new reference keep their own loans.
            if ((in.op == Op::Address || in.op == Op::SpanReborrow) && has_deref(path)) {
                continue;
            }
            Access drawn;
            const Access* from = &source;
            if (precise) {
                drawn = leaf_access(path, loan);
                from = &drawn;
            }
            loan.origins = from->origins;
            loan.parents = from->through;
            if (loan.detached) {
                // A Local borrows everything it was made from for its lifetime only.
                for (auto& origin : loan.origins) {
                    origin.shared = true;
                }
                canonical(loan.origins);
            }
            if (loan.span_view &&
                (in.op == Op::SpanSplit || in.op == Op::Call || in.op == Op::IndirectCall ||
                 in.op == Op::DynamicCall || in.op == Op::CallableConsume ||
                 (in.op == Op::Raw && in.raw == RawOp::SliceRead))) {
                for (auto& origin : loan.origins) {
                    origin.path.push_back(Selector::range(loan.authority));
                }
            }
            for (auto [pair, partition] : site.partitions) {
                if (path != pair.first && path != pair.second) {
                    continue;
                }
                for (auto& origin : loan.origins) {
                    origin.partitions.push_back({partition, path == pair.first ? 0u : 1u});
                }
            }
            result.views.push_back({path, intern(std::move(loan))});
        }
        include(result.views, nested);
        return result;
    }
    void mutate_scalars(State& state, const Instruction& in, const Site& site) {
        if (in.op != Op::Raw && in.op != Op::Call && in.op != Op::DynamicCall &&
            in.op != Op::CallableConsume && in.op != Op::IndirectCall &&
            in.op != Op::StorageAppend && in.op != Op::StoragePop && in.op != Op::StoragePopFront &&
            in.op != Op::StorageTruncate && in.op != Op::StorageAppendBytes &&
            in.op != Op::StorageExtendUninit && in.op != Op::Asm) {
            return;
        }
        std::set<uint32_t> modified;
        for (auto operand : in.operands) {
            for (const auto& edge : value_of(state, operand.value).views) {
                const auto& loan = loans_[edge.loan.value];
                if (!loan.writable) {
                    continue;
                }
                for (const auto& origin : loan.origins) {
                    if (has_deref(origin.path)) {
                        continue;
                    }
                    if (origin.kind == RootKind::Local) {
                        modified.insert(origin.root);
                    } else if (origin.kind == RootKind::Input) {
                        modified.insert(origin.root + 1);
                    }
                }
            }
        }
        for (auto local : modified) {
            auto key = std::pair{site.definition.value, local};
            auto [it, fresh] = mutations_.try_emplace(key, DefinitionId{next_definition_});
            if (fresh) {
                ++next_definition_;
            }
            invalidate(state, it->second);
            modify(state, local, [&](Value& value) {
                value.scalars.clear();
                value.tags.clear();
                if (fact_type(function_.locals[local].type)) {
                    value.scalars.push_back({{}, {Term::symbol(it->second), {}}});
                }
            });
        }
    }
    State transfer(State state, const Instruction& in, const Site& site) {
        step();
        retire(state, site);
        Value result;
        if (!site.leaves.empty()) {
            result = created(state, in, site);
        } else if (in.op == Op::Load || in.op == Op::Move) {
            result = place_value(state, in.place);
        } else if (in.op == Op::ArrayRepeat) {
            auto count = module_.types.array(function_.locals[in.result.value].type).count;
            bool empty;
            if constexpr (requires { count.parameter; }) {
                empty = !count.parameter && count.value == 0;
            } else {
                empty = count == 0;
            }
            if (!empty) {
                // Every slot carries the same dependencies. One wildcard avoids
                // expanding N copies and also represents a symbolic size. Scalar
                // data are must-facts per component; a wildcard would read as
                // "some element", so repeated scalars are not recorded.
                result = prefixed(value_of(state, in.operands[0].value), Selector::element({}));
                result.scalars.clear();
                result.tags.clear();
            }
        } else if (in.op == Op::Raw && in.raw == RawOp::LocalShare) {
            // The shared view holds what the Local held: its own loan and the views stored
            // in its payload, beneath every leaf of the view.
            std::vector<Path> paths;
            leaf_paths(function_.locals[in.result.value].type, {}, paths);
            for (const auto& edge : value_of(state, in.operands[0].value).views) {
                if (edge.path.empty()) {
                    for (const auto& path : paths) {
                        result.views.push_back({path, edge.loan});
                    }
                }
            }
            canonical(result.views);
        } else if (in.op == Op::Construct || in.op == Op::Variant) {
            bool array =
                in.op == Op::Construct &&
                module_.types[function_.locals[in.result.value].type].kind == TypeKind::Array;
            for (uint32_t i = 0; i < in.operands.size(); ++i) {
                auto value =
                    prefixed(value_of(state, in.operands[i].value),
                             array ? Selector::element(Term::constant(i)) : Selector::member(i));
                if (in.op == Op::Variant) {
                    value = prefixed(std::move(value), Selector::member(in.variant));
                }
                append(result, value);
            }
            if (in.op == Op::Variant) {
                result.tags.push_back({{}, {Term::constant(in.variant), {}}});
            }
        } else if (in.op == Op::ExtractPayload) {
            result = selected(value_of(state, in.operands[0].value), Selector::member(in.variant),
                              state.facts);
        } else if (in.op == Op::Unpack) {
            for (uint32_t i = 0; i < in.outputs.size(); ++i) {
                set(state, in.outputs[i].value,
                    selected(value_of(state, in.operands[0].value), Selector::member(i),
                             state.facts));
                set_live(state.alive, in.outputs[i].value, true);
            }
        } else if (in.op == Op::Constant && in.result &&
                   fact_type(function_.locals[in.result.value].type)) {
            result.scalars.push_back({{}, {Term::constant(in.integer), {}}});
        } else if (in.op == Op::Binary &&
                   (in.binary == Binary::Equal || in.binary == Binary::NotEqual)) {
            Predicate predicate{scalar(value_of(state, in.operands[0].value)).term,
                                scalar(value_of(state, in.operands[1].value)).term,
                                in.binary == Binary::Equal};
            Scalar value{Term::symbol(site.definition), predicate};
            if (auto same = state.facts.compare(predicate.left, predicate.right)) {
                value.term = Term::constant(*same == predicate.equal);
            }
            result.scalars.push_back({{}, value});
        } else if (in.op == Op::Binary &&
                   (in.binary == Binary::Add || in.binary == Binary::Subtract) &&
                   affine_candidate_[in.result.value]) {
            // The result stays a fresh snapshot (folding constants would let a loop
            // counter grow new states forever); the relation records its offset.
            auto type = function_.locals[in.result.value].type;
            auto left = scalar(value_of(state, in.operands[0].value)).term;
            auto right = scalar(value_of(state, in.operands[1].value)).term;
            auto bits = module_.types.numeric(type).bits;
            auto value = Term::symbol(site.definition);
            result.scalars.push_back({{}, {value, {}}});
            if (fact_type(type) && bits > 0 && bits <= 64) {
                if (right.kind == Term::Kind::Constant) {
                    auto offset =
                        in.binary == Binary::Add ? right.value : uint64_t{0} - right.value;
                    state.facts.define(value, left, offset, static_cast<uint8_t>(bits),
                                       limits_.facts);
                } else if (left.kind == Term::Kind::Constant && in.binary == Binary::Add) {
                    state.facts.define(value, right, left.value, static_cast<uint8_t>(bits),
                                       limits_.facts);
                }
            }
        } else if (in.op == Op::Unary && in.unary == Unary::Not) {
            auto value = scalar(value_of(state, in.operands[0].value));
            if (value.predicate) {
                value.predicate->equal = !value.predicate->equal;
            } else {
                value.predicate = Predicate{value.term, Term::constant(0), true};
            }
            value.term = value.term.kind == Term::Kind::Constant ? Term::constant(!value.term.value)
                                                                 : Term::symbol(site.definition);
            result.scalars.push_back({{}, value});
        } else if (in.op == Op::Tag) {
            for (const auto& tag : value_of(state, in.operands[0].value).tags) {
                if (tag.path.empty()) {
                    result.scalars.push_back(tag);
                }
            }
        } else if (in.op == Op::PlaceTag) {
            for (const auto& tag : place_value(state, in.place).tags) {
                if (tag.path.empty()) {
                    result.scalars.push_back(tag);
                }
            }
        }
        mutate_scalars(state, in, site);
        absorb(state, in);
        if (in.op == Op::OutCommit && in.place.base.is_local() && in.place.projections.empty()) {
            state.values.erase(in.place.base.value);
            set_live(state.alive, in.place.base.value, true);
        }
        if (in.op == Op::Store && in.place.base.is_local()) {
            auto incoming = value_of(state, in.operands[0].value);
            if (in.place.projections.empty()) {
                auto source = state.values[in.operands[0].value];
                state.values.edit(in.place.base.value) = source;
                set_live(state.alive, in.place.base.value, true);
            } else {
                Path path;
                bool direct = true;
                for (auto projection : in.place.projections) {
                    if (projection.kind != ProjectionKind::Field &&
                        projection.kind != ProjectionKind::Payload &&
                        projection.kind != ProjectionKind::Index) {
                        direct = false;
                    }
                    path.push_back(selector(state, projection));
                }
                if (direct) {
                    modify(state, in.place.base.value, [&](Value& target) {
                        auto erase = [&](auto& elements) {
                            std::erase_if(elements, [&](const auto& element) {
                                return paths_overlap(path, element.path, state.facts);
                            });
                        };
                        // Views the store certainly covers are replaced; views it only may
                        // cover remain beside the new ones (a weak update). Scalar data
                        // the store may cover are forgotten, and the new data describe
                        // exactly the stored component, which an unknown index cannot name.
                        std::erase_if(target.views, [&](const Edge& edge) {
                            return covers(path, edge.path, state.facts);
                        });
                        erase(target.scalars);
                        erase(target.tags);
                        add_weak(target, path, incoming.views, state.facts);
                        for (auto it = path.rbegin(); it != path.rend(); ++it) {
                            incoming = prefixed(std::move(incoming), *it);
                        }
                        if (!unknown_index(path)) {
                            include(target.scalars, incoming.scalars);
                            include(target.tags, incoming.tags);
                        }
                    });
                } else {
                    // A write through a reference or span reaches the designated
                    // storage: its value gains the stored views (weakly), and so does
                    // the reference's own nested copy.
                    if (!incoming.views.empty()) {
                        write_back(state, access(state, in.place).origins, incoming.views);
                        Path nested;
                        bool through = false;
                        for (auto projection : in.place.projections) {
                            if (projection.kind == ProjectionKind::Dereference ||
                                projection.kind == ProjectionKind::SpanIndex) {
                                if (through) {
                                    break;
                                }
                                through = true;
                                nested.push_back(Selector::deref());
                                if (projection.kind == ProjectionKind::SpanIndex) {
                                    nested.push_back(selector(state, projection));
                                }
                                continue;
                            }
                            nested.push_back(selector(state, projection));
                        }
                        modify(state, in.place.base.value, [&](Value& value) {
                            add_weak(value, nested, incoming.views, state.facts);
                        });
                    }
                    for (auto origin : access(state, in.place).origins) {
                        if ((origin.kind == RootKind::Local || origin.kind == RootKind::Input) &&
                            !has_deref(origin.path)) {
                            auto local =
                                origin.kind == RootKind::Local ? origin.root : origin.root + 1;
                            modify(state, local, [](Value& stored) {
                                stored.scalars.clear();
                                stored.tags.clear();
                            });
                        }
                    }
                }
            }
        }
        for (auto operand : consumed(in)) {
            state.values.erase(operand.value);
            set_live(state.alive, operand.value, false);
        }
        if (in.op == Op::Move || in.op == Op::Drop) {
            state.values.erase(in.place.base.value);
            set_live(state.alive, in.place.base.value, false);
        }
        if (in.result) {
            auto type = function_.locals[in.result.value].type;
            set_live(state.alive, in.result.value, true);
            if (result.scalars.empty() && fact_type(type)) {
                result.scalars.push_back({{}, {Term::symbol(site.definition), {}}});
            }
            if (result.tags.empty() && module_.types[type].kind == TypeKind::Enum) {
                result.tags.push_back({{}, {Term::symbol(site.definition), {}}});
            }
            if (result == Value{}) {
                state.values.erase(in.result.value);
            } else {
                set(state, in.result.value, std::move(result));
            }
        }
        return state;
    }

    // Ordinary local liveness bounds state size. It is deliberately distinct
    // from dependent-view liveness: an implicit descriptor drop is not a view use.
    void save_liveness(Bits& into, const Bits& from) {
        auto before = into.capacity_cells();
        auto charged = std::max(before, from.cells());
        charge_cells(charged - before);
        into = from;
        if (into.capacity_cells() > charged) {
            charge_cells(into.capacity_cells() - charged);
        }
    }
    void local_liveness() {
        charge_cells(function_.locals.size());
        local_slots_.resize(function_.locals.size());
        for (const auto& block : function_.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == Op::Drop) {
                    local_slots_[in.place.base.value] = 1;
                }
            }
        }
        for (uint32_t local = 1; local < function_.locals.size(); ++local) {
            if (local_slots_[local] || !fact_type(function_.locals[local].type) ||
                scalar_demand_.used(LocalId{local})) {
                local_slots_[local] = static_cast<uint32_t>(slot_count_++);
            }
        }
        charge_cells(budget_product(function_.blocks.size(), 6));
        needed_.resize(function_.blocks.size());
        drop_needed_.resize(function_.blocks.size());
        for (size_t b = 1; b < needed_.size(); ++b) {
            auto points = budget_sum(function_.blocks[b].instructions.size(), 1);
            // Empty sets own only their headers/inline word. Charge sparse blocks
            // when storing a set, rather than charging the whole local universe.
            charge_cells(budget_product(points, 2 * sizeof(Bits) / sizeof(uint64_t)));
            needed_[b].resize(points);
            drop_needed_[b].resize(points);
        }
        // Solve only block entries first. Revisiting every instruction table on each
        // fixed-point round multiplies the cost of large straight-line initializers
        // by unrelated loop convergence. These sets contain no diagnostic witnesses.
        std::vector<std::vector<uint32_t>> predecessors(function_.blocks.size());
        std::vector<bool> queued(function_.blocks.size(), true);
        std::deque<uint32_t> queue;
        charge_cells(2 * function_.blocks.size());
        for (uint32_t b = 1; b < function_.blocks.size(); ++b) {
            for (auto target :
                 {function_.blocks[b].terminator.first, function_.blocks[b].terminator.second}) {
                if (target) {
                    charge_cells(1);
                    predecessors[target.value].push_back(b);
                }
            }
            queue.push_front(b);
        }
        size_t scratch_cells = 0;
        auto account_scratch = [&](const Bits& live, const Bits& drops) {
            // Current sets, union temporaries, and the pair returned by scan().
            auto cells =
                budget_product(3, budget_sum(live.capacity_cells(), drops.capacity_cells()));
            if (cells > scratch_cells) {
                charge_cells(cells - scratch_cells);
                scratch_cells = cells;
            }
        };
        auto scan = [&](uint32_t b, bool store) {
            const auto& block = function_.blocks[b];
            Bits live, drops;
            for (auto target : {block.terminator.first, block.terminator.second}) {
                if (target) {
                    step(live.cells() + drops.cells() + needed_[target.value][0].cells() +
                         drop_needed_[target.value][0].cells());
                    live.unite(needed_[target.value][0]);
                    drops.unite(drop_needed_[target.value][0]);
                    account_scratch(live, drops);
                }
            }
            if (block.terminator.value) {
                set_live(live, block.terminator.value.value, true);
            }
            account_scratch(live, drops);
            if (store) {
                save_liveness(needed_[b].back(), live);
                save_liveness(drop_needed_[b].back(), drops);
            }
            for (size_t i = block.instructions.size(); i > 0; --i) {
                const auto& in = block.instructions[i - 1];
                step(1 + in.operands.size() + in.outputs.size() + in.place.projections.size() +
                     live.cells() + drops.cells());
                current_span_ = in.span;
                // Presence is observed only by Drop. Definitions, moves and
                // transfers overwrite it without consulting the old bit.
                for (auto operand : consumed(in)) {
                    set_live(drops, operand.value, false);
                }
                if (in.op == Op::Move || in.op == Op::Drop) {
                    set_live(drops, in.place.base.value, false);
                }
                if (in.result) {
                    set_live(live, in.result.value, false);
                    set_live(drops, in.result.value, false);
                }
                for (auto output : in.outputs) {
                    set_live(live, output.value, false);
                    set_live(drops, output.value, false);
                }
                if (in.op == Op::Store && in.place.base.is_local() &&
                    in.place.projections.empty()) {
                    set_live(live, in.place.base.value, false);
                    set_live(drops, in.place.base.value, false);
                } else if (in.place.base.local() &&
                           (in.op != Op::Drop ||
                            holds_guard(function_.locals[in.place.base.value].type))) {
                    set_live(live, in.place.base.value, true);
                }
                for (auto projection : in.place.projections) {
                    if (projection.index) {
                        set_live(live, projection.index.value, true);
                    }
                }
                for (auto operand : in.operands) {
                    set_live(live, operand.value, true);
                }
                if (in.op == Op::Drop) {
                    set_live(drops, in.place.base.value, true);
                }
                account_scratch(live, drops);
                if (store) {
                    step(live.cells() + drops.cells());
                    save_liveness(needed_[b][i - 1], live);
                    save_liveness(drop_needed_[b][i - 1], drops);
                }
            }
            return std::pair{std::move(live), std::move(drops)};
        };
        while (!queue.empty()) {
            auto b = queue.front();
            queue.pop_front();
            queued[b] = false;
            auto [live, drops] = scan(b, false);
            step(live.cells() + drops.cells());
            if (live != needed_[b][0] || drops != drop_needed_[b][0]) {
                save_liveness(needed_[b][0], live);
                save_liveness(drop_needed_[b][0], drops);
                for (auto previous : predecessors[b]) {
                    if (!queued[previous]) {
                        queued[previous] = true;
                        queue.push_back(previous);
                    }
                }
            }
        }
        for (uint32_t b = 1; b < function_.blocks.size(); ++b) {
            scan(b, true);
        }
    }
    std::pair<std::vector<PointId>::iterator, bool> find_state(std::vector<PointId>& known,
                                                               const State& state) const {
        auto position = std::lower_bound(
            known.begin(), known.end(), state,
            [&](PointId id, const State& value) { return points_[id.value].state < value; });
        return {position, position != known.end() && points_[position->value].state == state};
    }
    void prune(BlockId block, uint32_t instruction, State& state) {
        const auto* demand = scalar_demand_.demand(block, instruction);
        for (auto& [local, id] : state.values.entries) {
            const auto& value = table_[id];
            if (value.scalars.empty()) {
                continue;
            }
            const DemandPaths* paths = nullptr;
            if (demand) {
                if (auto found = demand->find(local); found != demand->end()) {
                    paths = &found->second;
                }
            }
            auto kept = [&](const Datum& datum) {
                return paths && ScalarDemands<Program>::demanded(datum, *paths);
            };
            if (paths && std::all_of(value.scalars.begin(), value.scalars.end(), kept)) {
                continue;
            }
            Value copy = value;
            std::erase_if(copy.scalars, [&](const Datum& datum) { return !kept(datum); });
            id = table_.intern(std::move(copy));
        }
    }
    void normalize_at(BlockId block, uint32_t instruction, State& state) {
        // Retain scalar information only where a later borrow transfer can inspect it.
        // normalize() still closes implications through the old facts, including symbols
        // captured in loan origins after their source local's final scalar use.
        prune(block, instruction, state);
        const auto& needed = needed_[block.value][instruction];
        std::erase_if(state.values.entries, [&](const auto& entry) {
            return !is_live(needed, entry.first) || !entry.second;
        });
        const auto& drops = drop_needed_[block.value][instruction];
        step(state.alive.cells() + drops.cells());
        bool none = state.alive[0];
        state.alive.intersect(drops);
        state.alive[0] = none;
        normalize(state);
        if (conservative_ && state.facts.relations.size() > limits_.facts) {
            // Only the retry may forget path restrictions. Keep every possible
            // loan/owner, normalize before state lookup, and never mistake an
            // inconclusive coarse proof for a borrowing violation.
            step(state.facts.relations.size());
            state.facts.relations.resize(limits_.facts);
            normalize(state);
        }
    }
    bool scalar_only(const Instruction& in) const {
        switch (in.op) {
        case Op::Constant:
        case Op::Unary:
        case Op::Binary:
        case Op::Cast:
            return in.result && !in.place.base && in.place.projections.empty() &&
                   in.outputs.empty() && fact_type(function_.locals[in.result.value].type) &&
                   std::all_of(in.operands.begin(), in.operands.end(), [&](LocalId operand) {
                       return fact_type(function_.locals[operand.value].type);
                   });
        default:
            return false;
        }
    }
    void check_facts(const State& state) {
        auto count = state.facts.relations.size();
        if (count > limits_.facts) {
            exhaust(Resource::Facts, count, limits_.facts);
        }
        report_.max_facts = std::max(report_.max_facts, count);
    }
    PointId point(BlockId block, uint32_t instruction, State state) {
        const bool entry = instruction == 0;
        if (entry && loop_head_[block.value] && !state.facts.affine.empty()) {
            // A relation defined inside this loop is retired when the loop body
            // redefines it; keeping it across the back edge would only unroll one
            // more iteration. Relations from before the loop remain valid throughout.
            std::erase_if(state.facts.affine, [&](const Affine& relation) {
                return relation.result.kind == Term::Kind::Symbol &&
                       relation.result.value < defined_in_.size() &&
                       component_[defined_in_[relation.result.value]] == component_[block.value];
            });
        }
        const auto& instructions = function_.blocks[block.value].instructions;
        for (;;) {
            if (instruction < instructions.size() && instructions[instruction].op == Op::Constant &&
                !local_slots_[instructions[instruction].result.value]) {
                // This constant has no demand, drop, or view. Its transfer would be pruned.
                step();
                ++instruction;
                continue;
            }
            normalize_at(block, instruction, state);
            if (entry || instruction == instructions.size() ||
                !scalar_only(instructions[instruction])) {
                break;
            }
            // Only the forward state changes here. Reverse loan liveness has no view
            // to use or kill, and access checking has no storage to inspect.
            check_facts(state);
            const auto& in = instructions[instruction];
            current_span_ = in.span;
            step();
            state = transfer(std::move(state), in, sites_[block.value][instruction]);
            ++instruction;
        }
        auto& known = states_[block.value][instruction];
        auto [position, found] = find_state(known, state);
        if (found) {
            return *position;
        }
        if (entry && conservative_) {
            auto& merged = merged_[block.value];
            if (!merged || same_provenance(*merged, state)) {
                if (merged) {
                    state = join(*merged, state);
                    normalize(state);
                }
                charge_cells(state_cells(state));
                merged = state;
                std::tie(position, found) = find_state(known, state);
                if (found) {
                    return *position;
                }
            }
        }
        if (entry && loop_head_[block.value] && known.size() >= loop_states) {
            // Branch correlations that differ on every iteration (an interpreter loop
            // switching on an opcode) would add states without end. Past the bound, a
            // loop head continues from the join of the new states instead: it keeps the
            // loans of either and only the facts of both, so its successors cover every
            // path the joined states took. The join only loses facts and gains loans, so
            // the sequence settles.
            auto& widened = widened_[block.value];
            if (widened) {
                state = join(*widened, state);
                normalize(state);
            }
            widened = state;
            std::tie(position, found) = find_state(known, state);
            if (found) {
                return *position;
            }
        }
        if (points_.size() >= limits_.states) {
            exhaust(Resource::States, points_.size(), limits_.states);
        }
        check_facts(state);
        charge_cells(state_cells(state));
        PointId id{static_cast<uint32_t>(points_.size())};
        known.insert(position, id);
        if (report_.detailed) {
            max_variants_ = std::max(max_variants_, known.size());
        }
        points_.push_back({block, instruction, std::move(state), {}, {}});
        ++report_.states;
        return id;
    }
    bool assume(State& state, Scalar condition, bool truth) {
        if (auto known = state.facts.compare(condition.term, Term::constant(truth))) {
            if (!*known) {
                return false;
            }
        }
        if (!state.facts.assume({condition.term, Term::constant(truth), true})) {
            return false;
        }
        if (condition.predicate) {
            auto predicate = *condition.predicate;
            predicate.equal = truth ? predicate.equal : !predicate.equal;
            return state.facts.assume(predicate);
        }
        return true;
    }
    void provenance() {
        point(BlockId{1}, 0, initial_state());
        for (size_t p = 1; p < points_.size(); ++p) {
            step();
            auto block_id = points_[p].block;
            auto index = points_[p].instruction;
            auto state = points_[p].state;
            const auto& block = function_.blocks[block_id.value];
            current_span_ = index < block.instructions.size() ? block.instructions[index].span
                                                              : block.terminator.span;
            std::vector<PointId> next;
            if (index < block.instructions.size()) {
                next.push_back(point(block_id, index + 1,
                                     transfer(std::move(state), block.instructions[index],
                                              sites_[block_id.value][index])));
            } else {
                auto term = block.terminator;
                if (term.kind == TermKind::Jump) {
                    next.push_back(point(term.first, 0, std::move(state)));
                } else if (term.kind == TermKind::Suspend) {
                    next.push_back(point(term.first, 0, state));
                    next.push_back(point(term.second, 0, std::move(state)));
                } else if (term.kind == TermKind::Branch) {
                    auto condition = scalar(value_of(state, term.value.value));
                    for (bool truth : {true, false}) {
                        State branch;
                        if (truth) {
                            branch = state;
                        } else {
                            branch = std::move(state);
                        }
                        if (assume(branch, condition, truth)) {
                            next.push_back(
                                point(truth ? term.first : term.second, 0, std::move(branch)));
                        }
                    }
                }
            }
            points_[p].next = std::move(next);
        }
    }
    // `top` restricts the use to the view at `path` itself, not loans nested below it.
    void use(Live& live, LocalId local, const State& state, SourceSpan span, const Path& path = {},
             bool guards_only = false, bool top = false) const {
        const auto& views = value_of(state, local.value).views;
        for (const auto& edge : views) {
            if (matches(views, edge, path, state.facts) &&
                (!guards_only || loans_[edge.loan.value].guard) &&
                (!top || !has_deref(edge.path, path.size()))) {
                live.record(Slot{local, edge.path}, span);
            }
        }
    }
    void use_place(Live& live, const State& state, const Instruction& in) const {
        if (in.place.base.is_global()) {
            return;
        }
        Path path;
        bool direct = true;
        for (auto projection : in.place.projections) {
            if (projection.kind == ProjectionKind::Dereference ||
                projection.kind == ProjectionKind::SpanIndex) {
                // Using the pointee requires the view itself; continue through its
                // nested loans for the selected component.
                use(live, in.place.base.local(), state, in.span, path, false, true);
                path.push_back(Selector::deref());
                if (projection.kind == ProjectionKind::SpanIndex) {
                    path.push_back(selector(state, projection));
                }
                continue;
            }
            if (projection.kind == ProjectionKind::GuardPayload) {
                use(live, in.place.base.local(), state, in.span, path);
                direct = false;
                break;
            }
            if (projection.kind == ProjectionKind::OwnerPayload) {
                path.push_back(Selector::opaque());
                continue;
            }
            path.push_back(selector(state, projection));
        }
        if (direct && (in.op == Op::Load || in.op == Op::Move || in.op == Op::Address ||
                       in.op == Op::PlaceTag || in.op == Op::SpanCount ||
                       in.op == Op::SpanReborrow || in.op == Op::Drop)) {
            // An implicit drop uses only guards, unless a destructor may use the views.
            auto dropped = cfg::place_type(module_, function_, in.place);
            bool implicit = in.op == Op::Drop && in.drop_mode == DropMode::IfLive &&
                            !destructor_views(dropped) && !destroys_local(dropped);
            use(live, in.place.base.local(), state, in.span, path, implicit);
        }
    }
    static void kill(Live& live, LocalId local) {
        live.erase_if([&](const Live::Entry& entry) { return entry.first.local == local; });
    }
    Live backwards(const Point& point, Live live) const {
        const auto& block = function_.blocks[point.block.value];
        const auto& state = point.state;
        if (point.instruction == block.instructions.size()) {
            if (block.terminator.value) {
                use(live, block.terminator.value, state, block.terminator.span);
            }
            return live;
        }
        const auto& in = block.instructions[point.instruction];
        if (in.result) {
            kill(live, in.result);
        }
        for (auto output : in.outputs) {
            kill(live, output);
        }
        if (in.op == Op::Store && in.place.base.is_local() && in.place.projections.empty()) {
            kill(live, in.place.base.local());
        } else if (in.op == Op::Store && in.place.base.is_local()) {
            Path path;
            bool direct = true;
            for (auto projection : in.place.projections) {
                direct = direct && (projection.kind == ProjectionKind::Field ||
                                    projection.kind == ProjectionKind::Payload ||
                                    projection.kind == ProjectionKind::Index);
                path.push_back(selector(state, projection));
            }
            if (direct) {
                live.erase_if([&](const Live::Entry& entry) {
                    return entry.first.local == in.place.base.local() &&
                           covers(path, entry.first.path, state.facts);
                });
            }
        }
        if (in.op == Op::Move || in.op == Op::Drop) {
            kill(live, in.place.base.local());
        }
        if (in.op == Op::Drop && !is_live(state.alive, in.place.base.value)) {
            return live;
        }
        if (in.place.base) {
            use_place(live, state, in);
        }
        if (in.op != Op::Tag) {
            for (auto operand : in.operands) {
                Path path;
                if (in.op == Op::ExtractPayload) {
                    path.push_back(Selector::member(in.variant));
                }
                use(live, operand, state, in.span, path);
            }
        }
        return live;
    }
    void liveness() {
        std::vector<std::vector<PointId>> predecessors(points_.size());
        std::vector<bool> queued(points_.size(), true);
        std::deque<PointId> work;
        // Provenance numbers points as it discovers them, so successors mostly follow
        // their predecessors: visiting in reverse settles straight-line code in one pass.
        for (uint32_t p = 1; p < points_.size(); ++p) {
            work.push_front(PointId{p});
            for (auto next : points_[p].next) {
                predecessors[next.value].push_back(PointId{p});
            }
        }
        while (!work.empty()) {
            auto id = work.front();
            work.pop_front();
            queued[id.value] = false;
            auto& point = points_[id.value];
            Live after;
            for (auto next : point.next) {
                after.unite(points_[next.value].live);
            }
            auto before = backwards(point, std::move(after));
            step(before.size() + 1);
            // Witness locations do not participate in the fixed point.
            bool changed = before.size() != point.live.size();
            for (const auto& [slot, span] : before) {
                changed |= !point.live.contains(slot);
            }
            if (changed) {
                if (before.size() > point.live.size()) {
                    auto growth = before.size() - point.live.size();
                    charge_cells(growth);
                }
                point.live = std::move(before);
                for (auto previous : predecessors[id.value]) {
                    if (!queued[previous.value]) {
                        queued[previous.value] = true;
                        work.push_back(previous);
                    }
                }
            }
        }
    }
    template <class Action>
    bool access_regions(const std::vector<Origin>& origins, CallAccess binding, bool writable,
                        Action action) {
        if (!binding.callee) {
            return action(origins, writable, SourceSpan{});
        }
        const auto& summary = accesses_[definition(module_, binding.callee).value];
        if (!summary.known) {
            return action(origins, writable, SourceSpan{});
        }
        for (const auto& region : summary.regions) {
            step();
            if (region.source.input != binding.input) {
                continue;
            }
            if (region.source.path.empty()) {
                if (!action(origins, writable && region.writable, region.span)) {
                    return false;
                }
                continue;
            }
            auto selected = origins;
            for (auto& origin : selected) {
                for (auto field : region.source.path) {
                    origin.path.push_back(Selector::member(field));
                }
            }
            if (!action(selected, writable && region.writable, region.span)) {
                return false;
            }
        }
        return true;
    }
    bool conflict(const Point& point, const Access& access, bool writable, SourceSpan span,
                  Diagnostics& diagnostics, bool temporary = false) {
        for (const auto& [slot, witness] : point.live) {
            for (const auto& edge : value_of(point.state, slot.local.value).views) {
                step();
                if (!matches(value_of(point.state, slot.local.value).views, edge, slot.path,
                             point.state.facts)) {
                    continue;
                }
                const auto& loan = loans_[edge.loan.value];
                if ((!writable && !loan.writable) ||
                    (loan.authority && std::find(access.through.begin(), access.through.end(),
                                                 loan.authority) != access.through.end())) {
                    continue;
                }
                // A detached loan also holds the storage rooted at its authority.
                const std::vector<Origin>* held = &loan.origins;
                std::vector<Origin> detached;
                if (loan.detached && loan.authority) {
                    detached = loan.origins;
                    detached.push_back({RootKind::Detached, loan.authority.value, {}, {}});
                    held = &detached;
                }
                bool compatible = access_regions(
                    *held, loan.call_access, loan.writable,
                    [&](const auto& origins, bool borrowed_write, SourceSpan callee_span) {
                        if (!writable && !borrowed_write) {
                            return true;
                        }
                        for (const auto& a : access.origins) {
                            for (const auto& b : origins) {
                                // Shared origins are only read, by the access and the loan.
                                if (!(writable && !a.shared) && !(borrowed_write && !b.shared)) {
                                    continue;
                                }
                                if (!overlaps(a, b, point.state.facts)) {
                                    continue;
                                }
                                if (region_local(a) && !temporary) {
                                    const auto& region = function_.locals[a.root];
                                    bool ends = current_ && current_->op == Op::Drop;
                                    Diagnostic diagnostic{
                                        Severity::Error,
                                        "E0273",
                                        region_label(region.name) +
                                            (ends ? " ends here" : " is reset or changed here") +
                                            (b.shared ? " while a value allocated in it is still "
                                                        "used"
                                                      : " while a borrow of it (a sub-region or "
                                                        "view) is still used"),
                                        span,
                                        {{loan.span, b.shared ? "this value depends on the region"
                                                              : "the borrow begins here"},
                                         {region.span, "the region is declared here"}},
                                        {ends ? "values allocated in a region cannot outlive it: "
                                                "allocate this one in a longer-lived region (a "
                                                "function that declares 'uses region' allocates "
                                                "in its caller's), or copy what you need out "
                                                "before the region ends"
                                              : "reset() forgets every allocation; finish using "
                                                "the region's values before resetting it"},
                                        {}};
                                    if (witness != span && witness.file) {
                                        diagnostic.labels.push_back(
                                            {witness, "it is still used here"});
                                    }
                                    diagnostics.emit(std::move(diagnostic));
                                    return false;
                                }
                                // The tail callee needs this borrow after caller cleanup has ended
                                // its storage.
                                if (writable && witness.file && tail_call_at(witness)) {
                                    diagnostics.emit(
                                        {Severity::Error,
                                         "E0299",
                                         "a tail call argument depends on storage that ends "
                                         "before the call",
                                         span,
                                         {{loan.span, "the borrow begins here"},
                                          {witness, "the tail call still uses it"}},
                                         {"the caller's locals, temporaries and owned parameters "
                                          "end before 'become' transfers to the callee; pass "
                                          "views of storage the caller itself borrowed"},
                                         {}});
                                    return false;
                                }
                                bool holder = b.shared && a.kind == RootKind::Local &&
                                              a.root < function_.locals.size() &&
                                              owning(function_.locals[a.root].type) && !temporary;
                                Diagnostic diagnostic{
                                    Severity::Error,
                                    "E0211",
                                    holder ? "'" + function_.locals[a.root].name +
                                                 "' is dropped, replaced or moved here while a "
                                                 "view of its value is still used"
                                    : temporary
                                        ? "a borrowed temporary is destroyed here while a view of "
                                          "it is still needed"
                                    : writable
                                        ? "mutation or lifetime end conflicts with a live borrow"
                                        : "read conflicts with a live exclusive borrow",
                                    span,
                                    {{loan.span, loan.gpu      ? "GPU work is submitted here"
                                                 : loan.thread ? "scoped thread starts here"
                                                 : loan.future
                                                     ? "this future borrows its argument here"
                                                 : loan.guard    ? "resource guard is acquired here"
                                                 : loan.writable ? "exclusive borrow begins here"
                                                                 : "shared borrow begins here"}},
                                    {loan.gpu
                                         ? "a pending GPU submission keeps the borrows its encoder "
                                           "captured until it is waited on or dropped"
                                     : loan.thread ? "the scoped thread keeps its captured borrows "
                                                     "until it is "
                                                     "joined or its handle is dropped"
                                     : loan.future ? "a future keeps its borrowed arguments until "
                                                     "it completes or "
                                                     "is dropped; await or drop it first"
                                     : loan.guard
                                         ? "the guard keeps this storage alive until drop; drop it "
                                           "before ending the storage lifetime"
                                         : "the view is still needed; move this access after its "
                                           "last dependent use"},
                                    {}};
                                if (temporary) {
                                    diagnostic.notes.push_back(
                                        "a borrowed computed value lives until the end of its "
                                        "statement; bind it with 'let' to keep it alive longer");
                                }
                                if (holder) {
                                    diagnostic.notes = {
                                        "a Local owns its value: dropping, replacing or moving it "
                                        "destroys or may destroy the value, so finish using views "
                                        "of it first"};
                                }
                                if (witness != span && witness.file) {
                                    diagnostic.labels.push_back(
                                        {witness,
                                         loan.gpu ? "the submission is waited on or dropped here"
                                         : loan.thread ? "the thread is joined here"
                                         : loan.future ? "the future is still used here"
                                         : loan.guard
                                             ? "guard use or cleanup keeps the dependency live"
                                             : "this dependent use keeps the borrow live"});
                                }
                                if (callee_span.file && loan.call_access.callee) {
                                    diagnostic.labels.push_back(
                                        {callee_span, "callee accesses this input region"});
                                }
                                diagnostics.emit(std::move(diagnostic));
                                return false;
                            }
                        }
                        return true;
                    });
                if (!compatible) {
                    return true;
                }
            }
        }
        return false;
    }
    bool check_return(const Point& point, Diagnostics& diagnostics) {
        auto term = function_.blocks[point.block.value].terminator;
        if (term.kind != TermKind::Return || !term.value || !type_cache_.scoped(function_.result)) {
            return true;
        }
        const auto& contract = function_.borrow_contract;
        const auto& returned = value_of(point.state, term.value.value).views;
        if (function_.disjoint_result || iterator_state(module_.types, function_.result)) {
            for (size_t a = 0; a < returned.size(); ++a) {
                for (size_t b = a + 1; b < returned.size(); ++b) {
                    step();
                    const auto& left = loans_[returned[a].loan.value];
                    const auto& right = loans_[returned[b].loan.value];
                    if (returned[a].path == returned[b].path || left.top || right.top ||
                        (!left.writable && !right.writable)) {
                        continue;
                    }
                    for (const auto& x : left.origins) {
                        for (const auto& y : right.origins) {
                            step();
                            if (x.kind != RootKind::Raw && y.kind != RootKind::Raw &&
                                overlaps(x, y, point.state.facts)) {
                                diagnostics.emit({Severity::Error,
                                                  "E0211",
                                                  "iterator result components may alias an "
                                                  "exclusive borrow",
                                                  term.span,
                                                  {},
                                                  {"iterator values and next() results must carry "
                                                   "disjoint mutable views"},
                                                  {}});
                                return false;
                            }
                        }
                    }
                }
            }
        }
        for (const auto& edge : returned) {
            const auto& loan = loans_[edge.loan.value];
            const auto& inputs = contract.inputs_for(members(edge.path));
            for (const auto& origin : loan.origins) {
                // Storage a Local holds lives as long as that Local's own origins, which
                // every loan drawn from it carries too.
                if (origin.kind == RootKind::Detached) {
                    continue;
                }
                bool allowed = false, storage_of_views = false, referents_only = false;
                for (const auto& input : inputs) {
                    if (origin.kind != RootKind::Input || input.input != origin.root ||
                        input.path.size() > origin.path.size()) {
                        continue;
                    }
                    bool matches = true;
                    for (size_t i = 0; i < input.path.size(); ++i) {
                        matches &= origin.path[i].kind == Selector::Kind::Field &&
                                   origin.path[i].field == input.path[i];
                    }
                    if (!matches) {
                        continue;
                    }
                    const auto& parameter = function_.parameters[input.input];
                    auto type = borrow_source_type(module_.types, parameter.type, input);
                    bool referent = has_deref(origin.path, input.path.size());
                    bool candidate = true;
                    if (contract.referents_only(input)) {
                        candidate = referent;
                        referents_only = true;
                    } else if (!contract.lends_storage(input) &&
                               parameter.convention != Convention::Owned &&
                               (type_cache_.addressable(type) ||
                                (!input.path.empty() && type_cache_.scoped(type))) &&
                               !scoped_owner(module_.types, type)) {
                        bool top = loan.top && !has_deref(edge.path);
                        candidate = top ? !referent : referent;
                    }
                    storage_of_views |= !candidate;
                    allowed |= candidate;
                }
                bool raw = origin.kind == RootKind::Raw && function_.unsafe &&
                           std::any_of(inputs.begin(), inputs.end(), [&](auto input) {
                               return module_.types[function_.parameters[input.input].type].kind ==
                                      TypeKind::Pointer;
                           });
                if (allowed || raw) {
                    continue;
                }
                if (region_local(origin)) {
                    const auto& region = function_.locals[origin.root];
                    diagnostics.emit(
                        {Severity::Error,
                         "E0273",
                         "the returned value lives in " + region_label(region.name) +
                             ", which ends when this function returns",
                         term.span,
                         {{loan.span, "the value is allocated here"},
                          {region.span, "the region is declared here"}},
                         {"declare 'uses region' and allocate with 'region.new(...)' (or take "
                          "the region as a parameter and declare the result 'from' it), so the "
                          "caller's region holds the value"},
                         {}});
                    return false;
                }
                std::vector<std::string> notes{
                    "return a view of the named 'from' inputs; local storage cannot outlive this "
                    "function"};
                if (storage_of_views) {
                    notes = {referents_only
                                 ? "a ViewIterator result must borrow externally captured data, "
                                   "not the iterator's fields or owned allocations"
                             : loan.top && !has_deref(edge.path)
                                 ? "a view of the input's storage may be returned, but this one "
                                   "designates what the input's views reach; return it from a "
                                   "'consuming' method or take the aggregate by value"
                                 : "a borrowed aggregate of views may lend what its views "
                                   "reach, not its own storage"};
                }
                if (!contract.components.empty()) {
                    std::string names;
                    for (auto input : inputs) {
                        names += (names.empty() ? "" : ", ") +
                                 function_.parameters[input.input].name + input.suffix();
                    }
                    notes.insert(notes.begin(),
                                 "this result component is declared to depend only on " +
                                     (names.empty() ? std::string("no input") : names));
                }
                if (origin.kind == RootKind::Input && origin.root < function_.parameters.size()) {
                    const auto& input = function_.parameters[origin.root];
                    bool region_input = input.name == "evidence.region";
                    bool only_region =
                        !inputs.empty() &&
                        std::all_of(inputs.begin(), inputs.end(), [&](const auto& declared) {
                            return declared.input < function_.parameters.size() &&
                                   function_.parameters[declared.input].name == "evidence.region";
                        });
                    if (region_input) {
                        notes.insert(notes.begin(),
                                     "this value lives in the caller's region: add 'region' to "
                                     "'from', as 'from (region, ...)'");
                    } else if (only_region) {
                        notes.insert(notes.begin(),
                                     "under 'uses region' a result without 'from' depends on the "
                                     "region alone; write 'from (region, " +
                                         input.name + ")' to return a view of '" + input.name +
                                         "' too");
                    }
                }
                Diagnostic diagnostic{Severity::Error,
                                      "E0218",
                                      "returned view does not depend solely on the declared inputs",
                                      term.span,
                                      {{loan.span, "this borrow supplies the returned view"}},
                                      std::move(notes),
                                      {}};
                if (origin.kind == RootKind::Local) {
                    diagnostic.labels.push_back(
                        {function_.locals[origin.root].span, "local storage is declared here"});
                } else if (origin.kind == RootKind::Global) {
                    diagnostic.labels.push_back({module_.globals[origin.root].span,
                                                 "global storage is not a declared input"});
                }
                diagnostics.emit(std::move(diagnostic));
                return false;
            }
        }
        return true;
    }
    // A generator's frame may move between resumes (unlike a polled future's), and
    // its locals move with it; so may a Yield<T> function's, held by one. A view of a frame
    // local must not be needed after a yield; views of borrowed parameters, globals and heap
    // storage stay valid.
    bool check_suspension(const Point& point, Diagnostics& diagnostics) {
        const auto& term = function_.blocks[point.block.value].terminator;
        if (term.kind != TermKind::Suspend || point.block.value == 1 || !function_.coroutine ||
            !coroutine_policy(function_.coroutine->kind).movable) {
            return true;
        }
        for (const auto& [slot, witness] : point.live) {
            for (const auto& edge : value_of(point.state, slot.local.value).views) {
                step();
                if (!matches(value_of(point.state, slot.local.value).views, edge, slot.path,
                             point.state.facts)) {
                    continue;
                }
                const auto& loan = loans_[edge.loan.value];
                for (const auto& origin : loan.origins) {
                    if (origin.kind != RootKind::Local) {
                        continue;
                    }
                    Diagnostic diagnostic{
                        Severity::Error,
                        "E0231",
                        "a borrow of a frame local is still needed after this suspension",
                        term.span,
                        {{loan.span, "the borrow begins here"}},
                        {"a suspended frame may move with its locals: a generator's between "
                         "next() calls, or a frame whose request is being answered",
                         "iterate with 'consume' or by index, or borrow a parameter instead"},
                        {}};
                    if (witness.file && witness != term.span && witness != loan.span) {
                        diagnostic.labels.push_back({witness, "and is used again here"});
                    }
                    diagnostics.emit(std::move(diagnostic));
                    return false;
                }
            }
        }
        return true;
    }
    bool check_storage_sinks(const std::vector<Origin>& targets, const Edges& incoming,
                             const Instruction& in, Diagnostics& diagnostics) {
        for (const auto& target : targets) {
            // A shared origin is borrowed for its lifetime, never written through.
            if ((target.kind != RootKind::Local && target.kind != RootKind::Input) ||
                target.shared) {
                continue;
            }
            for (const auto& edge : incoming) {
                const auto& loan = loans_[edge.loan.value];
                for (const auto& origin : loan.origins) {
                    bool self = target.kind == RootKind::Local && origin.kind == RootKind::Local &&
                                origin.root == target.root && !has_deref(origin.path);
                    bool escapes = target.kind == RootKind::Input &&
                                   !(origin.kind == RootKind::Input && has_deref(origin.path)) &&
                                   !(origin.kind == RootKind::Raw && function_.unsafe);
                    if (!self && !escapes) {
                        continue;
                    }
                    Diagnostic diagnostic{
                        Severity::Error,
                        self ? "E0233" : "E0232",
                        self ? "scoped storage cannot hold a view of its own storage"
                             : "this view cannot be stored into storage the caller lent",
                        in.span,
                        {{loan.span, "the stored view borrows here"}},
                        {self ? "the view would dangle or alias when the storage is replaced "
                                "or moved; keep the viewed value in separate storage"
                              : "borrowed input storage may receive only views that inputs "
                                "passed by value or already reach; a borrowing parameter's own "
                                "storage or a local ends with this call"},
                        {}};
                    if (origin.kind == RootKind::Local && origin.root < function_.locals.size()) {
                        diagnostic.labels.push_back(
                            {function_.locals[origin.root].span, "this storage is declared here"});
                    }
                    diagnostics.emit(std::move(diagnostic));
                    return false;
                }
            }
        }
        return true;
    }
    // Views stored into storage a caller lent (a by-reference parameter or what its
    // views reach) must outlive this call: they may come only from what inputs reach
    // (E0232). No scoped storage may hold a view of its own storage (E0233).
    bool check_sinks(const Point& point, const Instruction& in, Diagnostics& diagnostics) {
        const auto& state = point.state;
        Edges incoming;
        if (in.op == Op::Store && in.place.base.is_local()) {
            incoming = value_of(state, in.operands[0].value).views;
            if (incoming.empty()) {
                return true;
            }
            return check_storage_sinks(access(state, in.place).origins, incoming, in, diagnostics);
        } else {
            auto transfers = absorption(state, in);
            if (transfers.empty()) {
                return true;
            }
            for (const auto& transfer : transfers) {
                include(incoming, transfer.incoming);
            }
            // gpu.Batch passed by reference: a deferred sink. A batch inside a by-value
            // argument (a closure capturing it) is not: uses through such a reference are
            // E0610 where they happen.
            bool deferred = false;
            std::set<LoanId> own;
            for (auto operand : in.operands) {
                const auto& views = value_of(state, operand.value).views;
                auto batch = std::find_if(views.begin(), views.end(), [&](const Edge& edge) {
                    const auto& loan = loans_[edge.loan.value];
                    return edge.path.empty() && loan.writable && loan.top && deferred_target(loan);
                });
                if (batch == views.end()) {
                    continue;
                }
                deferred = true;
                // Only the encoding closure and functions it passes the batch to may record
                // into it: a nested encoder holding it by reference could record views that
                // only the nested submission pins.
                const auto& loan = loans_[batch->loan.value];
                for (const auto& origin : loan.origins) {
                    if (has_deref(origin.path)) {
                        diagnostics.emit(
                            {Severity::Error,
                             "E0610",
                             "a gpu.Batch reached through a reference cannot record dispatches",
                             in.span,
                             {{loan.span, "the batch is borrowed here"}},
                             {"pass the batch itself (`&batch`) to helper functions; a batch "
                              "cannot be captured or stored"},
                             {}});
                        return false;
                    }
                }
                for (const auto& edge : views) {
                    own.insert(edge.loan);
                }
            }
            if (deferred) {
                Edges carried;
                for (const auto& edge : incoming) {
                    if (!own.contains(edge.loan)) {
                        carried.push_back(edge);
                    }
                }
                if (!check_deferred(in, carried, diagnostics)) {
                    return false;
                }
            }
            for (const auto& transfer : transfers) {
                if (!deferred_target(*transfer.target) &&
                    !check_storage_sinks(transfer.target->origins, transfer.incoming, in,
                                         diagnostics)) {
                    return false;
                }
            }
        }
        return true;
    }
    // Views passed along with a gpu.Batch may be encoded into it, and batched dispatches run
    // after the encoding closure returns. So each must view storage reached through an input's
    // views (the closure's captures, views passed by value), which the pending submission
    // pins; never a local, a guard's payload or a by-reference parameter's own storage (E0610).
    bool check_deferred(const Instruction& in, const Edges& incoming, Diagnostics& diagnostics) {
        for (const auto& edge : incoming) {
            const auto& loan = loans_[edge.loan.value];
            for (const auto& origin : loan.origins) {
                if ((origin.kind == RootKind::Input && has_deref(origin.path)) ||
                    (origin.kind == RootKind::Raw && function_.unsafe)) {
                    continue;
                }
                Diagnostic diagnostic{
                    Severity::Error,
                    "E0610",
                    "a batched dispatch argument must view storage that outlives the encoding "
                    "closure",
                    in.span,
                    {{loan.span, "this view borrows storage that ends before the dispatch runs"}},
                    {"batched dispatches run after the encoding closure returns, when its locals, "
                     "guards and by-reference parameters are gone",
                     "capture buffers in the closure's capture list (`[x = borrow xs]`, "
                     "`[y = inout ys]`) and pass views to helpers by value"},
                    {}};
                auto local = origin.kind == RootKind::Local   ? origin.root
                             : origin.kind == RootKind::Input ? origin.root + 1
                                                              : 0;
                if (local && local < function_.locals.size()) {
                    diagnostic.labels.push_back({function_.locals[local].span,
                                                 origin.kind == RootKind::Local
                                                     ? "this storage is declared here"
                                                     : "this parameter's storage is only lent "
                                                       "for the call"});
                }
                diagnostics.emit(std::move(diagnostic));
                return false;
            }
        }
        return true;
    }
    bool check_call_access(Point& point, const Access& access, CallAccess binding, bool writable,
                           SourceSpan span, Diagnostics& diagnostics) {
        if (!binding.callee) {
            return !conflict(point, access, writable, span, diagnostics);
        }
        return access_regions(access.origins, binding, writable,
                              [&](const auto& origins, bool writes, SourceSpan callee_span) {
                                  struct Restore {
                                      Diagnostics& diagnostics;
                                      size_t size;
                                      ~Restore() {
                                          diagnostics.context_labels.resize(size);
                                      }
                                  } restore{diagnostics, diagnostics.context_labels.size()};
                                  if (callee_span.file) {
                                      diagnostics.context_labels.push_back(
                                          {callee_span, "callee accesses this input region"});
                                  }
                                  return !conflict(point, Access{origins, access.through}, writes,
                                                   span, diagnostics);
                              });
    }
    bool edge_writes(const Edges& views, const Edge& edge) const {
        const auto& loan = loans_[edge.loan.value];
        if (!loan.writable || !loan.detached || !has_deref(edge.path)) {
            return loan.writable;
        }
        auto first = std::find_if(edge.path.begin(), edge.path.end(), [](const Selector& part) {
            return part.kind == Selector::Kind::Deref;
        });
        Path above(edge.path.begin(), first);
        for (const auto& other : views) {
            if (other.path == above && !loans_[other.loan.value].writable) {
                return false;
            }
        }
        return true;
    }
    // Narrowing one receiver may not legalize overlapping separately passed
    // arguments. Preserve the existing argument alias contract using full origins.
    bool check_call_arguments(const Point& point, const Instruction& in, Diagnostics& diagnostics) {
        bool restricted = false;
        for (auto operand : in.operands) {
            for (const auto& edge : value_of(point.state, operand.value).views) {
                restricted |= bool(loans_[edge.loan.value].call_access.callee);
            }
        }
        if (!restricted) {
            return true;
        }
        for (size_t a = 0; a < in.operands.size(); ++a) {
            for (size_t b = a + 1; b < in.operands.size(); ++b) {
                for (const auto& x : value_of(point.state, in.operands[a].value).views) {
                    const auto& left = loans_[x.loan.value];
                    for (const auto& y : value_of(point.state, in.operands[b].value).views) {
                        const auto& right = loans_[y.loan.value];
                        if ((!left.writable && !right.writable) ||
                            (!left.call_access.callee && !right.call_access.callee)) {
                            continue;
                        }
                        for (const auto& from : left.origins) {
                            for (const auto& to : right.origins) {
                                step();
                                // Shared origins (a region) never exclude one another.
                                if (!(left.writable && !from.shared) &&
                                    !(right.writable && !to.shared)) {
                                    continue;
                                }
                                if (overlaps(from, to, point.state.facts)) {
                                    diagnostics.emit(
                                        {Severity::Error,
                                         "E0211",
                                         "call arguments overlap an exclusive borrow",
                                         in.span,
                                         {{left.span, "one argument borrows here"},
                                          {right.span, "the overlapping argument borrows here"}},
                                         {"pass disjoint fields instead of overlapping whole and "
                                          "part arguments"},
                                         {}});
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
        }
        return true;
    }
    bool check_accesses(Point& point, Diagnostics& diagnostics) {
        const auto& block = function_.blocks[point.block.value];
        if (point.instruction == block.instructions.size()) {
            return check_suspension(point, diagnostics);
        }
        const auto& in = block.instructions[point.instruction];
        const auto& state = point.state;
        if (in.op == Op::Drop && !is_live(state.alive, in.place.base.value)) {
            return true;
        }
        current_ = &in;
        if (!check_sinks(point, in, diagnostics)) {
            return false;
        }
        auto check = [&](const Access& access, bool writable) {
            return !conflict(point, access, writable, in.span, diagnostics);
        };
        switch (in.op) {
        case Op::Load:
        case Op::PlaceTag:
            return check(access(state, in.place), false);
        case Op::Drop:
            if (in.place.base.is_local() && in.place.projections.empty() &&
                function_.locals[in.place.base.value].name.starts_with("$borrow")) {
                return !conflict(point, access(state, in.place), true, in.span, diagnostics, true);
            }
            return check(access(state, in.place), true);
        case Op::Move:
        case Op::Store:
        case Op::CoroutinePoll:
            return check(access(state, in.place), true);
        case Op::SpanReborrow: {
            Access source;
            loan_access(source, place_value(state, in.place).views);
            return check(source,
                         module_.types.span(function_.locals[in.result.value].type).writable);
        }
        case Op::Address: {
            const auto& site = sites_[point.block.value][point.instruction];
            auto source = access(state, in.place);
            auto type = cfg::place_type(module_, function_, in.place);
            // Views held by addressed storage are reborrowed unchanged beneath the new
            // reference; only the storage itself is accessed.
            if (type_cache_.scoped(type) && !type_cache_.addressable(type)) {
                loan_access(source, place_value(state, in.place).views);
            }
            return site.leaves.empty() ||
                   check_call_access(point, source, in.call_access, site.leaves[0].second.writable,
                                     in.span, diagnostics);
        }
        case Op::Call:
            if (!check_call_arguments(point, in, diagnostics)) {
                return false;
            }
            for (auto operand : in.operands) {
                for (const auto& edge : value_of(state, operand.value).views) {
                    const auto& loan = loans_[edge.loan.value];
                    Access through;
                    loan_access(through, Edges{edge});
                    if (!check_call_access(point, through, loan.call_access,
                                           edge_writes(value_of(state, operand.value).views, edge),
                                           in.span, diagnostics)) {
                        return false;
                    }
                }
            }
            break;
        case Op::Raw:
        case Op::DynamicCall:
        case Op::CallableConsume:
        case Op::IndirectCall:
        case Op::DynamicBorrow:
        case Op::DynamicUpcast:
        case Op::SpanFromArray:
        case Op::StorageSpan:
        case Op::GuardAcquire:
        case Op::StorageAllocate:
        case Op::StorageAllocateZeroed:
        case Op::StorageCount:
        case Op::StorageCapacity:
        case Op::StorageAllocator:
        case Op::StorageAppend:
        case Op::StoragePop:
        case Op::StoragePopFront:
        case Op::StorageMove:
        case Op::StorageTruncate:
        case Op::StorageAppendBytes:
        case Op::StorageExtendUninit:
        case Op::SpanSplit:
        case Op::SpanReadOnly:
        // Assembly reads or writes what a span operand views, as a call taking it would.
        case Op::Asm:
            for (auto operand : in.operands) {
                for (const auto& edge : value_of(state, operand.value).views) {
                    Access through;
                    loan_access(through, Edges{edge});
                    if (!check(through, edge_writes(value_of(state, operand.value).views, edge))) {
                        return false;
                    }
                }
            }
            break;
        default:
            break;
        }
        return true;
    }

    void loops() {
        auto count = function_.blocks.size();
        component_.assign(count, 0);
        loop_head_.assign(count, false);
        std::vector<uint32_t> index(count, 0), low(count, 0), stack;
        std::vector<bool> on_stack(count);
        uint32_t next = 1, components = 1;
        auto successors = [&](uint32_t b) {
            std::vector<uint32_t> result;
            const auto& term = function_.blocks[b].terminator;
            for (auto target : {term.first, term.second}) {
                if (target) {
                    result.push_back(target.value);
                }
            }
            return result;
        };
        for (uint32_t root = 1; root < count; ++root) {
            if (index[root]) {
                continue;
            }
            std::vector<std::pair<uint32_t, size_t>> frames{{root, 0}};
            index[root] = low[root] = next++;
            stack.push_back(root);
            on_stack[root] = true;
            while (!frames.empty()) {
                step();
                auto& [block, position] = frames.back();
                auto next_blocks = successors(block);
                if (position < next_blocks.size()) {
                    auto target = next_blocks[position++];
                    if (!index[target]) {
                        index[target] = low[target] = next++;
                        stack.push_back(target);
                        on_stack[target] = true;
                        frames.push_back({target, 0});
                    } else if (on_stack[target]) {
                        low[block] = std::min(low[block], index[target]);
                    }
                    continue;
                }
                auto done = block;
                frames.pop_back();
                if (!frames.empty()) {
                    low[frames.back().first] = std::min(low[frames.back().first], low[done]);
                }
                if (low[done] == index[done]) {
                    uint32_t member = 0;
                    do {
                        member = stack.back();
                        stack.pop_back();
                        on_stack[member] = false;
                        component_[member] = components;
                    } while (member != done);
                    ++components;
                }
            }
        }
        for (uint32_t b = 1; b < count; ++b) {
            for (auto target : successors(b)) {
                if (component_[target] == component_[b]) {
                    loop_head_[target] = true;
                }
            }
        }
        defined_in_.assign(next_definition_, 0);
        for (uint32_t b = 1; b < sites_.size(); ++b) {
            for (const auto& site : sites_[b]) {
                defined_in_[site.definition.value] = b;
            }
        }
    }
    void affine_candidates() {
        auto count = function_.locals.size();
        affine_candidate_.assign(count, false);
        std::vector<bool> stored(count);
        bool changed = true;
        auto mark = [&](LocalId local) {
            if (local && !affine_candidate_[local.value]) {
                affine_candidate_[local.value] = true;
                changed = true;
            }
        };
        for (size_t b = 1; b < function_.blocks.size(); ++b) {
            for (const auto& in : function_.blocks[b].instructions) {
                for (auto projection : in.place.projections) {
                    if (projection.kind == ProjectionKind::Index ||
                        projection.kind == ProjectionKind::SpanIndex) {
                        mark(projection.index);
                    }
                }
                if (in.op == Op::Binary &&
                    (in.binary == Binary::Equal || in.binary == Binary::NotEqual)) {
                    mark(in.operands[0]);
                    mark(in.operands[1]);
                }
            }
        }
        while (changed) {
            changed = false;
            for (size_t b = 1; b < function_.blocks.size(); ++b) {
                for (const auto& in : function_.blocks[b].instructions) {
                    step();
                    bool whole = in.place.base.is_local() && in.place.projections.empty();
                    if (in.op == Op::Binary &&
                        (in.binary == Binary::Add || in.binary == Binary::Subtract) &&
                        affine_candidate_[in.result.value]) {
                        mark(in.operands[0]);
                        mark(in.operands[1]);
                    } else if ((in.op == Op::Load || in.op == Op::Move) && whole && in.result &&
                               affine_candidate_[in.result.value] && !stored[in.place.base.value]) {
                        stored[in.place.base.value] = true;
                        changed = true;
                    } else if (in.op == Op::Store && whole && stored[in.place.base.value]) {
                        mark(in.operands[0]);
                    }
                }
            }
        }
    }

  public:
    Engine(const Program& module, const Function& function, const std::vector<Summary>& summaries,
           const std::vector<AccessSummary>& accesses,
           const std::vector<RetentionSummary>& retentions, Limits limits, Report& report,
           FunctionId function_id, TypeCache<Program>& type_cache, bool conservative = false)
        : module_(module), function_(function), function_id_(function_id), summaries_(summaries),
          accesses_(accesses), retentions_(retentions), limits_(limits), report_(report),
          type_cache_(type_cache), scalar_demand_(module, function), conservative_(conservative) {}
    void build() {
        ++report_.functions;
        check_cancelled(limits_.cancel);
        stage_ = Stage::Sites;
        initialize_sites();
        current_span_ = function_.span;
        stage_ = Stage::Loops;
        loops();
        stage_ = Stage::Affine;
        affine_candidates();
        stage_ = Stage::Demand;
        scalar_demand_.build([&](size_t count) { step(count); },
                             [&](size_t count) { charge_cells(count); }, limits_.cancel);
        stage_ = Stage::Locals;
        local_liveness();
        stage_ = Stage::Provenance;
        current_span_ = function_.span;
        provenance();
        std::vector<std::vector<std::vector<PointId>>>().swap(states_);
        std::vector<std::optional<State>>().swap(widened_);
        std::vector<std::optional<State>>().swap(merged_);
        std::vector<std::vector<Bits>>().swap(needed_);
        std::vector<std::vector<Bits>>().swap(drop_needed_);
        scalar_demand_.release();
    }
    void record() {
        if (!report_.detailed) {
            return;
        }
        FunctionReport entry{function_id_, points_.size() - 1, max_variants_, work_,
                             cells_,       loans_.size() - 1};
        if (report_slot_ == SIZE_MAX) {
            report_slot_ = report_.per_function.size();
            report_.per_function.push_back(entry);
        } else {
            report_.per_function[report_slot_] = entry;
        }
    }
    RetentionSummary retention_summary() {
        stage_ = Stage::Summaries;
        current_span_ = function_.span;
        if (function_.external || function_.blocks.size() < 2 || function_.coroutine ||
            function_.unsafe || !function_.partition_summary) {
            return {};
        }
        // These operations do not yet have retention transfer contracts. Never
        // infer absence of retention from missing provenance facts.
        for (const auto& block : function_.blocks) {
            for (const auto& in : block.instructions) {
                step();
                switch (in.op) {
                case Op::Drop:
                case Op::Store:
                    // Replacing or destroying a resource may run code that is
                    // not represented by the ordinary store/call transfers.
                    if (type_cache_.needs_drop(cfg::place_type(module_, function_, in.place))) {
                        return {};
                    }
                    break;
                case Op::Constant:
                case Op::Load:
                case Op::Move:
                case Op::Unary:
                case Op::Binary:
                case Op::LaneUnary:
                case Op::LaneBinary:
                case Op::Cast:
                case Op::Call:
                case Op::FunctionAddress:
                case Op::IndirectCall:
                case Op::DynamicBorrow:
                case Op::DynamicErase:
                case Op::DynamicUpcast:
                case Op::DynamicCall:
                case Op::CallableConsume:
                case Op::SpanFromArray:
                case Op::SpanSplit:
                case Op::SpanReadOnly:
                case Op::SpanReborrow:
                case Op::SpanCount:
                case Op::StorageAppend:
                case Op::StorageMove:
                case Op::Construct:
                case Op::ArrayRepeat:
                case Op::Variant:
                case Op::Tag:
                case Op::PlaceTag:
                case Op::ExtractPayload:
                case Op::Unpack:
                case Op::Address:
                case Op::Print:
                case Op::Assert:
                case Op::Trap:
                    break;
                default:
                    return {};
                }
            }
        }
        std::set<RetentionPair> pairs;
        auto record = [&](const std::vector<Origin>& targets, const Edges& incoming) {
            if (incoming.empty()) {
                return true;
            }
            for (const auto& target : targets) {
                step();
                if (target.shared || target.kind == RootKind::Local) {
                    continue;
                }
                // Detached allocations and raw/global sinks need a separate
                // escape contract. Keep them conservative for now.
                if (target.kind != RootKind::Input) {
                    return false;
                }
                for (const auto& edge : incoming) {
                    for (const auto& source : loans_[edge.loan.value].origins) {
                        step();
                        if (source.kind != RootKind::Input || !has_deref(source.path)) {
                            return false;
                        }
                        if (pairs.insert({target.root, source.root}).second) {
                            charge_cells(1);
                            if (pairs.size() > 128) {
                                return false;
                            }
                        }
                    }
                }
            }
            return true;
        };
        // Union every reachable store, including stores overwritten before return.
        // Exit-state liveness pruning must not hide an externally visible store.
        for (size_t p = 1; p < points_.size(); ++p) {
            step();
            const auto& point = points_[p];
            const auto& block = function_.blocks[point.block.value];
            if (point.instruction == block.instructions.size()) {
                continue;
            }
            const auto& in = block.instructions[point.instruction];
            if (in.op == Op::Store) {
                if (!record(access(point.state, in.place).origins,
                            value_of(point.state, in.operands[0].value).views)) {
                    return {};
                }
            } else {
                for (const auto& transfer : absorption(point.state, in)) {
                    if (deferred_target(*transfer.target) ||
                        !record(transfer.target->origins, transfer.incoming)) {
                        return {};
                    }
                }
            }
        }
        return {true, {pairs.begin(), pairs.end()}};
    }
    Summary summary() {
        stage_ = Stage::Summaries;
        current_span_ = function_.span;
        Summary result;
        if (!function_.partition_summary) {
            return result;
        }
        bool first = true;
        for (size_t p = 1; p < points_.size(); ++p) {
            const auto& point = points_[p];
            const auto& block = function_.blocks[point.block.value];
            if (point.instruction != block.instructions.size() ||
                block.terminator.kind != TermKind::Return || !block.terminator.value) {
                continue;
            }
            const auto& edges = value_of(point.state, block.terminator.value.value).views;
            // An absent Optional/Result payload cannot invalidate a partition of
            // populated returns: there are no loans at this return site.
            if (edges.empty()) {
                continue;
            }
            Summary proven;
            for (size_t a = 0; a < edges.size(); ++a) {
                for (size_t b = a + 1; b < edges.size(); ++b) {
                    step();
                    auto left = loans_[edges[a].loan.value], right = loans_[edges[b].loan.value];
                    if (edges[a].path == edges[b].path || left.guard || right.guard ||
                        (!left.writable && !right.writable) || left.origins.empty() ||
                        right.origins.empty()) {
                        continue;
                    }
                    bool disjoint = true;
                    for (const auto& x : left.origins) {
                        for (const auto& y : right.origins) {
                            disjoint &= x.kind != RootKind::Raw && y.kind != RootKind::Raw &&
                                        !overlaps(x, y, point.state.facts);
                        }
                    }
                    if (disjoint) {
                        proven.push_back({edges[a].path, edges[b].path});
                    }
                }
            }
            canonical(proven);
            if (first) {
                result = std::move(proven);
                first = false;
            } else {
                std::erase_if(result, [&](const auto& pair) {
                    return !std::binary_search(proven.begin(), proven.end(), pair);
                });
            }
        }
        return result;
    }
    bool check(Diagnostics& diagnostics) {
        stage_ = Stage::Contracts;
        current_span_ = function_.span;
        for (size_t p = 1; p < points_.size(); ++p) {
            auto& point = points_[p];
            if (point.instruction == function_.blocks[point.block.value].instructions.size() &&
                !check_return(point, diagnostics)) {
                return false;
            }
        }
        stage_ = Stage::Liveness;
        liveness();
        stage_ = Stage::Contracts;
        for (size_t p = 1; p < points_.size(); ++p) {
            if (!check_accesses(points_[p], diagnostics)) {
                return false;
            }
        }
        return true;
    }
};
} // namespace yugo::cfg::borrow
#endif
