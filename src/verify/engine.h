#ifndef YUGO_VERIFY_ENGINE_H
#define YUGO_VERIFY_ENGINE_H
#include "lean/printer.h"
#include "logic.h"
#include "runs.h"
#include "yugo/frontend.h"
#include <array>
#include <optional>
#include <set>

namespace yugo::proof {
struct TraversalDepth {
    unsigned& depth;
    explicit TraversalDepth(unsigned& value) : depth(value) {
        if (++depth > 256) {
            throw std::length_error("verification traversal nesting exceeds 256");
        }
    }
    ~TraversalDepth() {
        --depth;
    }
};
using logic::SortId;
using logic::TermId;
struct Projection {
    enum class Kind { Field, Index, Payload, Elements, Column } kind = Kind::Field;
    uint32_t field = 0;
    TermId index;
    bool operator==(const Projection&) const = default;
};
struct Target {
    uint32_t root = 0;
    std::vector<Projection> path;
    TermId guard;
};
struct Value {
    TypeId type;
    TermId term;
    std::vector<Target> targets;
    TermId offset, count;
    std::vector<Value> components;
};
struct State {
    TermId path;
    std::map<uint32_t, Value> values, ghosts;
    // Synthetic region and payload storage may exist on only one incoming branch.
    std::map<uint32_t, TermId> region_presence;
    std::map<uint32_t, TermId> consumed;
    bool live = true;
};
struct UnsupportedProof : std::runtime_error {
    SourceSpan span;
    UnsupportedProof(SourceSpan span, std::string reason)
        : std::runtime_error(std::move(reason)), span(span) {}
};
enum class Encoding { Integer, Bits };
struct Declined : std::runtime_error {
    using std::runtime_error::runtime_error;
};
// One obligation site in generation order, including goals already true (which create no
// obligation): the two encodings of a function pair their obligations by these sites.
struct Site {
    std::string kind, description;
    SourceSpan span;
    int64_t obligation = -1; // index in the obligations, -1 when the goal was true
    bool operator==(const Site& other) const {
        return kind == other.kind && description == other.description &&
               span.file == other.span.file && span.begin == other.span.begin &&
               span.end == other.span.end;
    }
};
struct Root {
    TypeId type;
    uint32_t parameter = 0;
};
struct Obligation {
    VerificationObligation report;
    TermId formula;
    bool consistency = false;
    TermId path, goal;
};
struct LeanGoal {
    std::string text;
    std::string error;
    bool resource = false;
    std::vector<lean::Binder> binders;
    bool allocation_cases = false;
};
struct Generation {
    FunctionVerification report;
    std::vector<SolverQuery> queries;
    std::string lean_declarations;
    std::vector<LeanGoal> lean_goals;
    lean::Vocabulary vocabulary;
    enum class Level : uint8_t { None, Wrapping, Bitwise };
    std::vector<Site> sites;
    std::vector<Level> bit_level;
    std::vector<bool> mixed;
    // The function ran an asm block: goals about the values it computed try the bit-vector
    // encoding first, even where that encoding mixes in integer offsets.
    bool asm_block = false;
};
struct Contract {
    unsigned& depth;
    explicit Contract(unsigned& value) : depth(value) {
        ++depth;
    }
    ~Contract() {
        --depth;
    }
};
class Generator {
    Compilation& c_;
    Program& p_;
    FunctionId id_;
    const VerificationOptions& options_;
    const std::set<uint32_t>& recursive_group_;
    const std::set<uint32_t>& available_specs_;
    const std::map<uint32_t, uint32_t>& spec_groups_;
    const Encoding encoding_;
    logic::Context logic_;
    std::map<uint32_t, SortId> sorts_;
    std::map<uint32_t, TermId> sizes_;
    // Only the function's generic brands have a single count for the entire invocation.
    // A block-local brand can acquire a different count each time its block executes.
    std::map<uint32_t, TermId> extent_counts_;
    TermId extent_count(sem::TypeId brand) const;
    Value input_span(sem::TypeId type, uint32_t parameter, std::string prefix, State& state);
    sem::Substitution type_substitution_;
    sem::Substitution summary_substitution_;
    std::map<uint32_t, Root> roots_;
    // The backing store is shared by every copy of a descriptor. Positive identities
    // denote caller storage. Negative identities are private to a verification root.
    struct RawPointer {
        TermId id, at, low, end, base, live, writable;
    };
    struct RawBinding {
        Target location;
        TypeId element;
        TermId base;
        bool scalar;
    };
    struct RawRange {
        RawPointer pointer;
        TermId count;
    };
    TypeId pointer_model_;
    static constexpr size_t binding_limit = 128;
    struct RawAllocation {
        TermId id, size, alignment;
        bool manual;
        SourceSpan span;
    };
    std::vector<RawAllocation> allocations_;
    TermId system_allocator_;
    uint32_t heap_ = 0, initialized_ = 0, active_ = 0;
    TermId raw_owned(TermId id);
    TermId raw_alive(RawPointer pointer, const State& state);
    void raw_mark(uint32_t root, TermId index, TermId flag, State& state);
    Value raw_allocate(TypeId type, TermId size, TermId alignment, TermId success, State& state,
                       SourceSpan span, bool manual);
    void raw_borrows(const std::vector<Value>& arguments, const std::vector<RawRange>& ranges,
                     State& state, SourceSpan span);
    void raw_public(const Value& value, TermId guard, State& state, SourceSpan span);
    void raw_return(const Value& result, State& state, SourceSpan span);
    void raw_drop(uint32_t root, State& state);
    void raw_local_only(SourceSpan span);
    void raw_storage_call(const cfg::Instruction& in, Value& result, State& state, bool bytes,
                          bool release);
    std::vector<RawBinding> bindings_;
    std::vector<RawRange> raw_frame_;
    bool pointer_type(TypeId type) const;
    TypeId pointer_model();
    RawPointer unpack_pointer(const Value& value);
    Value pack_pointer(TypeId type, RawPointer pointer);
    Value null_pointer(TypeId type);
    void raw_inputs(State& state);
    TermId raw_valid(const Value& value);
    TermId raw_key(RawPointer pointer);
    TermId raw_address(RawPointer pointer);
    TermId raw_bounds(RawPointer pointer, TermId count, const State& state);
    TermId raw_initialized(RawPointer pointer, TermId count, State& state);
    TermId raw_separate(RawRange first, RawRange second);
    RawRange raw_range(const Expression& expression, State& state, const State& old);
    Value raw_expression(const Expression& expression, State& state, const State& old);
    void raw_havoc(RawRange range, State& state, SourceSpan span, bool check);
    Value raw_location(const cfg::Place& source, TypeId type, State& state, SourceSpan span);
    Value raw_base(const Value& view, TypeId type, State& state, SourceSpan span);
    TypeId raw_word(TermId count);
    Value raw_window(RawPointer pointer, TermId count, State& state, SourceSpan span, bool writing,
                     bool bulk = false);
    std::optional<Value> raw_deref(const cfg::Place& place, State& state, SourceSpan span);
    Value raw_access(const Value& pointer, TypeId type, const Value* replacement, State& state,
                     SourceSpan span, cfg::RawOp operation = cfg::RawOp{});
    std::optional<Value> raw_call(const sem::Function& target, const cfg::Instruction& in,
                                  State& state, const cfg::Function<sem::TypeId>& body);
    bool raw_primitive(const cfg::Instruction& in, State& state, Value& result);
    enum class RegionKind { Fixed, Growable, Sub };
    struct Region {
        RegionKind kind;
        // Growable regions keep their first chunk on reset. Fixed regions lend backing.
        TermId first_capacity;
        uint32_t parent = 0;
        uint32_t backing_root = 0;
        std::vector<Target> backing;
    };
    struct RegionChunk {
        TermId cursor, capacity, alignment, next_capacity;
        TermId enabled, frozen;
        TermId identity;
        // Pack only for the symbolic state so its normal joins merge each term.
        Value pack() const;
        static RegionChunk unpack(const Value& chunk);
    };
    struct LoopRegions {
        State incoming;
        std::map<uint32_t, TermId> varying_cursors;
        std::map<uint32_t, TermId> varying_vectors;
        std::map<uint32_t, TermId> growing_vectors;
        std::map<uint32_t, TermId> replaced_vector_buffers;
    };
    struct LocalVector {
        Value data;
        TermId count, capacity, end, chunk;
        Value pack() const;
        static LocalVector unpack(const Value& value);
    };
    std::map<uint32_t, Region> regions_;
    // Each payload token names a separate logical location in its region.
    std::map<uint32_t, uint32_t> region_payloads_;
    std::set<uint32_t> local_vectors_;
    std::map<uint32_t, sem::TypeId> local_columns_;
    bool carries_vector_growth_ = false;
    std::vector<std::array<TermId, 4>> allocation_cases_;
    uint64_t next_chunk_ = 0;
    uint32_t fresh_ = 0, next_root_ = 0;
    std::vector<Obligation> obligations_;
    std::set<uint32_t> bitwise_terms_;
    std::set<std::string> assumptions_;
    std::vector<Site> sites_;
    std::vector<TermId> axioms_;
    std::vector<uint32_t> visited_;
    uint32_t visit_epoch_ = 0;
    void collect_symbols(TermId root, std::set<std::string>& symbols);
    std::vector<TermId> conjuncts(TermId root) const;
    std::array<TermId, 3> split_paths(TermId first, TermId second);
    struct BranchGuard {
        TermId condition;
        bool flipped = false; // `condition` holds on the second path instead
    };
    std::optional<BranchGuard> branch_guard(TermId first, TermId second) const;
    State entry_;
    std::vector<TermId> entry_measure_;
    std::map<std::pair<uint32_t, std::vector<uint32_t>>, std::string> instances_;
    std::map<uint32_t, unsigned> instance_counts_;
    unsigned generic_instances_ = 0;
    std::set<std::string> installed_specs_;
    std::map<uint32_t, Value> local_overrides_, old_overrides_;
    Value result_;
    bool defining_spec_ = false;
    // Keep the function symbols used by explicit trigger patterns.
    unsigned expanded_specs_ = 0;
    std::optional<std::set<uint32_t>> triggered_specs_;
    const std::set<uint32_t>& triggered_specs();
    bool expandable(FunctionId target, TypeId result, const std::vector<Value>& arguments);
    std::map<uint32_t, bool> quantified_specs_;
    bool quantified_body(FunctionId spec);
    std::map<uint32_t, uint32_t> fuel_;
    struct DefiningFuel {
        uint32_t group;
        TermId variable;
    };
    std::optional<DefiningFuel> defining_fuel_;
    bool literal_ = false;
    bool pattern_ = false;
    unsigned callee_contract_ = 0;
    std::set<uint32_t> unfolded_;
    std::set<std::string> hidden_, linked_;
    std::set<uint32_t> revealed_;
    unsigned literal_instances_ = 0, literal_root_ = 0, ghost_depth_ = 0;
    unsigned evaluation_depth_ = 0;
    unsigned value_depth_ = 0;
    unsigned view_depth_ = 0;
    std::map<uint32_t, bool> observable_;
    std::set<uint32_t> sharing_;
    std::set<uint32_t> views_visiting_;
    Function& function() {
        return p_.functions[id_.value];
    }
    [[noreturn]] void unsupported(SourceSpan span, std::string message) {
        throw UnsupportedProof(span, std::move(message));
    }
    TypeId native(sem::TypeId type);
    sem::TypeId native_type(TypeId type) const;
    TypeId instantiate(TypeId type);
    TypeId instantiate(TypeId type, const sem::Substitution& substitution);
    bool inhabited(sem::TypeId type, std::set<uint32_t>& visiting, unsigned depth = 0);
    bool stored_views(sem::TypeId type, unsigned depth = 0);
    bool region_local(sem::TypeId type) const;
    std::optional<RegionKind> region_kind(sem::TypeId type) const;
    sem::TypeId local_vector_element(sem::TypeId type) const;
    bool shared_owner(sem::TypeId type) const {
        const auto& types = c_.semantics.types;
        return type && types[type].kind == sem::TypeKind::Owner &&
               cfg::shared_family(types.owner(type).kind);
    }
    // Read spans can be snapshots because borrow rules freeze their contents. Writable
    // views and views inside arrays or Storage still require descriptor/target models.
    bool mutable_views(sem::TypeId type, unsigned depth = 0);
    TypeId stored_type(sem::TypeId field);
    Value stored(sem::TypeId field, TermId term);
    TermId stored_term(const Value& value, sem::TypeId field, const State* state, SourceSpan span);
    // A read span over a snapshot sequence: it views an immutable root of its own, one per
    // snapshot term. Detached roots are outside every State (nothing writes them).
    struct Detached {
        Value elements;
        TermId sequence;
    };
    std::map<uint32_t, Detached> detached_;
    std::map<uint32_t, uint32_t> detached_roots_;
    static constexpr uint32_t detached_base = 0x80000000u;
    Value detach(TypeId span, TermId sequence);
    std::vector<sem::TypeId> type_arguments(const Expression& call);
    sem::Substitution bindings(FunctionId function, const std::vector<sem::TypeId>& arguments);
    std::string instance(FunctionId function, const std::vector<sem::TypeId>& arguments);
    void witnesses(const std::vector<sem::ParameterId>& generics,
                   const std::vector<sem::Argument>& arguments, SourceSpan span);
    void inherit_generics(const Function& witness, const sem::Substitution& arguments);
    TypeId element_type(TypeId type);
    SortId sort(TypeId type);
    std::string constructor(TypeId type, uint32_t variant = 0) const;
    std::string selector(TypeId type, uint32_t field, uint32_t variant = 0) const;
    TermId number(uint64_t value) {
        return logic_.number(value);
    }
    TermId integer(std::string value) {
        return logic_.number(std::move(value));
    }
    TermId truth(bool value) {
        return logic_.truth(value);
    }
    TermId op(std::string name, TermId a, TermId b) {
        return logic_.app(std::move(name), logic::Context::integer, {a, b});
    }

    TermId compare(std::string name, TermId a, TermId b) {
        return logic_.app(std::move(name), logic::Context::boolean, {a, b});
    }
    TermId fresh(TypeId type, std::string prefix = "v", bool bound = false);
    TermId range(TypeId type, TermId term);
    TermId valid(Value value);
    TermId valid_stored(sem::TypeId field, TermId term);
    bool invariants_enabled_ = true;
    std::map<uint32_t, bool> has_invariants_;
    bool has_invariants(sem::TypeId type, unsigned depth = 0);
    TermId invariant_of(FunctionId invariant, TermId self);
    TermId invariants(const Value& value, SourceSpan span);
    Value arbitrary(TypeId type, State& state, std::string prefix = "v", bool bound = false);
    Value havoc_parts(const Value& value, State& state);
    Value merge_value(TermId condition, const Value& first, const Value& second);
    State merge(const State& first, const State& second);
    Value field(const Value& value, uint32_t index, SourceSpan span);
    Value column(const Value& rows, uint32_t field);
    Target indexed(Target target, TermId index);
    void havoc_span(const Value& span, State& state, SourceSpan source, bool check_frame);
    Value columns_view(const cfg::Instruction& in, bool writable, bool growable, State& state,
                       const cfg::Function<sem::TypeId>& body);
    Value column_access(const cfg::Instruction& in, bool writable, State& state,
                        const cfg::Function<sem::TypeId>& body);
    std::optional<Value> growable_columns_call(const sem::Function& target,
                                               const cfg::Instruction& in, State& state,
                                               const cfg::Function<sem::TypeId>& body);
    std::optional<Value> region_call(const sem::Function& target, const cfg::Instruction& in,
                                     State& state, const cfg::Function<sem::TypeId>& body);
    std::optional<Value> local_vector_call(const sem::Function& target, const cfg::Instruction& in,
                                           State& state, const cfg::Function<sem::TypeId>& body);
    Value open_local_vector(TypeId result, sem::TypeId element, const Value& receiver,
                            RegionKind kind, TermId capacity, bool fallible, State& state,
                            SourceSpan span, bool columns = false);
    std::pair<TermId, TermId> local_column_bytes(sem::TypeId row, TermId capacity, SourceSpan span);
    TermId reserve_local_columns(uint32_t owner, LocalVector& vector, sem::TypeId row,
                                 TermId minimum, TermId guard, State& state, SourceSpan span,
                                 bool initial = false);
    TypeLayout local_vector_layout(sem::TypeId element, SourceSpan span);
    TermId reserve_local_vector(uint32_t owner, LocalVector& vector, TermId minimum,
                                TypeLayout element, TermId guard, State& state, SourceSpan span,
                                bool single_append = false);
    void replace_local_vector_data(uint32_t owner, LocalVector& vector, Value elements,
                                   TermId guard, State& state);
    LocalVector observe_local_vector(const Value& handle, State& state, SourceSpan span);
    void select_loop_local_vectors(const std::set<TermId>& observed,
                                   const std::set<TermId>& capacities, LoopRegions& summary,
                                   const State& state);
    void abstract_loop_local_vectors(LoopRegions& summary, State& state, SourceSpan span);
    std::array<TermId, 3> loop_vector_bounds(const LocalVector& entry, const LocalVector& current,
                                             const RegionChunk& parent, uint64_t stride);
    void loop_local_vector_step(uint32_t root, const Value& before, const Value& after,
                                const LoopRegions& summary, State& state, SourceSpan span);
    TermId region_le(TermId a, TermId b);
    TermId region_equal(TermId a, TermId b);
    TermId vector_bytes(TermId count, uint64_t stride);
    void check_region_context(SourceSpan span);
    TermId region_guard(const State& state, TermId present, TermId selected);
    uint32_t region_root(Value value, TermId presence, State& state);
    TermId region_selected(TermId token, uint32_t root);
    TermId region_max(TermId first, TermId second);
    std::optional<uint64_t> region_constant(TermId term) const;
    TermId region_add(TermId a, TermId b);
    std::pair<TermId, TermId> region_fit(const RegionChunk& chunk, TermId size, uint32_t alignment);
    std::pair<RegionChunk, TermId> advance_region(RegionChunk chunk, TermId size,
                                                  uint32_t alignment, TermId guard = {},
                                                  std::array<TermId, 2>* outcomes = nullptr);
    Value open_growable_region(TypeId result, bool fallible, const Value& capacity, State& state,
                               SourceSpan span);
    uint32_t open_sub_region(uint32_t parent, RegionChunk chunk, TermId guard, State& state,
                             SourceSpan span);
    void thaw_region(uint32_t parent, TermId guard, State& state, SourceSpan span);
    void reset_region(uint32_t root, TermId guard, State& state, SourceSpan span);
    void forget_region_payloads(uint32_t root, TermId guard, State& state);
    void release_regions(const Value& value, sem::TypeId type, TermId guard, State& state,
                         SourceSpan span);
    void check_region_targets(const std::vector<Target>& targets, State& state, SourceSpan span);
    std::vector<Target> referents(const Value& value, State& state, SourceSpan span);
    void forget_region_backing(uint32_t region, TermId guard, State& state, SourceSpan span);
    TermId region_remaining(const Value& region, State& state, SourceSpan span);
    void havoc_loop_region_backing(State& state, SourceSpan span);
    void abstract_loop_regions(const Loop& loop, LoopRegions& regions, State& state);
    std::array<TermId, 4> loop_chunk_bounds(const RegionChunk& entry, const RegionChunk& current,
                                            RegionKind kind);
    TermId region_loop_equal(const Value& before, const Value& after);
    void region_loop_step(const LoopRegions& regions, State& outgoing, SourceSpan span);
    TypeId storage_model(TypeId type);
    Value index(const Value& value, TermId index, State& state, SourceSpan span);
    Value construct(TypeId type, const std::vector<Value>& values, uint32_t variant = 0,
                    const State* state = nullptr, SourceSpan span = {});
    Value get(const State& state, const Target& target, SourceSpan span);
    Value read(const State& state, const std::vector<Target>& targets, SourceSpan span);
    Value update(Value value, const std::vector<Projection>& path, size_t position,
                 Value replacement, const State& state, SourceSpan span);
    struct Footprint {
        uint32_t parameter = 0;
        std::vector<Projection> path;
        bool fields_only = true;
    };
    Footprint footprint(ExprId clause, State& state, const State& old);
    std::map<uint32_t, Footprint> entry_footprints_;
    void write(State& state, const std::vector<Target>& targets, Value value, SourceSpan span,
               bool check_frame = true);
    TermId frame(const Target& target, State& state);
    std::vector<Target> place(const cfg::Place& place, State& state, SourceSpan span);
    TermId count(const Value& value);
    bool observable_drop(sem::TypeId type, unsigned depth = 0);
    TermId drop_condition(const Value& value, sem::TypeId type, SourceSpan span,
                          unsigned depth = 0);
    TermId alive(const State& state, uint32_t local);
    bool unmodeled_drop_ = false;
    void drop(State& state, uint32_t local, const Value& value, sem::TypeId type, SourceSpan span);
    Value storage_field(const Value& storage, uint32_t field);
    Value storage(TypeId type, TermId elements, TermId offset, TermId count, TermId capacity,
                  TermId allocator);
    void storage_operation(const cfg::Instruction& instruction, State& state,
                           const cfg::Function<sem::TypeId>& body, Value& result);
    TermId copied_elements(TypeId element, TermId slots, TermId at, TermId source, TermId start,
                           TermId count);
    void raw(const cfg::Instruction& instruction, State& state,
             const cfg::Function<sem::TypeId>& body, Value& result);
    TermId valid_utf8(const Value& bytes, State& state, SourceSpan span);
    static bool read_only_raw(cfg::RawOp operation) {
        return operation == cfg::RawOp::Prefetch || operation == cfg::RawOp::PrefetchWrite ||
               operation == cfg::RawOp::StringBytes || operation == cfg::RawOp::StringCount ||
               operation == cfg::RawOp::BytesPointer || operation == cfg::RawOp::BytesCount ||
               operation == cfg::RawOp::AnchoredReadSpan || operation == cfg::RawOp::SliceRead ||
               (operation >= cfg::RawOp::BytesEqual && operation <= cfg::RawOp::CountUtf8Leads) ||
               operation == cfg::RawOp::ByteGroup || operation == cfg::RawOp::ByteGroupHigh;
    }
    std::set<std::string> callable_symbols_, function_addresses_;
    TermId stable(const Value& callee);
    TermId callable_condition(bool ensures, const Value& callee,
                              const std::vector<Value>& arguments, const Value* result,
                              State& state, SourceSpan span, bool through_callmut);
    Value callable_call(const cfg::Instruction& instruction, State& state, bool indirect);
    Value function_address(const cfg::Instruction& instruction, TypeId type, SourceSpan span);
    Value snapshot(const Value& value, State& state, SourceSpan span);
    TermId equality(const Value& first, const Value& second, State& state, SourceSpan span);
    Value unary(TokenKind operation, Value value, State& state, SourceSpan span, bool checked);
    Value binary(TokenKind operation, Value a, Value b, State& state, SourceSpan span,
                 bool checked);
    Value normalize(Value value, State& state, SourceSpan span, bool checked);
    Value cast(Value value, TypeId target, State& state, SourceSpan span, bool checked = true);
    bool bits() const {
        return encoding_ == Encoding::Bits;
    }
    // Set once the function has run an asm block. Its goals over a literal range of lanes
    // are then proved one lane at a time: a solver handles sixteen small bit-vector goals
    // far better than one goal quantified over the lane index.
    bool asm_seen_ = false;
    bool require_lanes(State& state, TermId goal, const std::string& kind, SourceSpan span,
                       const std::string& description);
    // The same for a goal `forall v. P(v)` that reads memory a block has stored into at
    // offsets that are not literals: one obligation for each value of v that selects a stored
    // element, and one for every other value.
    bool require_cases(State& state, TermId goal, const std::string& kind, SourceSpan span,
                       const std::string& description);
    // An obligation of a function with an asm block, split as above where it applies.
    void asm_obligation(State& state, TermId goal, const std::string& kind, SourceSpan span,
                        const std::string& description);
    // The model of a structured asm block (asm.cpp): its result value.
    Value asm_block(const cfg::Instruction& in, State& state,
                    const cfg::Function<sem::TypeId>& body);
    std::map<uint32_t, unsigned> widths_;
    std::set<std::string> bit_signatures_;
    SortId bit_sort(unsigned width);
    unsigned width(TermId term) const; // 0 unless a bit-vector term
    TermId bit_literal(unsigned width, __int128 value);
    TermId bit_app(const std::string& operation, SortId result, std::vector<TermId> arguments);
    bool is_signed(TypeId type) const;
    TermId integer_term(const Value& value);
    TermId coerce(const Value& value, SortId target);
    std::optional<TermId> lifted(TermId term, TypeId type, SortId target);
    bool lift_operands(TokenKind operation, Value& a, Value& b);
    TermId compare_values(TokenKind operation, const Value& a, const Value& b);
    TermId bit_range(TypeId type, TermId term);
    Value bit_unary(TokenKind operation, Value value, State& state, SourceSpan span, bool checked);
    Value bit_binary(TokenKind operation, Value a, Value b, State& state, SourceSpan span,
                     bool checked);
    Value bit_cast(Value value, TypeId target, State& state, SourceSpan span, bool checked);
    // Comparisons of type-parameter values (bounded by a closed numeric protocol) in a
    // generic proof: an uninterpreted relation per sort and operator, related by nothing,
    // so the proof holds for every instantiation's own order.
    bool opaque_ordered(TypeId type) const;
    TermId opaque_order(TokenKind operation, const Value& a, const Value& b);
    std::optional<Value> bit_count_call(const sem::Function& target, const cfg::Instruction& in,
                                        State& state, const cfg::Function<sem::TypeId>& body);
    TermId widened(const Value& value, unsigned to);
    static unsigned signed_width(__int128 constant);
    Value wide_binary(TokenKind operation, Value a, Value b, State& state, SourceSpan span);
    [[noreturn]] void decline(std::string reason) {
        throw Declined(std::move(reason));
    }
    void require(State& state, TermId goal, std::string kind, SourceSpan span,
                 std::string description);
    void add_obligation(State& state, TermId goal, std::string kind, SourceSpan span,
                        std::string description, bool consistency = false);
    TermId axiomatized(TermId formula);
    Value evaluate(ExprId expression, State& state, const State& old);
    std::vector<TermId> measure(const std::vector<ExprId>& expressions, State& state,
                                const State& old);
    void decreases(State& state, const std::vector<TermId>& before,
                   const std::vector<TermId>& after, SourceSpan span);
    void ghost(StmtId statement, State& state, const State& old,
               std::vector<std::pair<TermId, Value>>* returns = nullptr);
    void install_spec(FunctionId function, const std::vector<sem::TypeId>& arguments);
    bool fueled(uint32_t spec) const;
    SortId fuel_sort();
    TermId fuel_term(uint32_t amount);
    std::optional<__int128> integer_constant(TermId term) const;
    std::optional<bool> boolean_constant(TermId term) const;
    void unfold_literal(FunctionId target, const std::vector<sem::TypeId>& types,
                        const std::vector<Value>& arguments);
    TermId hidden(FunctionId target, const std::vector<sem::TypeId>& types,
                  const std::vector<TermId>& arguments);
    void link(FunctionId target, const std::vector<sem::TypeId>& types);
    void reveal_opaque(FunctionId target);
    Value logical_call(const Expression& expression, State& state, const State& old);
    Value triggered(ExprId id, const Program::Trigger& trigger, State& state, const State& old);
    State inputs();
    State initial();
    void postconditions(State& state, Value result);
    void instruction(const cfg::Instruction& instruction, State& state,
                     const cfg::Function<sem::TypeId>& body);
    Value call(const cfg::Instruction& instruction, State& state,
               const cfg::Function<sem::TypeId>& body);
    bool derived_equality(sem::TypeId type, sem::FunctionId requirement, unsigned depth = 0);
    std::string summary_problem(cfg::FunctionId signature);
    Value view_result(cfg::FunctionId signature, const std::vector<Value>& arguments, State& state,
                      SourceSpan span);
    void executable(State state);
    void logical(State state);
    void contract(State state);
    bool entered_ = false;
    uint32_t concrete_fuel_ = 0;
    void enter();
    Value parameter_value(const State& state, uint32_t parameter);
    void leaf_terms(const Value& value, const runs::Shape& shape, runs::Leaf& leaf,
                    const runs::Extents& extents, std::vector<runs::Leaf>& leaves,
                    std::vector<TermId>& terms);
    void input_leaves(const State& state, const runs::Signature& signature,
                      const runs::Extents& extents, std::vector<runs::Leaf>& leaves,
                      std::vector<TermId>& terms);
    TermId extent_pins(const State& state, const runs::Signature& signature,
                       const runs::Extents& extents, unsigned slack);
    TermId literal(const std::string& decimal);
    Value concrete(const runs::Shape& shape, const runs::Concrete& value);
    TermId pin(const State& state, const runs::Signature& signature, const runs::Input& input);
    void observe_writes(State& state, const runs::Signature& signature,
                        const runs::Observation& observation);
    SolverQuery value_query(std::string id, TermId formula, const std::vector<TermId>& terms);

  public:
    Generator(Compilation& compilation, FunctionId id, const VerificationOptions& options,
              const std::set<uint32_t>& recursive_group, const std::set<uint32_t>& available_specs,
              const std::map<uint32_t, uint32_t>& spec_groups,
              Encoding encoding = Encoding::Integer)
        : c_(compilation), p_(compilation.proofs), id_(id), options_(options),
          recursive_group_(recursive_group), available_specs_(available_specs),
          spec_groups_(spec_groups), encoding_(encoding), logic_(options.limits.terms) {}
    Generation run(bool builtin_solver = false);
    Generation lemma_statement(std::string_view name);
    std::vector<runs::Leaf> leaves(const runs::Signature& signature, const runs::Extents& extents);
    SolverQuery sample(const runs::Signature& signature, const runs::Extents& extents,
                       const std::vector<std::optional<std::string>>& hints);
    SolverQuery replay_extents(const runs::Signature& signature, size_t index, unsigned limit);
    SolverQuery replay_leaves(const runs::Signature& signature, size_t index,
                              const runs::Extents& extents);
    Generation check(const runs::Signature& signature,
                     const std::vector<runs::Observation>& observations,
                     std::vector<std::pair<size_t, size_t>>& ranges);
};
std::vector<std::vector<FunctionId>> dependency_groups(Compilation& compilation);
std::vector<std::pair<sem::FunctionId, sem::FunctionId>>
contract_witnesses(const Compilation& compilation, sem::ParameterId parameter,
                   sem::TypeId argument);
} // namespace yugo::proof
#endif
