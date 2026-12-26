#ifndef YUGO_COLLECT_INTERNAL_H
#define YUGO_COLLECT_INTERNAL_H
#include "identities.h"
#include "yugo/cfg/scoped.h"
#include "yugo/frontend.h"
#include <array>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <unordered_set>

namespace yugo::detail {
inline bool nested_kind(NodeKind kind) {
    return kind == NodeKind::Struct || kind == NodeKind::Enum || kind == NodeKind::Protocol;
}
std::string simd_shape_problem(sem::Types& types, sem::TypeId type);
std::string group_tile_problem(uint64_t rows, uint64_t columns, uint64_t stride);
cfg::MatrixRole matrix_role(const sem::Types& types, sem::TypeId type);

class Collector {
    Compilation& c_;
    sem::Module& sem_;
    sem::FunctionId function_;
    struct Scope : std::unordered_map<uint32_t, uint32_t> {
        std::unordered_map<uint32_t, NodeId> constants;
        std::unordered_map<uint32_t, NodeId> builders;
        std::unordered_map<uint32_t, NodeId> rows;
    };
    std::vector<Scope> scopes_;
    struct PathAlias {
        std::string path;
        Atom atom, root;
    };
    std::vector<PathAlias> path_aliases_;
    struct EvidenceScope {
        sem::ProtocolId effect;
        sem::TypeId handler;
        sem::EvidenceSource source;
        bool writable = false;
        NodeId binding;
        int32_t declared = -1;
        int32_t capture = -1;
        sem::ParameterId row = {};
        sem::TypeId owner = {};
        bool region = false;
    };
    std::vector<EvidenceScope> evidence_scopes_;
    std::vector<bool> evidence_used_;
    // (function << 32 | effect) pairs already reported as E0700.
    std::unordered_set<uint64_t> missing_evidence_;
    std::unordered_map<uint32_t, sem::TypeId> records_;
    std::unordered_map<uint32_t, sem::TypeId> enums_;
    std::unordered_map<std::string, sem::FunctionId> methods_;
    std::unordered_map<std::string, sem::TypeId> type_names_;
    std::unordered_map<uint32_t, NodeId> type_declarations_;
    std::unordered_map<std::string, sem::ProtocolId> protocol_names_;
    std::unordered_map<std::string, uint32_t> function_symbols_, global_symbols_;
    size_t indexed_functions_ = 1, indexed_globals_ = 0;
    TypeIdentities identities_{c_};
    std::unordered_map<std::string, uint32_t> symbol_ordinals_;
    std::unordered_map<uint32_t, uint32_t> closure_ordinals_, closure_counts_;
    std::unordered_set<std::string> derived_symbols_;
    std::string declaration_symbol(const std::string& qualified_name);
    uint32_t closure_ordinal(sem::FunctionId owner, NodeId literal);
    std::string derived_symbol(std::string symbol);
    std::vector<sem::ParameterId> generic_context_;
    sem::Substitution expansion_substitutions_;
    std::unordered_map<std::string, sem::FunctionId> expanded_functions_;
    // Clones of the same source in different specializations share one entry.
    std::map<SourceSpan, size_t> expansion_bytes_;
    std::vector<sem::ParameterId> expansion_parameters_;
    std::vector<sem::ParameterId> declared_parameters_;
    sem::TypeId self_type_;
    bool headers_complete_ = false;
    std::unordered_set<uint32_t> signature_done_, active_signatures_;
    std::unordered_set<uint32_t> nominal_done_, active_nominals_;
    struct Constraint {
        sem::ParameterId parameter;
        sem::Argument argument;
        NodeId where;
        bool conformance = false;
    };
    std::vector<Constraint> pending_constraints_;
    std::vector<std::pair<sem::TypeId, NodeId>> pending_dynamic_types_;
    std::unordered_set<uint32_t> contextual_types_;
    uint32_t provide_expansions_ = 0;
    std::unordered_set<uint32_t> extent_binders_;
    struct ExtentHidden {
        bool make = false, checked = false, index = false;
        sem::TypeId brand;
        bool writable = false;
    };
    std::unordered_map<uint32_t, ExtentHidden> extent_hidden_;
    std::vector<std::pair<sem::FunctionId, NodeId>> pending_default_handlers_;
    // `@reference(f)` attributes, resolved once every signature exists.
    std::vector<std::pair<sem::FunctionId, NodeId>> pending_references_;
    struct GpuVariant {
        NodeId attribute;
        sem::FunctionId function;
        std::string selector;
        unsigned rank = 0;
    };
    std::vector<GpuVariant> gpu_variants_;
    void gpu_target_attribute(NodeId attribute, sem::Function& function);
    void resolve_gpu_targets();
    bool gpu_helper(const sem::Function& function, NodeId where);
    std::string gpu_signature_difference(const sem::Function& first, const sem::Function& other);
    std::unordered_set<uint32_t> checked_dynamic_types_;
    unsigned unsafe_depth_ = 0;
    // Resolving a sym operand: the one place a naked code block may be named.
    bool sym_operand_ = false;
    struct LoopFrame {
        Atom label;
        NodeId loop;
        bool used = false;
        bool breaks = false;
    };
    std::vector<LoopFrame> loops_;
    unsigned expression_depth_ = 0;
    unsigned constant_context_ = 0;
    unsigned query_context_ = 0;
    // Typed member initializer recipes are checked once, then evaluated with substitutions.
    struct ConstantMember {
        NodeId syntax;
        sem::TypeId owner, type;
        sem::ProtocolId protocol;
        std::vector<sem::GenericLiteral> literals = {};
        enum class Status { Pending, Checking, Complete, Failed } status = Status::Pending;
    };
    std::unordered_map<uint32_t, ConstantMember> constant_members_;
    std::unordered_map<uint64_t, meta::Declaration> constant_instances_;
    sem::Substitution constant_substitutions_;
    // Only locals introduced by an active constant pattern may enter constant recipes.
    // Values and structural binder keys never enter State::resolved (node-global cache).
    struct ConstantLocal {
        uint32_t local;
        meta::ConstantId value;
        bool dependent = false;
        std::string key = {};
    };
    std::vector<ConstantLocal> constant_locals_;
    struct ConstantScope {
        std::vector<ConstantLocal>& locals;
        size_t begin;
        explicit ConstantScope(std::vector<ConstantLocal>& locals)
            : locals(locals), begin(locals.size()) {}
        ~ConstantScope() {
            locals.resize(begin);
        }
    };
    const ConstantLocal* constant_local(uint32_t local) const;
    NodeId constant_branch(NodeId branch);
    bool constant_pattern(NodeId pattern, meta::ConstantId value, unsigned depth = 0);
    std::optional<bool> constant_conditions(NodeId conditions, bool partial = false,
                                            unsigned depth = 0);
    NodeId constant_selection(NodeId conditional, bool partial = false, unsigned depth = 0);
    bool constant_conditional_depends(NodeId conditional, unsigned depth);
    void constant_pattern_locals(NodeId pattern, bool dependent, unsigned depth);

    NodeId checking_constant_member_;
    bool constant_headers_ready_ = false;
    unsigned constant_instance_depth_ = 0;
    std::unordered_set<uint64_t> checked_constant_conformances_;
    std::unordered_map<uint64_t, sem::Substitution> requirement_instances_;
    bool callable_signature_ = false;
    std::vector<unsigned> defer_loop_depths_;
    size_t inherited_entries_ = 0, constraint_entries_ = 0;
    struct ValuePredicate {
        NodeId syntax;
        std::vector<sem::ParameterId> parameters;
        sem::TypeId self;
        bool conditional = false;
        enum class Status { Pending, Checking, Complete, Failed } status = Status::Pending;
    };
    std::deque<ValuePredicate> value_predicates_{ValuePredicate{}};
    bool checking_predicate_ = false;
    bool checking_size_ = false;
    bool check_applied_sizes(sem::TypeId applied, NodeId use);
    std::vector<std::pair<sem::TypeId, NodeId>> pending_sizes_;
    NodeId reflection_declaration(sem::TypeId owner, uint32_t index, bool field);
    bool check_descriptor(const meta::Value& descriptor, NodeId use);
    sem::TypeId schema_query(NodeId query);
    std::unordered_set<std::string> predicate_pending_;
    std::unordered_map<std::string, bool> predicate_answers_;
    bool check_predicate(sem::PredicateId predicate);
    bool predicate_holds(const sem::TypeConstraint& constraint,
                         const sem::Substitution& substitutions);
    struct PredicateTerm {
        std::string key;
        meta::ConstantId value;
        bool symbolic = false;
        std::vector<std::string> conjuncts;
    };
    PredicateTerm conditional_predicate_term(NodeId id, bool fold, unsigned depth);
    PredicateTerm predicate_term(NodeId expression, bool fold = true, unsigned depth = 0);
    size_t closure_entries_ = 0;
    std::unordered_map<uint32_t, std::vector<sem::FunctionId>> handler_operations_;
    bool closure_inference_ = false;
    NodeId callback_call_;
    // Early closure-inference errors belong to the closure, not the containing call.
    sem::FunctionId inferring_result_;
    struct WrapperResultInference {
        sem::FunctionId function;
        std::unordered_set<uint32_t> holes;
        sem::Substitution bindings;
        std::vector<NodeId> expressions;
        size_t work = 0;
        bool exhausted = false;
    };
    WrapperResultInference* wrapper_result_ = nullptr;
    bool infers_wrapper_result() const {
        return wrapper_result_ && wrapper_result_->function == function_;
    }
    sem::TypeId resolved_result_type(sem::TypeId type);
    bool result_holes(sem::TypeId type, unsigned depth = 0);
    bool match_result_type(sem::TypeId pattern, sem::TypeId actual, NodeId origin,
                           unsigned depth = 0);
    sem::TypeId expression_impl(NodeId id, sem::TypeId expected);
    size_t eager_errors_ = 0, eager_silenced_ = 0;
    std::unordered_set<uint32_t> unknown_results_;
    size_t iteration_nodes_ = 0;
    std::unordered_map<uint32_t, sem::FunctionId> iteration_callees_;
    NodeId iteration_node(Node node);
    NodeId iteration_call(std::string_view helper, std::vector<NodeId> operands, NodeId where);
    NodeId iteration_source(NodeId id);
    sem::TypeId iteration_adapter(NodeId id);
    static bool iteration_method(std::string_view spelling);
    static bool lazy_adapter_method(std::string_view spelling);
    bool iteration_source_type(sem::TypeId type);
    bool owns_method(sem::TypeId type, Atom method);
    sem::TypeId range_bounds(NodeId range, sem::TypeId expected = {});
    sem::TypeId range_value(NodeId id, sem::TypeId expected);
    bool range_type(sem::TypeId type, bool* closed = nullptr) const;
    bool check_range_iteration(NodeId id, NodeId source, bool closed);
    std::unordered_set<uint32_t> inferred_inputs_;
    std::unordered_map<uint32_t, std::vector<sem::ParameterId>> builtin_call_parameters_;
    // Send/Sync obligations on types holding frames wait for body residency summaries.
    struct FrameObligation {
        sem::TypeId type;
        bool send = false, sync = false;
        NodeId where, requirement;
    };
    std::vector<FrameObligation> pending_frame_obligations_;
    std::unordered_map<uint32_t, std::vector<std::pair<sem::TypeId, SourceSpan>>> frame_residents_;
    unsigned select_depth_ = 0;
    // Continue-mode recovery (CompileOptions::recovery): checks silenced because recovery
    // made them unreliable. A body whose check silenced one has holes and is not
    // analyzed further.
    size_t silenced_ = 0;
    // Recursive inline storage was reported: no layout exists, analysis cannot go on.
    bool inline_cycle_ = false;
    bool globals_failed_ = false;
    // Warnings found while checking a body wait until it is known to be free of errors
    // (check_body); unused-binding and unreachable-code reports also need a body that
    // was checked once as written (no static regions, staging or expansion).
    std::vector<Diagnostic> body_warnings_;
    unsigned body_depth_ = 0;
    enum class DefaultState : uint8_t { Evaluating, Failed, TypedInitializer };
    std::unordered_map<uint32_t, DefaultState> default_states_;
    bool field_default_context_ = false;
    std::vector<NodeId> declarations_;
    std::unordered_map<uint32_t, NodeId> enclosing_;
    std::unordered_set<std::string> nested_names_;
    struct Alias {
        NodeId syntax;
        enum class State : uint8_t { Pending, Resolving, Done } state = State::Pending;
        std::vector<sem::ParameterId> parameters;
        sem::TypeId type;
    };
    std::unordered_map<std::string, Alias> aliases_;
    NodeId annotated_initializer_;
    // These repeat literals supply their binding's extent. Their expected type already
    // carries the checked count, including any generic substitutions.
    std::unordered_set<uint32_t> inferred_repeats_;
    std::unordered_map<uint32_t, std::vector<NodeId>> synthesized_members_;
    // Magnitudes of synthesized Integer nodes, which have no source text (magnitude()).
    std::unordered_map<uint32_t, uint64_t> synthesized_literals_;

    bool continuing() const {
        return c_.options.recovery == Recovery::Continue;
    }
    // Stop at the diagnostic limit: uncounted errors would make later checks mistake
    // broken code for healthy code.
    bool halted() const {
        return !c_.ok() && (!continuing() || c_.diagnostics.full());
    }
    bool silence(bool condition) {
        if (condition) {
            ++silenced_;
        }
        return condition;
    }
    bool failed_since(size_t errors) const {
        return continuing() ? c_.diagnostics.error_count() != errors || c_.diagnostics.full()
                            : !c_.ok();
    }
    bool recovered(NodeId id) const {
        return id && (c_.ast[id].marks & Recovered);
    }
    bool holds_incomplete(sem::TypeId type);
    bool thin_pointee(sem::TypeId type);
    bool incomplete(sem::TypeId type) const {
        if (!type) {
            return false;
        }
        if (auto definition = sem_.types[type].definition) {
            type = definition;
        }
        return sem_.types[type].poisoned || recovered(sem_.types[type].declaration);
    }

    const Node& node(NodeId id) const {
        return c_.ast[id];
    }
    sem::NodeInfo& info(NodeId id) {
        return sem_.info.at(id.value);
    }
    std::string name(Atom atom) const {
        return std::string(c_.atoms.get(atom));
    }
    sem::TypeId builtin(mir::Builtin type) {
        return sem::builtin(type);
    }
    std::string type_name(sem::TypeId type) const {
        return sem_.types[type].name;
    }
    void error(NodeId id, std::string code, std::string message);
    void check_async_syntax();
    bool user_async_allowed(NodeId use, NodeId api = {});
    bool check_async_api(NodeId declaration, NodeId use, sem::TypeId owner = {});
    bool bundled_source(NodeId id) const;
    using DependencyInput = std::function<std::optional<cfg::BorrowSource>(NodeId)>;
    std::optional<cfg::BorrowSource> dependency_source(NodeId owner, NodeId dependency,
                                                       uint32_t input, sem::TypeId type,
                                                       const std::string& code);
    bool labelled_dependencies(Slice entries) const;
    sem::TypeId contract_wrapper(sem::TypeId type, std::vector<uint32_t>& path);
    std::string component_name(sem::TypeId result, const std::vector<uint32_t>& path);
    cfg::BorrowContract labelled_contract(NodeId owner, sem::TypeId result, Slice entries,
                                          const DependencyInput& input,
                                          const std::vector<std::string>& names,
                                          const std::string& code);
    std::optional<int> uncovered_component(sem::TypeId result, const cfg::BorrowContract& contract,
                                           std::vector<uint32_t>& path, unsigned depth = 0);
    // Scoped for a reason other than a view-only `?Owned` parameter: such a type holds
    // views even when every view-only parameter is instantiated with an owned value.
    bool scoped_beyond_view_parameters(sem::TypeId type, unsigned depth = 0);
    void check_conversion_cases();
    std::optional<uint32_t> conversion_case(sem::TypeId target, sem::TypeId source);
    sem::TypeId check_propagation(NodeId id);
    void mismatch(NodeId id, sem::TypeId expected, sem::TypeId actual);
    // Extent erasure is safe only in value positions, never inout, out or nested positions.
    void value_mismatch(NodeId id, sem::TypeId expected, sem::TypeId actual);
    sem::TypeId resolve_brand(NodeId id);
    bool extent_statement(NodeId id);
    std::string path_spelling(NodeId id);
    uint32_t path_alias(NodeId id);
    NodeId extent_indices(NodeId source, sem::TypeId type);
    bool check_extent_iteration(NodeId id, NodeId source);
    sem::TypeId extent_make(NodeId id);
    sem::TypeId extent_view(NodeId id, NodeId receiver, sem::TypeId extent, bool writable);
    sem::TypeId extent_brand(sem::TypeId type);
    sem::TypeId index_brand(sem::TypeId type);
    bool escaped_brand(NodeId id, sem::TypeId type, std::string_view what);
    void resolve_extent_definitions();
    static bool reserved_type_name(std::string_view spelling);
    uint64_t magnitude(NodeId id, bool& valid);
    sem::TypeId integer_literal(NodeId id, sem::TypeId expected, bool negative = false);
    sem::TypeId resolve_binding_type(const Node& binding);
    sem::TypeId resolve_type(NodeId id, NodeId initializer = {}, bool expand_optional = true);
    sem::TypeId resolve_type_impl(NodeId id, NodeId initializer, bool expand_optional);
    sem::TypeId resolve_dynamic_type(NodeId id);
    sem::TypeId declare_opaque_result(NodeId id, sem::Function& function);
    void check_opaque_headers();
    void opaque_return(NodeId statement);
    void finish_opaque_results();
    std::vector<sem::FunctionId> opaque_functions_;
    void check_dynamic_type(sem::TypeId type, NodeId where);
    bool dynamic_requirement_invalid(sem::FunctionId requirement, sem::TypeId type);
    void declare_evidence(NodeId id, sem::Function& function, sem::TypeId owner);
    void check_effect_declarations();
    void check_default_handlers();
    bool same_effects(const sem::Function& a, const sem::Function& b) const;
    void report_witness_effects(sem::FunctionId requirement, sem::FunctionId witness,
                                sem::TypeId self);
    std::vector<sem::ProtocolId> required_effects(const sem::Function& requirement,
                                                  sem::TypeId self);
    bool witness_effects_match(const sem::Function& requirement, const sem::Function& witness,
                               sem::TypeId self);
    sem::TypeId row_named(NodeId entry);
    FixIt remove_effect_clause(NodeId list);
    FixIt remove_effect_entry(NodeId list, size_t index);
    uint32_t uses_insertion(NodeId function, bool& append);
    FixIt add_effect(NodeId function, std::string_view effect);
    std::string effect_spelling(sem::ProtocolId effect, NodeId where) const;
    sem::ProtocolId effect_named(NodeId expression, NodeId where);
    const EvidenceScope* evidence_for(sem::ProtocolId effect, NodeId where);
    void report_missing_evidence(sem::ProtocolId effect, NodeId where);
    const EvidenceScope* region_for(NodeId where, bool report = true);
    void report_missing_region(NodeId where);
    sem::TypeId region_expression(NodeId id);
    sem::TypeId region_handle_type();
    bool region_entry(NodeId entry);
    bool provide_region(NodeId binding, NodeId operand, std::vector<EvidenceScope>& provided);
    bool scratch_statement(NodeId id);
    bool marker_effect(sem::ProtocolId effect) const;
    bool marker_mismatch(NodeId id, sem::TypeId expected, sem::TypeId actual, NodeId call);
    void enter_evidence(sem::Function& function);
    void enter_captured_evidence(const sem::Function& function);
    void unused_evidence(const sem::Function& function);
    bool perform_target(NodeId call, sem::ProtocolId effect, sem::FunctionId& target,
                        sem::TypeId& owner, NodeId& receiver);
    bool provide_statement(NodeId id);
    bool check_become(NodeId id);
    // `provide` blocks being checked: their handlers and restores end before a tail call.
    unsigned provide_depth_ = 0;
    void inline_handler_in_provide(NodeId provide, NodeId handler);
    void check_contextual_types();
    sem::TypeId contextual_named(NodeId path);
    std::string not_an_effect(NodeId path, const std::string& spelling);
    bool granted(NodeId where, const std::string& effect);
    sem::TypeId effect_object(sem::ProtocolId effect);
    std::vector<std::pair<sem::ProtocolId, NodeId>> effect_list(NodeId list,
                                                                sem::TypeId* row = nullptr);
    bool row_inferable(const sem::Function& function, sem::TypeId row);
    sem::TypeId shared_handle(sem::ProtocolId effect);
    bool implies(sem::ProtocolId held, sem::ProtocolId wanted) const;
    sem::TypeId effect_set_of(NodeId list);
    sem::TypeId effect_set_of_type(NodeId type);
    template <class Entries, class Effect>
    bool implied_effect(NodeId list, sem::ProtocolId effect, NodeId syntax, const Entries& entries,
                        Effect effect_of) {
        for (const auto& other : entries) {
            auto by = effect_of(other);
            if (by == effect || !implies(by, effect)) {
                continue;
            }
            auto children = c_.ast.children(list);
            auto position = std::find(children.begin(), children.end(), syntax);
            std::vector<FixIt> fixes;
            if (position != children.end()) {
                fixes.push_back(remove_effect_entry(list, size_t(position - children.begin())));
            }
            c_.diagnostics.emit({Severity::Error,
                                 "E0701",
                                 "'" + effect_spelling(effect, syntax) + "' is implied by '" +
                                     effect_spelling(by, syntax) + "', which inherits it",
                                 node(syntax).span,
                                 {},
                                 {},
                                 std::move(fixes)});
            return true;
        }
        return false;
    }
    bool owned_evidence(const sem::Function& callee, const sem::Function::Evidence& entry,
                        NodeId call, std::vector<sem::EvidenceSource>& sources);
    bool effect_arguments(NodeId call,
                          const std::vector<std::pair<sem::TypeId, mir::Convention>>& handlers,
                          sem::TypeId row = {});
    NodeId handler_argument(NodeId call, sem::TypeId type, mir::Convention convention);
    bool forwarded_row(sem::TypeId row, NodeId call);
    bool effect_variable_misuse(NodeId at, Atom name, const char* problem);
    std::vector<std::pair<sem::TypeId, mir::Convention>>
    evidence_parameters(const sem::FunctionType& signature);
    void check_restricted_code();
    bool observed(const SourceModule& module) const;
    NodeId contextual_expansion(NodeId provide, const std::vector<NodeId>& contextual,
                                const std::vector<NodeId>& tracked, bool suspends);
    NodeId synthesized(Node node);
    sem::FunctionId print_wrapper(NodeId call);
    bool root_function(sem::FunctionId function) const;
    bool handler_conforms(sem::TypeId type, sem::ProtocolId effect);
    bool witness_function(sem::FunctionId function) const;
    void check_type_storage(sem::TypeId type, SourceSpan where);
    sem::TypeId dynamic_conversion(NodeId id, sem::TypeId target);
    sem::TypeId resolve_named_type(std::string spelling, std::span<const NodeId> arguments,
                                   NodeId where);
    sem::TypeId expression_type(NodeId expression, bool infer = false);
    sem::Size resolve_size(NodeId id);
    sem::Size resolve_flag(NodeId id);
    sem::Size constant_extent(NodeId id, const sem::Substitution& environment);
    bool size_arithmetic(NodeId id) const;
    bool size_sum(NodeId id, sem::SizeExpression& out);
    sem::ParameterId generic_parameter(Atom name) const;
    std::vector<sem::ParameterId> declare_generics(NodeId id,
                                                   std::vector<sem::ParameterId> outer = {});
    std::vector<sem::Argument> generic_arguments(const std::vector<sem::ParameterId>& parameters,
                                                 std::span<const NodeId> arguments, NodeId where);
    struct InferenceInput {
        NodeId expression;
        sem::TypeId pattern;
    };
    std::vector<sem::Argument> infer_arguments(
        const std::vector<sem::ParameterId>& parameters, const std::vector<NodeId>& supplied,
        const sem::Substitution& seeds, const std::vector<InferenceInput>& inputs, NodeId where,
        bool check_payload = true, const std::vector<sem::TypeConstraint>& relationships = {});
    sem::TypeId infer_construction(sem::TypeId type, NodeId use, std::span<const NodeId> arguments,
                                   Atom variant = {});
    bool satisfies(sem::TypeId type, sem::ProtocolId protocol);
    void check_constraints(sem::ParameterId parameter, const sem::Argument& argument, NodeId where,
                           bool conformance = false);
    std::optional<Label> immovable_origin(sem::TypeId type, unsigned depth = 0);
    void immovable_parameter(const sem::Function& function, size_t index);
    void immovable_input(NodeId input, sem::TypeId type);
    void immovable_error(SourceSpan span, std::string message, sem::TypeId type,
                         std::vector<std::string> notes = {}, std::vector<FixIt> fixes = {},
                         std::vector<Label> labels = {});
    sem::TypeId self_application(sem::TypeId type);
    std::unordered_set<uint32_t> iteration_copies_;
    bool check_iteration(NodeId id);
    bool span_iteration(sem::TypeId type, bool writable = false) const;
    bool steps_iteration(sem::TypeId iterator) const;
    void declare_async(sem::Function& function, NodeId id, sem::FunctionId self);
    void declare_frame(sem::Function& function, NodeId id, sem::FunctionId self);
    void declare_generator(sem::Function& function, NodeId id, sem::FunctionId self);
    void iterator_requirements();
    bool iterator_contract(NodeId where);
    void conform_generator(sem::FunctionId id);
    void conform_frame(sem::FunctionId function);
    bool future_contract(NodeId where);
    sem::FunctionId frame_function(sem::TypeId type);
    sem::TypeId future_output(sem::TypeId type, NodeId where);
    sem::TypeId await_expression(NodeId id);
    bool check_select(NodeId id);
    bool await_allowed(NodeId id);
    void poll_call(NodeId future, sem::TypeId type);
    void check_conformances();
    void inherit_allocation();
    void declare_scalar_conformances();
    void bind_scalar_conformances();
    void declare_associated_types();
    void declare_associated_bindings();
    void check_associated_bindings();
    void check_public_associated_type(sem::TypeId type, NodeId binding, bool alias = false,
                                      uint32_t modifiers = Public);
    void resolve_bounds(sem::GenericParameter& parameter, std::span<const NodeId> bounds);
    sem::TypeId project_type(sem::TypeId base, Atom member, NodeId where);
    std::vector<sem::TypeConstraint> where_constraints(NodeId declaration);
    void declare_protocol_constraints();
    void check_where_constraints(const std::vector<sem::TypeConstraint>& constraints,
                                 const sem::Substitution& substitutions, NodeId where,
                                 bool declaration = false);
    void declare_protocol_parents();
    void collect_protocol_requirements();
    void check_protocol_constraints();
    void inherit_capabilities(sem::GenericParameter& parameter);
    // `free_witness`: the second function is a compiler-bound free function, so a static
    // requirement's `static` modifier is not compared.
    sem::Substitution clone_parameters(std::vector<sem::ParameterId>& parameters,
                                       const std::vector<sem::TypeConstraint>& facts);
    sem::Substitution owner_substitution(const sem::Function& function, sem::TypeId owner);
    // Owner generics precede a function's own generics; hidden handler parameters come last.
    size_t owner_generics(const sem::Function& function) const;
    const sem::Substitution& requirement_instance(sem::FunctionId requirement, sem::TypeId self);
    bool map_method_generics(const sem::Function& from, const sem::Function& to,
                             const sem::Substitution& to_scope, sem::Substitution& into);
    // A witness may relax a requirement's bounds, never strengthen them.
    bool method_bounds_implied(const sem::Function& function, const sem::Substitution& mapping);
    bool mentions_parameter(sem::TypeId type, const std::vector<sem::ParameterId>& parameters,
                            unsigned depth = 0);
    bool same_requirement(sem::FunctionId first, sem::FunctionId second, sem::TypeId self,
                          bool free_witness = false);
    sem::FunctionId protocol_method(sem::TypeId owner, Atom method, NodeId where);
    void check_inline_types();
    void check_simd_contract();
    void check_columns_contract();
    void check_columnar_types();
    bool columnar_protocol(sem::ProtocolId protocol) const;
    void check_matrix_contract();
    struct AppliedSignature {
        std::string name;
        sem::TypeId result;
        std::vector<sem::Parameter> parameters;
        std::vector<sem::Argument> arguments;
        bool unsafe = false;
        bool variadic = false;
        bool stdcall = false;
        std::vector<sem::EvidenceSource> evidence;
        std::optional<sem::Module::RowArguments> row;
    };
    std::optional<AppliedSignature> apply_signature(sem::FunctionId target, sem::TypeId owner,
                                                    NodeId use, NodeId call = {},
                                                    bool erased_handlers = false);
    NodeId become_call_;
    std::optional<AppliedSignature> become_signature_;
    bool row_handlers(const sem::Function& declaration, const sem::Substitution& substitutions,
                      AppliedSignature& signature, NodeId call);
    sem::TypeId function_value(NodeId expression);
    sem::TypeId indirect_call(NodeId call, sem::TypeId callable);
    bool c_compatible(sem::TypeId type, unsigned depth = 0);
    void c_variadic_argument(NodeId argument);
    void check_primitive(const sem::Function& function);
    void require_unsafe(NodeId id);
    void target_features_attribute(NodeId attribute, sem::Function& function);
    bool placement_attribute(NodeId attribute, cfg::Placement& placement,
                             std::vector<std::string>& seen);
    void container_of(NodeId id, sem::TypeId outer, sem::TypeId element, NodeId field);
    struct CapabilityEntry {
        sem::TypeId type;
        cfg::Capability capability = cfg::Capability::Send;
        bool positive = true;
        NodeId syntax;
        uint32_t extension = 0;
    };
    std::vector<CapabilityEntry> capability_entries_;
    bool asserts_capabilities(NodeId extension) const;
    void capability_extension(NodeId id, sem::TypeId type, uint32_t extension);
    void declare_capability_assertions();
    void check_capability_assertions();
    struct ValidityMarker {
        sem::TypeId type;
        NodeId syntax;
        bool any_bits = false;
    };
    std::vector<ValidityMarker> validity_markers_;
    std::vector<std::pair<sem::TypeId, NodeId>> columnar_types_;
    std::vector<std::pair<NodeId, sem::TypeId>> represented_;
    std::unordered_map<uint32_t, NodeId> enum_representations_;
    std::unordered_set<uint32_t> enum_bits_functions_;
    std::string representation_word(NodeId argument) const;
    NodeId duplicate_representation(NodeId attribute, NodeId& seen);
    void record_representation(NodeId id, sem::TypeId type);
    void enum_representation(NodeId id, sem::TypeId type);
    bool check_validity_marker(const ValidityMarker& marker);
    void check_representations();
    CpuFeatures effective_cpu_features() const;
    void require_cpu_features(sem::FunctionId callee, NodeId site, bool value = false);
    std::unordered_set<uint32_t> cpu_feature_sites_;
    sem::TypeId gpu_native_expression(NodeId id);
    sem::TypeId asm_expression(NodeId id);
    // The state of the structured asm block being expanded (assembly_block.cpp).
    struct AsmExpansion;
    AsmExpansion* asm_ = nullptr;
    sem::TypeId asm_block_expression(NodeId id);
    void declare_asm_fragments();
    void check_references();
    void naked_declaration(NodeId id, NodeId attribute, const sem::Function& function,
                           sem::TypeId owner, std::string_view conflict);
    SourceModuleId source_module(NodeId id) const;
    SourceModuleId imported_module(Atom qualifier, NodeId where) const;
    std::string qualified_name(NodeId id) const;
    bool failed_import(std::string_view spelling, NodeId where) const;
    std::string lookup_key(std::string_view spelling, NodeId where) const;
    std::vector<std::unordered_map<std::string, NodeId>> module_declarations_;
    std::vector<std::vector<SourceModuleId>> reexports_;
    void index_reexports();
    void check_nested_modules();
    SourceModuleId exporting_module(SourceModuleId module, std::string_view name) const;
    std::string type_spelling(NodeId expression) const;
    bool accessible(NodeId declaration, NodeId where) const;
    static bool exposes(uint32_t outer, uint32_t inner) {
        return exported_access(outer) && access_rank(inner) < access_rank(outer);
    }
    static std::string exposure(uint32_t outer, std::string_view subject, std::string_view needs) {
        return std::string("a ") + access_word(outer) + " " + std::string(subject) + " requires " +
               (access_rank(outer) == 3 ? "public " : "package or public ") + std::string(needs);
    }
    bool visible(NodeId declaration, NodeId where);
    bool witness_accessible(sem::FunctionId method, sem::TypeId definition, NodeId where) const;
    sem::TypeId named_type(std::string_view spelling, NodeId where);
    sem::FunctionId named_function(std::string_view spelling, NodeId where);
    cfg::GlobalId named_global(std::string_view spelling, NodeId where) const;
    bool place_syntax(NodeId id) const;
    sem::TypeId global_reference(NodeId id);
    void declare_globals();
    void check_global_initializers();
    bool reflection_access(sem::TypeId type, uint32_t field, NodeId where, bool mutate = false,
                           bool construct = false, bool diagnose = true);
    void check_field_access(sem::TypeId type, uint32_t field, NodeId where);
    uint32_t local(Atom atom) const;
    void deferred_binding(NodeId id);
    NodeId out_argument(NodeId value);
    void out_target(NodeId place);
    uint32_t add_local(NodeId id, Atom atom, sem::TypeId type, bool mut,
                       mir::Convention convention = mir::Convention::Owned, bool parameter = false);
    void require_owned(NodeId id);
    bool c_addressable(NodeId id);
    void c_value_access(NodeId id);
    void require_owned_binding(NodeId id);
    sem::TypeId enum_base(NodeId member, sem::TypeId expected, bool infer = false);
    sem::TypeId construct_variant(NodeId id, NodeId member, sem::TypeId type,
                                  std::span<const NodeId> arguments);
    sem::TypeId member(NodeId id, sem::TypeId expected = {});
    sem::TypeId vector_lanes(sem::TypeId type) const;
    sem::TypeId vector_literal(NodeId id, sem::TypeId vector, sem::TypeId literal);
    sem::TypeId vector_lane(NodeId id, sem::TypeId base);
    sem::TypeId column_element(sem::TypeId type);
    sem::TypeId column_row(NodeId id, sem::TypeId base);
    void column_field(NodeId id, NodeId row);
    void check_column_rows(sem::FunctionId function);
    bool exclusive_column_row(NodeId value, std::string_view use);
    bool columnar_access(sem::TypeId type, NodeId where = {});
    NodeId column_accessor(NodeId use, sem::TypeId collection, uint32_t field, bool writes);
    std::vector<NodeId> column_accessors(NodeId row, bool writes);
    bool growable_columns(sem::TypeId type);
    std::vector<std::pair<NodeId, sem::FunctionId>> growable_rows_;
    NodeId column_alias(NodeId id);
    sem::TypeId column_alias_row(NodeId id, NodeId row);
    NodeId column_row_node(NodeId row);
    std::unordered_map<uint32_t, std::pair<Atom, NodeId>> row_alias_blocks_;
    // Rows of noncopyable elements (`c[i]`) and their bodies; rows used for a field or as an
    // assignment target are column parts, never read whole.
    std::vector<std::pair<NodeId, sem::FunctionId>> column_rows_;
    std::unordered_set<uint32_t> column_parts_;
    std::optional<sem::TypeId> swizzle(NodeId id, sem::TypeId base);
    sem::TypeId known_lanes(sem::TypeId type) const;
    bool literal_vector(NodeId id) const {
        return node(id).kind == NodeKind::Array || node(id).kind == NodeKind::ArrayRepeat;
    }
    std::optional<sem::TypeId> vector_operator(NodeId id, TokenKind op, sem::TypeId lhs,
                                               sem::TypeId rhs);
    std::optional<sem::TypeId> vector_unary(NodeId id, TokenKind op, sem::TypeId operand);
    sem::TypeId matrix_product(NodeId id);
    sem::TypeId pointer_place(NodeId id, sem::TypeId pointer);
    sem::TypeId payload_place(NodeId id, NodeId base, sem::TypeId type);
    sem::TypeId call(NodeId id, sem::TypeId expected = {});
    sem::TypeId expression(NodeId id, sem::TypeId expected = {});
    sem::TypeId closure(NodeId id, sem::TypeId expected);
    bool value_capture(NodeId capture, sem::RecordType& environment,
                       std::unordered_set<uint32_t>& names);
    std::unordered_map<uint32_t, sem::Function::OuterBinding> enclosing_bindings() const;
    sem::TypeId inline_handler(NodeId id);
    bool yield_entry(NodeId entry) const {
        return node(entry).kind == NodeKind::Type && node(entry).children.count == 1 &&
               name(node(entry).name) == "Yield";
    }
    NodeId yield_entry_of(NodeId function) const {
        auto list = node(function).kind == NodeKind::Function ? node(function).effects() : NodeId{};
        for (auto entry : list ? c_.ast.children(list) : std::span<const NodeId>{}) {
            if (yield_entry(entry)) {
                return entry;
            }
        }
        return {};
    }
    void declare_yielding(sem::Function& function, NodeId id, sem::FunctionId self, NodeId entry);
    bool step_contract(NodeId where);
    bool async_iterator_contract(NodeId where);
    sem::TypeId loop_step(NodeId id, sem::TypeId type);
    void conform_async_generator(sem::FunctionId id);
    sem::TypeId primary_projection(const std::string& spelling, NodeId id);
    bool effect_arguments_valid(NodeId entry, sem::ProtocolId effect);
    std::pair<sem::TypeId, sem::TypeId> suspend_types(sem::ProtocolId effect,
                                                      const std::vector<sem::TypeId>& bindings);
    std::unordered_map<std::string, std::pair<sem::TypeId, sem::TypeId>> suspend_types_;
    void declare_requesting(sem::Function& function, NodeId id, sem::FunctionId self);
    std::optional<sem::TypeId> suspending_perform(NodeId id, sem::ProtocolId effect);
    bool route_request(NodeId future, sem::FunctionId callee);
    std::optional<sem::TypeId> request_await(NodeId id, sem::TypeId type);
    bool async_answers(sem::TypeId handler, sem::ProtocolId effect);
    std::optional<std::vector<sem::TypeId>> answer_frames(sem::TypeId handler,
                                                          sem::ProtocolId effect, NodeId where);
    NodeId awaited_;
    bool yielding_await(NodeId future, sem::TypeId type, bool joined);
    bool async_closure(NodeId id, sem::Function& lifted, sem::FunctionId target);
    bool handler_captures_complete(const sem::Function& operation) const;
    sem::TypeId closure_call(NodeId id, sem::TypeId callable);
    sem::TypeId callable_call(NodeId id, sem::TypeId receiver, sem::TypeId contract);
    sem::TypeId resolve_callable(NodeId id);
    void check_callable_constraints(const std::vector<sem::ParameterId>& parameters,
                                    const std::vector<sem::Argument>& arguments, NodeId where);
    void closure_capture_bindings();
    uint32_t capture_index(Atom name) const;
    // A closure whose result is `()`: its body may end, or `return`, without a value.
    bool unit_closure(const sem::Function& function) {
        return function.closure && !function.coroutine() && function.result == sem_.types.tuple({});
    }
    Diagnostic missing_capture(const sem::Function& closure, const Node& use,
                               const sem::Function::OuterBinding& outer);
    bool read_only_capture(NodeId id) const;
    bool value_binding(Atom name) const {
        return local(name) || capture_index(name) != UINT32_MAX;
    }
    bool block(NodeId id, bool nested = true);
    void warn(Diagnostic diagnostic);
    void unused_result(NodeId statement);
    void unused_locals(sem::FunctionId id);
    void unreachable(NodeId diverging, NodeId first, NodeId last);
    void mark_written(NodeId place);
    bool repeated_lane(NodeId swizzle) const;
    void enter_loop(NodeId loop);
    void exit_loop();
    SourceSpan label_span(NodeId loop) const;
    bool marked_must_use(NodeId declaration) const;
    enum class MatchMode : uint8_t { Consume, Borrow, Inout };
    struct PatternName {
        uint32_t atom, local;
        NodeId syntax;
    };
    struct PatternNames {
        bool first = true;
        bool structural = false;
        NodeId subject;
        std::vector<PatternName> declared;
        std::vector<uint32_t> seen;
    };
    struct PatternRow {
        NodeId pattern;
        bool guarded = false;
    };
    sem::TypeId match_subject(NodeId subject, MatchMode& mode);
    void bind_pattern(NodeId id, sem::TypeId type, PatternNames& names);
    void declare_unchecked_names(NodeId id, PatternNames& names);
    void resolve_module_constant_pattern(NodeId id);
    bool check_constant_pattern(NodeId id, sem::TypeId type);
    bool check_pattern(NodeId id, sem::TypeId type, MatchMode mode, PatternNames& names,
                       NodeId destructor = {});
    bool check_constructor_pattern(NodeId id, sem::TypeId type, MatchMode mode, PatternNames& names,
                                   NodeId destructor);
    sem::TypeId pattern_type(NodeId annotation, sem::TypeId subject);
    bool check_alternatives(std::span<const NodeId> alternatives, sem::TypeId type, MatchMode mode,
                            PatternNames& names);
    void check_arm_guard(NodeId guard, MatchMode mode, const PatternNames& names);
    void check_conditions(NodeId id, bool guard = false);
    void check_assignment_target(NodeId id);
    void check_tuple_assignment(NodeId id);
    bool diverges(NodeId id);
    bool check_coverage(NodeId id, sem::TypeId type, const std::vector<PatternRow>& rows,
                        bool has_default);
    bool check_switch(NodeId id, const std::function<bool(NodeId)>& arm_body = {});
    sem::TypeId if_value(NodeId id, sem::TypeId expected);
    sem::TypeId switch_value(NodeId id, sem::TypeId expected);
    sem::TypeId coalesce(NodeId id, sem::TypeId expected);
    bool slice_index(NodeId index, bool* base_checked = nullptr);
    sem::TypeId slice(NodeId index, bool writable);
    std::string collection_helper(sem::TypeId type) const;
    sem::TypeId collection_literal(NodeId id, sem::TypeId expected);
    void collect_kernels();
    void expand_group_programs();
    bool group_program(sem::FunctionId function) const;
    void expand_group_program(sem::Entry& entry);
    bool holds_group_block(sem::TypeId type, unsigned depth = 0);
    std::unordered_set<uint32_t> group_programs_;
    bool group_blocks_ = false;
    std::unordered_map<uint32_t, sem::TypeId> group_type_nodes_;
    void shader_declaration(NodeId id);
    bool stage_interface(sem::TypeId type, SourceSpan where, const Label& marked,
                         sem::Entry& entry);
    bool color_output(sem::TypeId type, SourceSpan where, const Label& marked);
    uint64_t small_vector(sem::TypeId type, sem::TypeId element);
    void kernel_declaration(NodeId id);
    bool kernel_thread_contract(sem::TypeId thread, SourceSpan where, bool group = false);
    uint32_t group_subgroups(std::span<const NodeId> arguments, const Label& marked);
    static bool group_parameter(sem::EntryParameter::Kind kind);
    bool gpu_handle(sem::TypeId type) const;
    bool device_plain(sem::TypeId type, unsigned depth = 0);
    sem::TypeId kernel_reference(NodeId expression, sem::FunctionId target);
    bool kernel_arguments(const sem::GenericParameter& parameter, sem::TypeId type);
    bool kernel_parameter(sem::TypeId type, SourceSpan where, const Label& marked, bool deferred,
                          sem::EntryParameter& mapped);
    std::set<uint32_t> kernel_instance_arguments_;
    void mark_gpu_batch();
    sem::TypeId gpu_batch_;
    sem::ParameterId gpu_submit_batch_;
    void collect_tests();
    void test_declaration(NodeId id);
    void synthesize_test_runner();
    void flatten_declarations();
    sem::TypeId nested_type(std::string_view spelling, NodeId where, bool report = true);
    void unknown_type(const std::string& spelling, NodeId where);
    void declare_alias(NodeId id);
    const Alias& resolve_alias(const std::string& key, NodeId where);
    sem::TypeId alias_type(std::string_view spelling, std::span<const NodeId> arguments,
                           NodeId where, bool& found);
    NodeId raw_type_syntax(NodeId id) const;
    void raw_values(NodeId id, sem::TypeId type);
    NodeId default_syntax(sem::FunctionId target, size_t parameter) const;
    bool default_argument(sem::FunctionId target, size_t parameter);
    void check_defaults(sem::FunctionId target);
    bool check_default_value(NodeId value, sem::TypeId type, sem::TypeId owner,
                             std::span<const sem::ParameterId> generics, bool field);
    bool check_field_default(sem::TypeId type, size_t field);
    bool match_fields(NodeId call, sem::TypeId type);
    bool match_arguments(NodeId call, sem::FunctionId target, size_t offset,
                         const std::string& callee, bool quiet);
    struct ValueJoin {
        sem::TypeId type;
        NodeId first;
        bool from_context = false, value = false;
    };
    NodeId branch_value(NodeId branch, ValueJoin& join);
    void join_value(ValueJoin& join, NodeId value, sem::TypeId type);
    sem::TypeId finish_value(NodeId id, const ValueJoin& join, const char* form);
    bool derivable_protocol(sem::ProtocolId protocol);
    bool derivable(sem::TypeId type, sem::ProtocolId protocol, unsigned depth);
    bool derived_access(sem::TypeId type);
    void check_derived(NodeId declaration, sem::TypeId self,
                       const std::vector<sem::ProtocolId>& derived,
                       const std::vector<std::string>& methods, NodeId extension = {});
    void declare_comparable_conformances();
    void bind_comparable_conformances();
    struct ClosureContext {
        sem::FunctionType signature;
        cfg::CallMode mode = cfg::CallMode::Read;
        std::unordered_set<uint32_t> result_holes;
    };
    sem::TypeId closure_with(NodeId id, sem::TypeId expected, const ClosureContext* context);
    bool closure_dependencies(NodeId id, sem::FunctionId target, const ClosureContext* context);
    sem::TypeId finish_closure(NodeId id, sem::TypeId expected, sem::FunctionId target,
                               sem::TypeId definition, sem::TypeId type,
                               const ClosureContext* context, bool inferring);
    bool incomplete_closure(NodeId id) const;
    std::pair<size_t, size_t> infer_closure_result(sem::FunctionId target,
                                                   const ClosureContext* context);
    bool infers_result() const {
        return infers_wrapper_result() ||
               (inferring_result_ == function_ && !sem_.functions[function_.value].result);
    }
    sem::TypeId interpolation(NodeId id);
    sem::TypeId interpolated_print(NodeId call, NodeId value);
    void declare_format_conformances();
    void bind_format_conformances();
    void declare_structural_conformances();
    struct Extension {
        NodeId syntax;
        sem::TypeId type;
        std::vector<sem::ParameterId> parameters;
        std::vector<sem::TypeConstraint> condition;
        sem::TypeId self;
        std::vector<sem::TypeConstraint> assumed;
        bool failed = false;
    };
    struct ConditionalSite {
        sem::ProtocolId protocol;
        NodeId syntax;
        uint32_t extension;
    };
    std::unordered_map<uint32_t, std::vector<ConditionalSite>> conditional_sites_;
    std::vector<NodeId> extension_nodes_;
    std::vector<Extension> extensions_;
    std::unordered_map<uint32_t, uint32_t> extension_members_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> type_extensions_;
    void resolve_extensions();
    void declare_extension_scopes();
    std::string unmet(const sem::TypeConstraint& constraint, const sem::Substitution& substitution);
    bool explain_condition(sem::TypeId type, sem::ProtocolId protocol, Diagnostic& diagnostic);
    void check_member_condition(const sem::Function& member, const sem::Substitution& substitution,
                                NodeId use);
    void check_conformance_scope(NodeId declaration, sem::TypeId type, sem::TypeId self,
                                 const std::vector<sem::ProtocolId>& protocols,
                                 const Extension* extension,
                                 std::unordered_set<uint32_t>& reported);
    std::vector<NodeId> type_members(sem::TypeId type);
    void sign_extension_members();
    const Extension* extension_of(NodeId member) const;
    std::vector<std::string> structural_notes(sem::TypeId tuple, sem::ProtocolId protocol);
    // Appends one note per reason `type` lacks Send or Sync, naming the field path that
    // reaches it, and a label on each field's declaration. Adds nothing when it holds.
    // `root` replaces the type's name at the start of each path. With `confined_only`, only
    // members that fail because of a single-threaded reference count are listed. Returns
    // the number of members listed.
    size_t explain_capability(sem::TypeId type, cfg::Capability capability, Diagnostic& diagnostic,
                              std::string_view root = {}, bool confined_only = false);
    void bind_structural_conformances();
    struct NumericFamily {
        bool integers = false, floats = false;
        int sign = 0; // 1: signed members only, -1: unsigned members only
        bool any() const {
            return integers || floats;
        }
        bool integral() const {
            return integers && !floats;
        }
    };
    NumericFamily numeric_family(sem::TypeId type);
    bool closed_numeric(sem::ProtocolId protocol);
    bool closed_marker(sem::ProtocolId protocol);
    // Resolve operator requirements by protocol identity, never by method name.
    enum class OperatorKind : uint8_t {
        Add,
        Subtract,
        Multiply,
        Divide,
        Remainder,
        Negate,
        AddAssign,
        SubtractAssign,
        MultiplyAssign,
        DivideAssign,
        RemainderAssign,
        Equals,
        Compare,
        At,
        AtMut,
        Span,
        MutableSpan,
        MultiplyScalar,
        DivideScalar,
        MultiplyScalarAssign,
        DivideScalarAssign,
        AtKey,
        AtKeyMut,
        SetAtKey,
        Count
    };
    struct OperatorEntry {
        sem::ProtocolId protocol;
        sem::FunctionId requirement;
    };
    std::array<OperatorEntry, size_t(OperatorKind::Count)> operators_{};
    void declare_operator_protocols();
    static std::optional<OperatorKind> binary_operator_kind(TokenKind op);
    static std::optional<OperatorKind> assignment_operator_kind(TokenKind op);
    static std::optional<OperatorKind> in_place_form(OperatorKind kind);
    static OperatorKind plain_form(OperatorKind kind);
    static std::optional<OperatorKind> scalar_form(OperatorKind kind);
    bool operator_available(OperatorKind kind, sem::TypeId self);
    sem::TypeId resolve_operator(NodeId id, OperatorKind kind, sem::TypeId self, NodeId operand,
                                 bool commuted = false);
    void record_requirement_call(NodeId id, sem::Resolution resolution, OperatorKind kind,
                                 sem::TypeId self);
    void operator_conformance_error(NodeId id, OperatorKind kind, sem::TypeId self, NodeId operand);
    bool user_operand(sem::TypeId type);
    bool numeric_literal(NodeId id) const;
    sem::TypeId requirement_operand(OperatorKind kind, sem::TypeId self);
    sem::TypeId scalar_context(OperatorKind kind, sem::TypeId self);
    sem::TypeId scalar_operator(NodeId id, OperatorKind kind, sem::TypeId lhs, sem::TypeId rhs);
    void scalar_operator_error(NodeId id, OperatorKind kind, sem::TypeId lhs, sem::TypeId rhs);
    void operand_mismatch(NodeId id, OperatorKind kind, sem::TypeId lhs, sem::TypeId rhs);
    sem::Substitution operator_self(OperatorKind kind, sem::TypeId self);
    sem::TypeId requirement_element(OperatorKind kind, sem::TypeId self);
    sem::TypeId subscript(NodeId id, sem::TypeId base);
    void mutable_subscript(NodeId id);
    void subscript_assignment(NodeId place);
    void subscript_error(NodeId id, sem::TypeId base);
    void index_error(NodeId id, sem::TypeId base, sem::TypeId index);
    void key_mismatch(NodeId id, sem::TypeId base, sem::TypeId key, sem::TypeId index);
    void explain_subscript_write(NodeId place, Diagnostic& diagnostic);
    bool local_parameter(sem::TypeId type) const;
    sem::TypeId literal_type(NodeId id, sem::TypeId expected);
    bool numeric_cast_allowed(sem::TypeId from, sem::TypeId to);
    sem::TypeId generic_integer_literal(NodeId id, sem::TypeId expected, NumericFamily family,
                                        bool negative);
    sem::TypeId floating_integer_literal(NodeId id, sem::TypeId expected, bool negative);
    void declare_numeric_conformances();
    void bind_numeric_conformances();
    std::set<std::pair<uint32_t, uint32_t>> checked_literals_;
    bool check_statement(NodeId id);
    void complete_nominal(sem::TypeId type);
    void c_record_attributes(NodeId declaration, sem::TypeId type);
    void complete_type_headers(sem::TypeId type);
    void signature_impl(NodeId id, sem::TypeId owner, sem::ProtocolId requirement);
    void signature(NodeId id, sem::TypeId owner = {}, sem::ProtocolId requirement = {});
    void declare_constants();
    void declare_associated_constants();
    void check_associated_constants();
    sem::TypeId check_constant_member(NodeId syntax);
    sem::Substitution constant_environment(NodeId syntax, sem::TypeId owner);
    std::vector<sem::AssociatedConstantId> constant_requirements(sem::TypeId owner, Atom name);
    NodeId select_constant(sem::TypeId owner, Atom name, NodeId use, bool diagnose = true);
    sem::TypeId associated_constant_reference(NodeId id, sem::TypeId owner, Atom name);
    meta::ConstantId evaluate_member_constant(NodeId syntax, sem::TypeId owner, NodeId use);
    sem::NodeInfo constant_information(NodeId id);
    sem::FunctionId constant_target(NodeId call);
    meta::ConstantId substitute_constant(meta::ConstantId value, SourceSpan span);
    void declare_attributes();
    const std::vector<meta::Attribute>& attributes_for(NodeId declaration);
    static bool builtin_attribute(std::string_view name);
    NodeId constant_binding(Atom atom) const;
    meta::ConstantId member_constant(meta::Declaration& declaration, sem::TypeId owner, NodeId use);
    meta::Declaration* constant_declaration(std::string_view spelling, NodeId where);
    bool failed_member_constant(const meta::Declaration& declaration, sem::TypeId owner);
    meta::ConstantId named_constant(std::string_view spelling, NodeId where);
    meta::ConstantId evaluate_declaration(meta::Declaration& declaration, NodeId use);
    meta::ExpressionId constant_expression(NodeId id);
    meta::ConstantId evaluate_constant(NodeId id, sem::TypeId expected = {});
    sem::TypeId constant_reference(NodeId id, bool* failed = nullptr);
    void constant_binding_declaration(NodeId id);
    bool constant_depends(NodeId id, unsigned depth = 0);
    // `walk` checks each selected or expanded body in place of block()/check_statement():
    // a structured asm block passes its own statement walker.
    bool static_region(NodeId id, const std::function<void(NodeId)>* walk = nullptr);
    NodeId clone_expansion(NodeId source);
    void check_body(sem::FunctionId id);
    void check_body_impl(sem::FunctionId id);
    void signed_function(NodeId id, sem::TypeId owner);
    void evaluate_constant_declaration(meta::Declaration& declaration);
    void constant_function_body(sem::FunctionId id);
    bool trusted_module(const sem::Function& function) const;
    void device_builtin_attribute(NodeId id, NodeId attribute, sem::Function& function);
    void incomplete_member(NodeId member);
    sem::TypeId directive(NodeId id);
    sem::TypeId deferred_query(NodeId id);
    meta::ConstantId evaluate_query(NodeId id, const std::vector<meta::ConstantId>& arguments);
    NodeId builder_binding(NodeId id) const;
    void builder_declaration(NodeId id);
    sem::TypeId builder_finish(NodeId id, NodeId base);
    sem::TypeId reflected_type(NodeId id);
    meta::ConstantId type_constant(sem::TypeId type, SourceSpan span);
    class BodyState {
        Collector& collector_;
        sem::FunctionId function_;
        std::vector<Scope> scopes_;
        std::vector<ConstantLocal> constant_locals_;
        std::vector<sem::ParameterId> generic_context_;
        sem::TypeId self_type_;
        unsigned unsafe_depth_, expression_depth_, constant_context_;
        std::vector<LoopFrame> loops_;
        std::vector<unsigned> defer_loop_depths_;
        unsigned provide_depth_;
        std::unordered_set<uint32_t> inferred_inputs_;
        std::vector<EvidenceScope> evidence_scopes_;
        std::vector<bool> evidence_used_;
        std::vector<PathAlias> path_aliases_;

      public:
        explicit BodyState(Collector& collector);
        ~BodyState();
        BodyState(const BodyState&) = delete;
        BodyState& operator=(const BodyState&) = delete;
    };
    void ensure_body(sem::FunctionId id);
    const cfg::Function<sem::TypeId>& constant_body(sem::FunctionId id);
    meta::ConstantId constant_call(NodeId id);
    sem::TypeId build_static_map(NodeId id, sem::FunctionId target, sem::TypeId expected);
    meta::ConstantId lookup_static_map(NodeId id, const std::vector<meta::ConstantId>& inputs);

  public:
    explicit Collector(Compilation& c) : c_(c), sem_(c.semantics) {}
    void run();
    meta::ConstantId projected_constant(NodeId id, const sem::Substitution& substitutions);
    void check_constant_conformance(sem::TypeId owner, NodeId use);
    void summarize_frames();
    sem::FunctionId expand(sem::FunctionId source, const std::vector<sem::Argument>& arguments,
                           SourceSpan origin, std::span<const SourceSpan> requested = {});
    void record_generic_literal(sem::GenericLiteral literal);
    void check_literals(std::span<const sem::GenericLiteral> literals,
                        const sem::Substitution& substitutions,
                        const std::vector<SourceSpan>& requested);
    void check_instance_literals(sem::FunctionId function, const sem::Substitution& substitutions,
                                 const std::vector<SourceSpan>& requested);
};
} // namespace yugo::detail
#endif
