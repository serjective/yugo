#include "instances.h"
#include "collect.h"
#include "column_view.h"
#include <cassert>
#include <unordered_set>

namespace yugo::detail {
std::string Instances::unique_symbol(std::string symbol) {
    for (uint32_t suffix = 1; !symbols_.insert(symbol).second; ++suffix) {
        c_.module.stable_symbols = false;
        symbol += "_dup" + std::to_string(suffix);
    }
    return symbol;
}
void Instances::assign_unit(mir::Function& function, const sem::Function& semantic, bool shared) {
    auto file = semantic.span.file.value;
    function.owner = file && file < c_.file_scopes.size() ? c_.file_scopes[file].module.value : 0;
    function.unit_kind = shared ? cfg::UnitKind::Instance
                         : function.owner != 0 && !semantic.program_wide
                             ? cfg::UnitKind::Declaration
                             : cfg::UnitKind::Program;
}
void Instances::dynamic_budget(size_t entries, unsigned depth) {
    dynamic_entries_ += entries;
    if (depth > 256 || dynamic_entries_ > 65536) {
        // Resource errors are source diagnostics, never malformed MIR reports.
        c_.diagnostics.error("E0252", dynamic_origin_,
                             "dynamic interface/witness work exceeds 65536 entries or depth 256");
        throw std::length_error("dynamic metadata limit");
    }
}
void Instances::invalid_size(const std::string& problem, SourceSpan origin, uint32_t link) {
    if (!invalid_sizes_.insert(problem).second) {
        return;
    }
    if (!origin.file && link) {
        origin = instances[link - 1].requested_at;
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0215",
                          problem + " at instantiation",
                          origin,
                          {},
                          {"choose generic arguments for which every size is a nonnegative Int"},
                          {}};
    for (; link && instances[link - 1].parent && diagnostic.labels.size() < 8;
         link = instances[link - 1].parent) {
        diagnostic.labels.push_back(
            {instances[link - 1].requested_at, "requested by this instantiation"});
    }
    c_.diagnostics.emit(std::move(diagnostic));
}
mir::TypeId Instances::type(sem::TypeId semantic, const sem::Substitution& substitutions,
                            unsigned depth) {
    auto& source = c_.semantics.types;
    auto& destination = c_.module.types;
    semantic = source.substitute(semantic, substitutions);
    // Extent brands do not affect representation and must be erased before MIR.
    semantic = source.erase_brands(semantic);
    if (semantic.value < mir::builtin_count) {
        return mir::TypeId{semantic.value};
    }
    if (auto found = types_.find(semantic.value); found != types_.end()) {
        return found->second;
    }
    if (meta::compile_only(source, semantic)) {
        c_.diagnostics.error("E0351", source[semantic].origin,
                             "compile-time metadata has no executable representation");
        return {};
    }
    if (depth > 256 || source.symbolic(semantic)) {
        if (auto problem = source.invalid_size(semantic); !problem.empty()) {
            invalid_size(problem, local_origin_.file ? local_origin_ : source[semantic].origin,
                         local_instance_);
            return {};
        }
        c_.diagnostics.error(
            "E0252", {},
            "concrete type instantiation exceeded its depth or has an unbound parameter");
        return {};
    }
    if (source.opaque_id(semantic)) {
        return type(source.representation(semantic), {}, depth + 1);
    }
    if (c_.collect_state && source[semantic].declaration) {
        c_.collect_state->check_constant_conformance(semantic, source[semantic].declaration);
    }
    if (source[semantic].kind == sem::TypeKind::Effects) {
        c_.diagnostics.error("E0901", source[semantic].origin,
                             "internal: an effect set has no executable representation");
        return {};
    }
    auto metadata = source[semantic];
    mir::TypeId result;
    auto asserted = [&](cfg::Capability capability) {
        if (!source.asserted_capability(semantic, capability)) {
            return mir::AssertedAnswer::Structural;
        }
        bool holds = capability == cfg::Capability::Send ? source.sendable(semantic)
                                                         : source.shareable(semantic);
        return holds ? mir::AssertedAnswer::Yes : mir::AssertedAnswer::No;
    };
    if (metadata.kind == sem::TypeKind::Dynamic) {
        result = dynamic_type(semantic, depth);
    } else if (metadata.kind == sem::TypeKind::ManualStorage) {
        auto data = source.manual_storage(semantic);
        result = destination.manual_storage(type(data.element, {}, depth + 1), data.initialized);
    } else if (metadata.kind == sem::TypeKind::Cell) {
        auto data = source.cell(semantic);
        result = destination.cell(type(data.element, {}, depth + 1), data.atomic);
    } else if (metadata.kind == sem::TypeKind::Guard) {
        auto data = source.guard(semantic);
        result = destination.guard(data.kind, type(data.element, {}, depth + 1));
    } else if (metadata.kind == sem::TypeKind::Span) {
        auto data = source.span(semantic);
        result = destination.span(type(data.element, {}, depth + 1), data.writable);
    } else if (metadata.kind == sem::TypeKind::Owner) {
        auto data = source.owner(semantic);
        result = destination.owner(data.kind, type(data.element, {}, depth + 1));
    } else if (metadata.kind == sem::TypeKind::Function) {
        auto signature = source.function(semantic);
        mir::FunctionType lowered;
        lowered.unsafe = signature.unsafe;
        lowered.variadic = signature.variadic;
        lowered.stdcall = signature.stdcall;
        lowered.conventions = signature.conventions;
        lowered.borrows_environment = signature.borrows_environment;
        lowered.result = type(signature.result, {}, depth + 1);
        lowered.borrow_contract = concrete_contract(lowered.result, signature.borrow_contract);
        for (auto parameter : signature.parameters) {
            lowered.parameters.push_back(type(parameter, {}, depth + 1));
        }
        cfg::specialize_function_contract(destination, lowered);
        result = destination.function(std::move(lowered));
    } else if (metadata.kind == sem::TypeKind::Record || metadata.kind == sem::TypeKind::Tuple) {
        auto record = source.record(semantic);
        if (metadata.kind == sem::TypeKind::Tuple) {
            std::vector<mir::TypeId> elements;
            for (auto field : record.fields) {
                elements.push_back(type(field.type, {}, depth + 1));
            }
            result = destination.tuple(elements);
        } else if (record.coroutine) {
            result = coroutine_type(semantic, depth);
        } else {
            result = destination.record(metadata.name);
            types_[semantic.value] = result;
            destination.record(result).noncopyable = record.noncopyable;
            destination.record(result).immovable = record.immovable;
            destination.record(result).scoped = record.scoped;
            destination.record(result).iterator_state = record.iterator_state;
            destination.record(result).view_iterator = source.view_iterator(semantic);
            destination.record(result).closure = bool(record.closure);
            destination.record(result).deferred_sink = record.deferred_sink;
            destination.record(result).repr_c = record.repr_c;
            destination.record(result).declaration_order = record.declaration_order;
            destination.record(result).column_storage = record.columns;
            destination.record(result).column_view = record.column_view;
            destination.record(result).c_layout = record.c_layout;
            destination.record(result).union_layout = record.union_layout;
            if (metadata.definition && source[metadata.definition].name == "gpu.TextureRead") {
                auto format = cfg::TextureFormat::None;
                if (metadata.arguments.size() == 1 && metadata.arguments[0].type) {
                    const auto& name = source[metadata.arguments[0].type].name;
                    for (auto supported :
                         {cfg::TextureFormat::R32Float, cfg::TextureFormat::Rgba16Float,
                          cfg::TextureFormat::Rgba32Float}) {
                        if (cfg::texture_format_name(supported) == name) {
                            format = supported;
                        }
                    }
                }
                if (format == cfg::TextureFormat::None) {
                    c_.diagnostics.error(
                        "E0250", local_origin_.file ? local_origin_ : metadata.origin,
                        "unsupported texture format in '" + metadata.name +
                            "'; use gpu.R32Float, gpu.Rgba16Float or gpu.Rgba32Float");
                }
                destination.record(result).texture = format;
            }
            destination.record(result).simd = record.simd;
            destination.record(result).transparent = record.transparent;
            destination.record(result).alignment = record.alignment;
            destination.record(result).send_answer = asserted(cfg::Capability::Send);
            destination.record(result).sync_answer = asserted(cfg::Capability::Sync);
            if (record.matrix) {
                destination.record(result).matrix = matrix_role(source, semantic);
                if (destination.record(result).matrix == cfg::MatrixRole::None) {
                    c_.diagnostics.emit({Severity::Error,
                                         "E0250",
                                         "'" + metadata.name +
                                             "' needs a role: tile.Left, "
                                             "tile.Right or tile.Accumulator",
                                         local_origin_.file ? local_origin_ : metadata.origin,
                                         {},
                                         {"a fragment's Role says which operand of mma it is"},
                                         {}});
                }
            }
            if (record.simd) {
                if (auto problem = simd_shape_problem(source, semantic); !problem.empty()) {
                    Diagnostic diagnostic{Severity::Error,
                                          "E0250",
                                          problem,
                                          local_origin_.file ? local_origin_ : metadata.origin,
                                          {},
                                          {"use 2 to 16 lanes of at most 64 bytes in all"},
                                          {}};
                    for (auto link = local_instance_;
                         link && instances[link - 1].parent && diagnostic.labels.size() < 8;
                         link = instances[link - 1].parent) {
                        diagnostic.labels.push_back(
                            {instances[link - 1].requested_at, "requested by this instantiation"});
                    }
                    c_.diagnostics.emit(std::move(diagnostic));
                }
            }
            if (record.columns) {
                auto rows = source.array(record.fields[0].type);
                auto element = type(rows.element, {}, depth + 1);
                if (element && destination[element].kind == mir::TypeKind::Record) {
                    auto fields = destination.record(element).fields;
                    for (const auto& field : fields) {
                        // Made before the record is reached: a new type may move the type
                        // table, and with it a reference taken to the record first.
                        auto column = destination.array(field.type, rows.count.value);
                        destination.record(result).fields.push_back(
                            {field.name, column, true, field.span, {}});
                    }
                }
            } else {
                for (auto field : record.fields) {
                    auto lowered = type(field.type, {}, depth + 1);
                    destination.record(result).fields.push_back(
                        {field.name, lowered, field.mutable_field, field.span, field.c_layout});
                }
            }
            bool conditional_drop =
                !record.drop_condition.empty() &&
                std::none_of(record.drop_condition.begin(), record.drop_condition.end(),
                             [&](auto condition) {
                                 return source.contains_opaque(condition, true)
                                            ? destination.needs_drop(type(condition, {}, depth + 1))
                                            : source.needs_drop(condition);
                             });
            if (record.destructor && !conditional_drop) {
                std::vector<sem::Argument> arguments = metadata.arguments;
                auto destructor = request(record.destructor, std::move(arguments),
                                          c_.ast[metadata.declaration].span);
                destination.record(result).destructor = destructor;
            }
        }
    } else if (metadata.kind == sem::TypeKind::Enum) {
        auto enumeration = source.enumeration(semantic);
        result = destination.enumeration(metadata.name, enumeration.family);
        destination.enumeration(result).noncopyable = enumeration.noncopyable;
        destination.enumeration(result).scoped = enumeration.scoped;
        destination.enumeration(result).send_answer = asserted(cfg::Capability::Send);
        destination.enumeration(result).sync_answer = asserted(cfg::Capability::Sync);
        types_[semantic.value] = result;
        for (auto variant : enumeration.variants) {
            auto payload = type(variant.payload, {}, depth + 1);
            destination.enumeration(result).variants.push_back(
                {variant.name, payload, variant.span});
        }
        if (enumeration.representation) {
            destination.enumeration(result).representation =
                type(enumeration.representation, {}, depth + 1);
            destination.enumeration(result).raw_values = enumeration.raw_values;
        }
    } else if (metadata.kind == sem::TypeKind::Array) {
        auto data = source.array(semantic);
        auto element = type(data.element, {}, depth + 1);
        result = destination.array(element, data.count.value);
    } else if (metadata.kind == sem::TypeKind::Pointer ||
               metadata.kind == sem::TypeKind::Reference) {
        auto data = source.pointer(semantic);
        auto element = type(data.element, {}, depth + 1);
        result =
            destination.pointer(element, data.writable, metadata.kind == sem::TypeKind::Reference,
                                data.volatile_access, data.owning);
    }
    types_[semantic.value] = result;
    return result;
}
mir::FunctionId Instances::request(sem::FunctionId declaration,
                                   std::vector<sem::Argument> arguments, SourceSpan origin,
                                   uint32_t parent) {
    // Device calls can share the same source helper with host calls. When there are
    // overrides, keep their instance graphs distinct down to the actual variant call.
    const auto& overrides = c_.semantics.gpu_overrides;
    const auto& requested = c_.semantics.functions[declaration.value];
    bool device = !overrides.empty() && (requested.gpu_entry || requested.gpu_target ||
                                         (parent && instances[parent - 1].device));
    if (device) {
        if (auto variant = overrides.find(declaration.value); variant != overrides.end()) {
            declaration = variant->second;
        }
    }
    const auto& target = c_.semantics.functions[declaration.value];
    if (target.gpu_target && target.unbuilt) {
        auto profile = c_.module.device_target();
        c_.diagnostics.emit(
            {Severity::Error,
             "E0621",
             "no implementation of '" + target.qualified_name + "' for " +
                 (profile ? profile->name : "this compilation without a GPU target"),
             origin,
             {{target.span, "a target-specific implementation is declared here"}},
             {"provide an unannotated fallback or select a matching --gpu-target"},
             {}});
        return {};
    }
    // A paired function whose reference is active is never built: its reference is.
    if (const auto& paired = c_.semantics.functions[declaration.value]; paired.reference_active) {
        declaration = paired.reference;
    }
    if (const auto& selected = c_.semantics.functions[declaration.value]; selected.unbuilt) {
        c_.diagnostics.emit({Severity::Error,
                             "E0830",
                             "'" + selected.qualified_name + "' is unavailable on this target",
                             origin,
                             {{selected.span, "declared here"}},
                             {},
                             {}});
        return {};
    }
    // Leaf functions cannot reach another variant. Kernel entries and selected
    // implementations already have a unique, device-only declaration.
    bool split = device && !target.gpu_entry && !target.gpu_target && !target.external &&
                 (!target.calls.empty() || target.staged || target.dependent_metadata);
    std::string key = std::to_string(declaration.value);
    if (split) {
        key += ":device";
    }
    for (auto& argument : arguments) {
        // Extent brands cannot distinguish executable instances.
        argument = c_.semantics.types.erase_brands(c_.semantics.types.substitute(argument, {}));
        if (!argument.type) {
            if (auto problem = c_.semantics.types.invalid_problem(argument.size);
                !problem.empty()) {
                invalid_size(problem, origin, parent);
                return {};
            }
        }
        key += argument.type ? ":t" + std::to_string(argument.type.value)
                             : ":n" + std::to_string(argument.size.value);
    }
    if (auto found = functions_.find(key); found != functions_.end()) {
        return found->second;
    }
    unsigned depth = parent ? instances[parent - 1].depth + 1 : 0;
    bool specialized = !arguments.empty() || c_.semantics.functions[declaration.value].staged ||
                       c_.semantics.functions[declaration.value].dependent_metadata;
    if ((specialized && specialized_ >= specialization_limit) || depth >= 64) {
        Diagnostic diagnostic{Severity::Error,
                              "E0252",
                              "generic instantiation exceeds the instance count (" +
                                  std::to_string(specialization_limit) + ") or depth (64) limit",
                              origin,
                              {},
                              {},
                              {}};
        for (unsigned i = 0; parent && i < 8; ++i) {
            auto& previous = instances[parent - 1];
            diagnostic.labels.push_back({previous.requested_at, "requested by this instantiation"});
            parent = previous.parent;
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return {};
    }
    specialized_ += specialized;
    if (c_.semantics.functions[declaration.value].staged ||
        c_.semantics.functions[declaration.value].dependent_metadata) {
        std::vector<SourceSpan> requested;
        for (auto link = parent; link && instances[link - 1].parent && requested.size() < 8;
             link = instances[link - 1].parent) {
            requested.push_back(instances[link - 1].requested_at);
        }
        declaration = c_.collect_state->expand(declaration, arguments, origin, requested);
        arguments.clear();
        if (!c_.ok()) {
            return {};
        }
    }
    const auto& semantic = c_.semantics.functions[declaration.value];
    Instance instance;
    instance.declaration = declaration;
    instance.arguments = std::move(arguments);
    instance.requested_at = origin;
    instance.parent = parent;
    instance.depth = depth;
    instance.device = device;
    if (semantic.generics.size() != instance.arguments.size()) {
        c_.diagnostics.error("E0252", origin, "unbound generic arguments during instantiation");
        return {};
    }
    for (size_t i = 0; i < semantic.generics.size(); ++i) {
        instance.substitutions.emplace(semantic.generics[i].value, instance.arguments[i]);
    }
    if (c_.semantics.generic_literals.contains(declaration.value)) {
        std::vector<SourceSpan> requested{origin};
        for (auto link = parent; link && instances[link - 1].parent && requested.size() < 8;
             link = instances[link - 1].parent) {
            requested.push_back(instances[link - 1].requested_at);
        }
        c_.collect_state->check_instance_literals(declaration, instance.substitutions, requested);
    }
    if (semantic.const_function) {
        auto allowed = [&](sem::TypeId type) {
            return meta::constant_capable(
                c_.semantics.types, c_.semantics.types.substitute(type, instance.substitutions));
        };
        bool valid =
            semantic.result == sem::builtin(mir::Builtin::Void) || allowed(semantic.result);
        for (const auto& parameter : semantic.parameters) {
            valid &= allowed(parameter.type);
        }
        for (const auto& local : semantic.locals) {
            if (local.type) {
                valid &= allowed(local.type);
            }
        }
        if (!valid) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0351",
                                 "const function specialization requires constant-capable values",
                                 origin,
                                 {{semantic.span, "const function is declared here"}},
                                 {},
                                 {}});
            return {};
        }
    }
    instance.function = mir::FunctionId{static_cast<uint32_t>(c_.module.functions.size())};
    functions_[key] = instance.function;
    c_.module.functions.emplace_back();
    instances.push_back(instance);
    // Register before descending through signatures or destructors, allowing recursion.
    mir::Function function;
    function.name = semantic.qualified_name;
    function.symbol = semantic.symbol;
    function.gpu_target = semantic.gpu_target;
    if (semantic.gpu_target) {
        c_.module.device_operations = true;
    }
    if (split) {
        function.symbol = stable_symbol(semantic.qualified_name, "device:" + semantic.symbol);
    }
    // Builtin witnesses and staged instances belong to every unit that reaches them;
    // assigning them to core would make its object depend on the importing program.
    assign_unit(function, semantic,
                split || !instance.arguments.empty() || semantic.expansion_origin ||
                    semantic.builtin_witness);
    if (!instance.arguments.empty()) {
        std::string identity = "instance:" + function.symbol;
        for (const auto& argument : instance.arguments) {
            identity += ":" + identities_.argument(argument);
        }
        function.symbol = unique_symbol(stable_symbol(semantic.qualified_name, identity));
        function.name += "<";
        bool first = true;
        for (size_t i = 0; i < instance.arguments.size(); ++i) {
            auto argument = instance.arguments[i];
            // A callback that uses no effects binds an effect variable to the empty set;
            // its instance is named as before effect variables existed.
            if (argument.type && c_.semantics.types[argument.type].kind == sem::TypeKind::Effects &&
                c_.semantics.types.effect_set(argument.type) == sem::EffectSetType{}) {
                continue;
            }
            function.name += first ? "" : ", ";
            first = false;
            function.name += argument.type ? c_.semantics.types[argument.type].name
                                           : std::to_string(argument.size.value);
        }
        function.name += ">";
    }
    function.span = semantic.span;
    function.external = semantic.external;
    function.variadic = semantic.variadic;
    function.stdcall = semantic.stdcall;
    function.exported = semantic.exported;
    function.traced = semantic.traced;
    function.cpu_features = semantic.cpu_features;
    function.naked = semantic.naked;
    function.placement = semantic.placement;
    function.inline_policy = semantic.inline_policy;
    function.cold = semantic.cold;
    function.no_trap = semantic.no_trap;
    function.no_alloc = semantic.no_alloc;
    function.allocates = semantic.allocates;
    function.unsafe = semantic.unsafe;
    function.borrow_contract =
        sem::effective_borrow_contract(c_.semantics.types, semantic, instance.substitutions);
    function.disjoint_result = semantic.disjoint_result;
    // Calls of an async instance produce its frame; the body returns the output.
    auto facing = type(semantic.result, instance.substitutions);
    function.result = semantic.coroutine() ? type(semantic.output, instance.substitutions) : facing;
    if (c_.module.types[function.result].kind == mir::TypeKind::Float) {
        function.device_builtin = semantic.device_builtin;
    }
    // A `?Owned` dependency is vacuous once the concrete result owns no views.
    if (!c_.module.types.scoped(facing)) {
        function.borrow_contract = {};
    } else {
        function.borrow_contract = concrete_contract(facing, function.borrow_contract);
    }
    for (auto parameter : semantic.parameters) {
        function.parameters.push_back({parameter.name, parameter.label,
                                       type(parameter.type, instance.substitutions),
                                       parameter.convention});
    }
    for (const auto& slot :
         sem::concrete_evidence(c_.semantics, semantic, instance.substitutions)) {
        assert((slot.effect || slot.region) && "an instance binds every effect variable");
        auto name = slot.region ? std::string("evidence.region")
                    : slot.row_member
                        ? "evidence." + std::string(c_.atoms.get(c_.ast[slot.syntax].name)) + "." +
                              c_.semantics.protocols[slot.effect.value].name
                        : sem::evidence_name(c_.semantics, slot.effect);
        function.parameters.push_back({std::move(name), "_", type(slot.type), slot.convention});
    }
    if (!instance.substitutions.empty()) {
        cfg::specialize_body_contract(c_.module.types, function, facing);
    }
    if (semantic.polls) {
        // A generator's Iterator.next takes no context; an async generator's poll_next does.
        const auto& polled = c_.semantics.functions[semantic.polls.value];
        if (polled.generator && !polled.async) {
            next_entry(function);
        } else {
            poll_entry(function);
        }
    }
    c_.module.functions[instance.function.value] = std::move(function);
    return instance.function;
}
cfg::BorrowContract Instances::concrete_contract(mir::TypeId result,
                                                 const cfg::BorrowContract& contract) {
    if (contract.components.empty()) {
        return contract;
    }
    auto canonical = cfg::canonical_contract(c_.module.types, result, contract, true);
    return canonical ? *canonical : contract;
}
// A frame instance: the body is requested first so a recursive async call finds
// the placeholder. Residency and layout are filled by layout_coroutines.
mir::TypeId Instances::coroutine_type(sem::TypeId semantic, unsigned depth) {
    auto& source = c_.semantics.types;
    auto& destination = c_.module.types;
    auto metadata = source[semantic];
    auto record = source.record(semantic);
    auto result = destination.coroutine(metadata.name, {});
    types_[semantic.value] = result;
    const auto& function = c_.semantics.functions[record.coroutine.value];
    auto output = source.substitute(function.output, source.environment(semantic));
    mir::CoroutineType frame;
    for (const auto& field : record.fields) {
        frame.inputs.push_back(type(field.type, {}, depth + 1));
    }
    frame.output = type(output, {}, depth + 1);
    auto environment = source.environment(semantic);
    auto bound = [&](sem::TypeId type) {
        return type ? source.substitute(type, environment) : type;
    };
    frame.kind = function.coroutine_kind();
    auto element = bound(function.element);
    auto asked = bound(function.request);
    frame.poll =
        type(sem::step_value(c_.semantics, frame.kind, output, element, asked), {}, depth + 1);
    if (cfg::coroutine_has(frame.kind, cfg::CoroutineKind::Requests)) {
        frame.resume = type(source.optional(bound(function.answer)), {}, depth + 1);
    }
    if (cfg::coroutine_has(frame.kind, cfg::CoroutineKind::Awaits) &&
        !c_.module.coroutine_context) {
        c_.module.coroutine_context =
            type(source.pointer(c_.semantics.context_type, false, true), {}, depth + 1);
    }
    // The inputs are stored first: the body's instance decides from them whether its
    // result is scoped (a frame borrowing an argument or a handler) and keeps its contract.
    destination.coroutine(result) = std::move(frame);
    auto body = request(record.coroutine, metadata.arguments, c_.ast[metadata.declaration].span);
    destination.coroutine(result).body = body;
    return result;
}
void Instances::poll_entry(mir::Function& function) {
    auto origin = function.span;
    function.artificial = true;
    for (const auto& parameter : function.parameters) {
        function.locals.push_back({parameter.name, parameter.type, origin,
                                   parameter.convention != cfg::Convention::Borrowing, true,
                                   parameter.convention});
    }
    mir::LocalId reference{3}, polled{4};
    function.locals.push_back({"", c_.module.coroutine_context, origin, true});
    function.locals.push_back({"", function.result, origin, true});
    function.blocks.resize(2);
    auto& instructions = function.blocks[1].instructions;
    mir::Instruction address;
    address.op = cfg::Op::Address;
    address.span = origin;
    address.place = {mir::LocalId{2}, {}};
    address.result = reference;
    instructions.push_back(address);
    mir::Instruction poll;
    poll.op = cfg::Op::CoroutinePoll;
    poll.span = origin;
    poll.place = {mir::LocalId{1}, {}};
    poll.operands = {reference};
    poll.result = polled;
    instructions.push_back(poll);
    function.blocks[1].terminator = {cfg::TermKind::Return, origin, polled, {}, {}};
}
void Instances::next_entry(mir::Function& function) {
    auto origin = function.span;
    function.artificial = true;
    const auto& self = function.parameters[0];
    function.locals.push_back({self.name, self.type, origin, true, true, self.convention});
    mir::LocalId element{2};
    function.locals.push_back({"", function.result, origin, true});
    function.blocks.resize(2);
    mir::Instruction resume;
    resume.op = cfg::Op::CoroutinePoll;
    resume.span = origin;
    resume.place = {mir::LocalId{1}, {}};
    resume.result = element;
    function.blocks[1].instructions.push_back(resume);
    function.blocks[1].terminator = {cfg::TermKind::Return, origin, element, {}, {}};
}
mir::TypeId Instances::dynamic_type(sem::TypeId semantic, unsigned depth) {
    auto& semantics = c_.semantics;
    auto& module = c_.module;
    auto data = semantics.types.dynamic(semantic);
    auto protocol = semantics.protocols[data.protocol.value];
    if (!dynamic_origin_.file) {
        dynamic_origin_ = c_.ast[protocol.syntax].span;
    }
    dynamic_budget(2 + data.bindings.size(), depth);
    mir::InterfaceId interface{static_cast<uint32_t>(module.interfaces.size())};
    auto result = module.types.dynamic(
        semantics.types[semantic].name,
        {interface, data.send, data.sync, data.copyable, data.bitwise_copyable});
    types_[semantic.value] = result;
    module.interfaces.push_back({result, {mir::FunctionId{}}, {}, {}});
    module.interfaces[interface.value].scoped_views = protocol.scoped;
    interface_types_.push_back(semantic);
    if (data.callable_signature) {
        module.interfaces[interface.value].call_mode = data.call_mode;
        auto callable = semantics.types.function(data.callable_signature);
        mir::FunctionId method{static_cast<uint32_t>(module.functions.size())};
        module.functions.emplace_back();
        mir::Function signature;
        signature.name = semantics.types[semantic].name + ".call";
        signature.symbol = unique_symbol(
            stable_symbol("callable_signature", "callable-signature:" + identities_.of(semantic)));
        signature.unit_kind = cfg::UnitKind::Instance;
        signature.external = true;
        signature.dynamic_interface = interface;
        signature.dynamic_slot = {1};
        signature.dynamic_name = "call";
        signature.unsafe = callable.unsafe;
        signature.span = dynamic_origin_;
        signature.result = type(callable.result);
        auto receiver = data.call_mode == cfg::CallMode::Consuming
                            ? module.types.owner(cfg::OwnerKind::Unique, result)
                            : result;
        signature.parameters.push_back(
            {"self", "_", receiver, cfg::call_convention(data.call_mode)});
        signature.borrow_contract = cfg::receiver_contract(callable);
        for (size_t i = 0; i < callable.parameters.size(); ++i) {
            signature.parameters.push_back(
                {"", "_", type(callable.parameters[i]), callable.convention(i)});
        }
        module.functions[method.value] = std::move(signature);
        module.interfaces[interface.value].methods.push_back(method);
        dynamic_budget(1);
        for (auto mode : {cfg::CallMode::Read, cfg::CallMode::Mutating, cfg::CallMode::Consuming}) {
            if (mode < data.call_mode ||
                (mode == cfg::CallMode::Consuming && callable.borrows_environment)) {
                continue;
            }
            for (unsigned mask = 0; mask < 4; ++mask) {
                bool send = mask & 1, sync = mask & 2;
                if ((send && !data.send) || (sync && !data.sync) ||
                    (mode == data.call_mode && send == data.send && sync == data.sync)) {
                    continue;
                }
                auto ancestor = data;
                ancestor.call_mode = mode;
                ancestor.protocol_name = mode == cfg::CallMode::Read       ? "Call"
                                         : mode == cfg::CallMode::Mutating ? "CallMut"
                                                                           : "CallOnce";
                ancestor.send = send;
                ancestor.sync = sync;
                auto lowered = type(semantics.types.dynamic(std::move(ancestor)), {}, depth + 1);
                module.interfaces[interface.value].ancestors.push_back(
                    module.types.dynamic(lowered).interface);
                dynamic_budget(1);
            }
        }
        return result;
    }
    for (auto [member, binding] : data.bindings) {
        // An associated effect's binding shapes handler parameters; it is not a type.
        if (semantics.types[binding].kind == sem::TypeKind::Effects) {
            continue;
        }
        auto lowered = type(binding, {}, depth + 1);
        module.interfaces[interface.value].bindings.emplace_back(c_.atoms.get(member), lowered);
    }
    std::unordered_map<uint32_t, mir::FunctionId> names;
    for (auto requirement : protocol.inherited_requirements) {
        const auto& source = semantics.functions[requirement.value];
        auto key = (uint64_t(semantic.value) << 32) | requirement.value;
        if (auto found = names.find(source.name.value); found != names.end()) {
            dynamic_methods_[key] = found->second;
            continue;
        }
        dynamic_budget(1);
        mir::FunctionId method{static_cast<uint32_t>(module.functions.size())};
        module.functions.emplace_back();
        names[source.name.value] = method;
        dynamic_methods_[key] = method;
        mir::Function signature;
        signature.name =
            semantics.types[semantic].name + "." + std::string(c_.atoms.get(source.name));
        signature.symbol = unique_symbol(
            stable_symbol("dynamic_signature", "dynamic-signature:" + identities_.of(semantic) +
                                                   ":" + std::string(c_.atoms.get(source.name))));
        signature.unit_kind = cfg::UnitKind::Instance;
        signature.external = true;
        signature.dynamic_interface = interface;
        signature.dynamic_name = c_.atoms.get(source.name);
        signature.dynamic_slot = {
            static_cast<uint32_t>(module.interfaces[interface.value].methods.size())};
        signature.unsafe = source.unsafe;
        signature.span = source.span;
        module.interfaces[interface.value].methods.push_back(method);
        sem::Substitution substitution{{source.generics.front().value, {semantic, {}}}};
        signature.result = type(source.result, substitution, depth + 1);
        signature.borrow_contract = concrete_contract(
            signature.result,
            sem::effective_borrow_contract(semantics.types, source, substitution));
        for (auto parameter : source.parameters) {
            signature.parameters.push_back({parameter.name, parameter.label,
                                            type(parameter.type, substitution, depth + 1),
                                            parameter.convention});
        }
        for (const auto& slot : sem::concrete_evidence(semantics, source, substitution)) {
            if (slot.effect) {
                signature.parameters.push_back(
                    {sem::evidence_name(semantics, slot.effect), "_",
                     type(semantics.effect_object(slot.effect), {}, depth + 1), slot.convention});
            }
        }
        cfg::specialize_body_contract(module.types, signature, signature.result);
        module.functions[method.value] = std::move(signature);
    }
    for (auto parent : protocol.closure) {
        const auto& ancestor = semantics.protocols[parent.value];
        const auto& bounds = semantics.types.parameter(
            std::get<sem::ParameterId>(semantics.types[ancestor.self].data));
        for (unsigned mask = 0; mask != 4; ++mask) {
            bool send = mask & 1, sync = mask & 2;
            if ((send && !data.send) || (sync && !data.sync) || (bounds.send && !send) ||
                (bounds.sync && !sync) ||
                (parent == data.protocol && send == data.send && sync == data.sync)) {
                continue;
            }
            sem::DynamicType derived{parent,          ancestor.name,          {}, send, sync,
                                     bounds.copyable, bounds.bitwise_copyable};
            std::unordered_set<uint32_t> members;
            for (auto member : semantics.types.protocol_associated[parent.value]) {
                members.insert(semantics.types.associated_types[member.value].name.value);
            }
            for (auto binding : data.bindings) {
                if (members.contains(binding.first.value)) {
                    derived.bindings.push_back(binding);
                }
            }
            auto parent_type = semantics.types.dynamic(std::move(derived));
            auto lowered = type(parent_type, {}, depth + 1);
            auto target = module.types.dynamic(lowered).interface;
            module.interfaces[interface.value].ancestors.push_back(target);
            dynamic_budget(1);
        }
    }
    return result;
}
mir::WitnessId Instances::witness(sem::TypeId concrete, sem::TypeId erased, SourceSpan origin,
                                  uint32_t parent, unsigned depth) {
    concrete = c_.semantics.types.representation(concrete);
    auto key = std::to_string(concrete.value) + ":" + std::to_string(erased.value);
    if (auto found = witnesses_.find(key); found != witnesses_.end()) {
        return found->second;
    }
    dynamic_origin_ = origin;
    dynamic_budget(2, depth);
    auto& semantics = c_.semantics;
    auto& module = c_.module;
    auto interface = module.types.dynamic(type(erased)).interface;
    auto payload = type(concrete);
    mir::WitnessId result{static_cast<uint32_t>(module.witnesses.size())};
    module.witnesses.push_back({interface, payload, {mir::FunctionId{}}, {}, {}});
    module.witnesses[result.value].symbol = unique_symbol(stable_symbol(
        "witness", "witness:" + identities_.of(concrete) + ":" + identities_.of(erased)));
    witnesses_[key] = result;
    const auto erased_data = semantics.types.dynamic(erased);
    if (erased_data.callable_signature) {
        module.witnesses[result.value].methods.push_back(callable_entry(
            concrete, erased, origin, parent, erased_data.call_mode == cfg::CallMode::Consuming));
        dynamic_budget(1);
    } else {
        auto protocol = semantics.protocols[semantics.types.dynamic(erased).protocol.value];
        const auto metadata = semantics.types[concrete];
        std::unordered_set<uint32_t> names;
        for (auto requirement : protocol.inherited_requirements) {
            if (!names.insert(semantics.functions[requirement.value].name.value).second) {
                continue;
            }
            auto target = semantics.witness(concrete, requirement);
            if (!target) {
                c_.diagnostics.error("E0251", origin, "missing resolved protocol implementation");
                module.witnesses[result.value].methods.push_back({});
                continue;
            }
            auto arguments = semantics.functions[target.value].default_owner
                                 ? std::vector<sem::Argument>{{concrete, {}}}
                                 : metadata.arguments;
            for (const auto& evidence : semantics.functions[target.value].evidence) {
                // A witness cannot use a region (E0704: no requirement does); it has no handler.
                if (!evidence.region) {
                    arguments.push_back({semantics.effect_object(evidence.effect), {}});
                }
            }
            auto function = request(target, std::move(arguments), origin, parent);
            module.witnesses[result.value].methods.push_back(function);
            dynamic_budget(1);
        }
    }
    auto ancestors = module.interfaces[interface.value].ancestors;
    for (auto ancestor : ancestors) {
        dynamic_budget(1);
        mir::WitnessId target;
        // Scoped environments have no owning representation. Their view tables
        // reserve the same ancestor slots, but cannot supply an owning-only call.
        if (!(semantics.types.scoped(concrete) &&
              module.interfaces[ancestor.value].call_mode == cfg::CallMode::Consuming)) {
            target =
                witness(concrete, interface_types_.at(ancestor.value), origin, parent, depth + 1);
        }
        module.witnesses[result.value].ancestors.push_back(target);
    }
    return result;
}
mir::FunctionId Instances::request_column_span(sem::FunctionId accessor, sem::TypeId row,
                                               sem::TypeId element, uint32_t field,
                                               SourceSpan origin, uint32_t parent) {
    std::vector<sem::Argument> arguments{{row, {}}, {element, {}}};
    // Older core modules take the field as a value argument.
    if (c_.semantics.functions[accessor.value].generics.size() == 3) {
        arguments.push_back({{}, {field, {}}});
    }
    return request(accessor, std::move(arguments), origin, parent);
}

void Instances::prepare() {
    auto& semantics = c_.semantics;
    auto& module = c_.module;
    const auto& analyzed = c_.analysis_scope;
    bool reached =
        c_.options.lowering == LoweringScope::Reached && c_.options.body_scope == BodyScope::All;
    bool lower_all = c_.options.lowering != LoweringScope::Analyzed && !reached &&
                     c_.options.body_scope == BodyScope::All;
    bool lower_witnesses = c_.options.lowering == LoweringScope::Everything;
    if (reached) {
        c_.unlowered_modules.assign(c_.source_modules.size(), false);
    }
    auto deferred = [&](uint32_t i) {
        const auto& function = semantics.functions[i];
        if (!reached || (i < analyzed.size() && analyzed[i]) || function.external ||
            function.exported || function.naked || function.placement != cfg::Placement{}) {
            return false;
        }
        auto file = function.syntax ? c_.ast[function.syntax].span.file : FileId{};
        auto owner = file && file.value < c_.file_scopes.size()
                         ? c_.file_scopes[file.value].module.value
                         : 0;
        if (!owner || owner >= c_.source_modules.size()) {
            return false;
        }
        const auto& source = c_.source_modules[owner];
        if (!source.builtin && !standard_module_name(source.name)) {
            return false;
        }
        c_.unlowered_modules[owner] = true;
        return true;
    };
    for (uint32_t i = 1; i < semantics.functions.size() && c_.ok(); ++i) {
        auto& function = semantics.functions[i];
        if ((lower_all || reached || (i < analyzed.size() && analyzed[i])) &&
            function.generics.empty() && !function.expansion_origin && !function.type_function &&
            !function.requirement && !function.group_expansion && !function.gpu_target &&
            (!function.unbuilt || function.reference_active) &&
            function.primitive == sem::Primitive::None &&
            (!function.builtin_witness || lower_witnesses) && !deferred(i)) {
            auto id = request(sem::FunctionId{i}, {}, function.span);
            if (semantics.main.value == i) {
                c_.module.main = id;
            }
        }
    }
    for (auto initializer : semantics.initializers) {
        if (!c_.ok()) {
            break;
        }
        c_.module.initializers.push_back(
            request(initializer, {}, semantics.functions[initializer.value].span));
    }
    auto add_entry = [&](const sem::Entry& kernel, mir::FunctionId function) {
        if (!function) {
            return;
        }
        mir::Entry entry;
        entry.name = semantics.functions[kernel.function.value].qualified_name;
        entry.function = function;
        module.functions[function.value].gpu_entry = true;
        entry.span = kernel.span;
        entry.arguments = type(kernel.arguments);
        if (kernel.reference) {
            entry.reference = type(kernel.reference);
        }
        entry.stage = kernel.stage;
        entry.group_threads = kernel.group_threads;
        entry.info = type(kernel.info);
        if (kernel.stage != cfg::EntryStage::Compute) {
            entry.stage_struct = type(kernel.stage_struct);
            entry.output = kernel.output ? type(kernel.output) : mir::TypeId{};
            entry.position = kernel.position;
            entry.varyings = kernel.varyings;
            entry.discards = kernel.discards;
        }
        for (const auto& parameter : kernel.parameters) {
            entry.parameters.push_back({static_cast<mir::EntryParameter::Kind>(parameter.kind),
                                        type(parameter.host), type(parameter.device),
                                        parameter.argument, parameter.count});
        }
        module.entries.push_back(std::move(entry));
    };
    // Resolving a callable can reach a trusted body outside the initial analysis scope.
    // Keep its kernels available for the same on-demand lookup as generic kernels.
    std::unordered_map<uint32_t, size_t> deferred_kernels;
    for (size_t index = 0; index < semantics.entries.size() && c_.ok(); ++index) {
        const auto& kernel = semantics.entries[index];
        auto i = kernel.function.value;
        if (kernel.generic || (!lower_all && !reached && (i >= analyzed.size() || !analyzed[i]))) {
            if (kernel.stage == cfg::EntryStage::Compute) {
                deferred_kernels.emplace(i, index);
            }
            continue;
        }
        add_entry(kernel, request(kernel.function, {}, kernel.span));
    }
    for (const auto& test : semantics.tests) {
        if (c_.options.test && test.registered && c_.ok()) {
            module.tests.push_back({test.name, request(test.entry, {}, test.span), test.span,
                                    test.returns_result, test.traps, test.skip});
        }
    }
    // Lowering a type can request its destructor, and instantiating a body can create
    // types: repeat until neither adds work.
    uint32_t processed = 0;
    uint32_t typed = 1;
    while (c_.ok() && (processed < instances.size() || typed < semantics.types.size())) {
        for (; processed < instances.size() && c_.ok(); ++processed) {
            auto index = processed;
            auto& instance = instances[index];
            auto& function = semantics.functions[instance.declaration.value];
            local_instance_ = index + 1;
            for (auto local : function.locals) {
                if (semantics.types.effect_row(local.type)) {
                    continue;
                }
                local_origin_ = local.span;
                type(local.type, instance.substitutions);
            }
            local_origin_ = {};
            local_instance_ = 0;
            for (auto conversion : function.dynamic_conversions) {
                const auto& info = semantics.info[conversion.value];
                auto output = semantics.types.substitute(info.type, instance.substitutions);
                type(output);
                if (info.resolution == sem::Resolution::DynamicUpcast) {
                    continue;
                }
                auto operand = c_.ast[c_.ast.children(conversion)[0]].operand();
                auto input = semantics.types.substitute(semantics.info[operand.value].type,
                                                        instance.substitutions);
                bool reference = semantics.types[input].kind == sem::TypeKind::Reference;
                auto concrete = reference ? semantics.types.pointer(input).element
                                          : semantics.types.owner(input).element;
                auto erased = reference ? semantics.types.pointer(output).element
                                        : semantics.types.owner(output).element;
                if (concrete == erased) {
                    instance.witnesses[conversion.value] = {};
                    continue;
                }
                instance.witnesses[conversion.value] =
                    witness(concrete, erased, c_.ast[conversion].span, index + 1);
            }
            for (auto call : function.callable_calls) {
                const auto& information = semantics.info[call.value];
                auto receiver = semantics.types.substitute(
                    semantics.info[information.receiver.value].type, instance.substitutions);
                auto contract = semantics.types.substitute(information.callable_contract,
                                                           instance.substitutions);
                auto kind = semantics.types[receiver].kind;
                if (kind == sem::TypeKind::Dynamic || kind == sem::TypeKind::Owner) {
                    auto lowered = type(contract);
                    auto interface = module.types.dynamic(lowered).interface;
                    instance.calls[call.value] = module.interfaces[interface.value].methods[1];
                } else {
                    instance.calls[call.value] =
                        callable_entry(receiver, contract, c_.ast[call].span, index + 1);
                }
            }
            for (auto call : function.calls) {
                auto& information = semantics.info[call.value];
                auto arguments = information.arguments;
                for (auto& argument : arguments) {
                    argument = semantics.types.substitute(argument, instance.substitutions);
                }
                auto target = sem::FunctionId{information.target};
                if (auto expansion = semantics.functions[target.value].group_expansion) {
                    target = expansion;
                }
                if (information.resolution == sem::Resolution::DynamicCall) {
                    auto self = arguments.at(0).type;
                    type(self);
                    instance.calls[call.value] =
                        dynamic_methods_.at((uint64_t(self.value) << 32) | target.value);
                    continue;
                }
                if (semantics.functions[target.value].requirement &&
                    semantics.types[arguments.at(0).type].kind == sem::TypeKind::Dynamic) {
                    auto self = arguments.at(0).type;
                    type(self);
                    instance.calls[call.value] =
                        dynamic_methods_.at((uint64_t(self.value) << 32) | target.value);
                    continue;
                }
                if (semantics.functions[target.value].requirement) {
                    auto self = semantics.types.representation(arguments.at(0).type);
                    auto witness = semantics.witness(self, target);
                    if (!witness) {
                        c_.diagnostics.error("E0251", c_.ast[call].span,
                                             "missing resolved protocol implementation");
                        continue;
                    }
                    arguments = semantics.witness_arguments(self, target, witness, arguments);
                    target = witness;
                }
                if (information.resolution == sem::Resolution::KernelReference) {
                    auto function = request(target, arguments, c_.ast[call].span, index + 1);
                    instances[index].calls[call.value] = function;
                    if (auto found = deferred_kernels.find(target.value);
                        found != deferred_kernels.end()) {
                        const auto& kernel = semantics.entries[found->second];
                        if (kernel.generic) {
                            kernel_instance(kernel, arguments, function, c_.ast[call].span);
                        } else {
                            add_entry(kernel, function);
                            deferred_kernels.erase(found);
                        }
                    }
                    continue;
                }
                if (auto view = semantics.column_views.find(call.value);
                    view != semantics.column_views.end() && view->second.growable() &&
                    !arguments.empty()) {
                    auto element = arguments[0].type;
                    auto& types = semantics.types;
                    {
                        auto accessor = semantics.names.find(
                            column_span_name(view->second.storage, view->second.writes));
                        std::vector<mir::FunctionId> spans;
                        if (accessor != semantics.names.end() &&
                            types[element].kind == sem::TypeKind::Record) {
                            auto fields = types.record(element).fields;
                            for (uint32_t k = 0; k < fields.size(); ++k) {
                                spans.push_back(request_column_span(accessor->second, element,
                                                                    fields[k].type, k,
                                                                    c_.ast[call].span, index + 1));
                            }
                        }
                        instances[index].view_calls[call.value] = std::move(spans);
                    }
                }
                if (auto span = semantics.column_spans.find(call.value);
                    span != semantics.column_spans.end()) {
                    instances[index].column_span_calls[call.value] = request_column_span(
                        span->second.accessor, arguments[0].type, arguments[1].type,
                        span->second.field, c_.ast[call].span, index + 1);
                }
                instances[index].calls[call.value] =
                    request(target, std::move(arguments), c_.ast[call].span, index + 1);
            }
        }
        for (; typed < semantics.types.size() && c_.ok(); ++typed) {
            auto id = sem::TypeId{typed};
            auto kind = semantics.types[id].kind;
            // Callable signatures may contain hidden environments and cannot become standalone
            // function-pointer values. Effect sets likewise have no value representation.
            if ((kind == sem::TypeKind::Function &&
                 semantics.types.function(id).borrows_environment) ||
                (kind == sem::TypeKind::Dynamic &&
                 semantics.types.dynamic(id).callable_signature) ||
                kind == sem::TypeKind::Effects) {
                continue;
            }
            if (!meta::compile_only(semantics.types, id) && !semantics.types.symbolic(id)) {
                type(id);
            }
        }
    }
    // Kernel references index the compute-only runtime descriptor. Finish specialization
    // before assigning the compute prefix, and lower references only after this point.
    auto first_shader =
        std::find_if(module.entries.begin(), module.entries.end(), [](const mir::Entry& entry) {
            return entry.stage != cfg::EntryStage::Compute;
        });
    std::stable_partition(first_shader, module.entries.end(), [](const mir::Entry& entry) {
        return entry.stage == cfg::EntryStage::Compute;
    });
    for (uint32_t g = 1; g < semantics.globals.size() && c_.ok(); ++g) {
        const auto& global = semantics.globals[g];
        c_.module.globals.push_back({global.name, type(global.type), global.span,
                                     global.mutable_global, global.external, global.volatile_access,
                                     global.symbol, global.static_storage, global.zeroed,
                                     global.exported, global.placement});
        c_.module.globals.back().owner = global.owner;
        c_.module.statics.push_back({global.zeroed, {}, {}, {}});
    }
    // Match the independent verifier's signature-work bound before handing it
    // source-produced MIR. Dense ancestry with large signatures is a source
    // resource error, not an internal compiler error.
    std::vector<size_t> interface_work(module.interfaces.size());
    for (size_t i = 1; i < module.interfaces.size(); ++i) {
        interface_work[i] = module.interfaces[i].bindings.size();
        for (auto method : module.interfaces[i].methods) {
            if (method) {
                interface_work[i] += 1 + module.functions[method.value].parameters.size();
            }
        }
    }
    size_t signature_work = 0;
    for (const auto& interface : module.interfaces) {
        for (auto ancestor : interface.ancestors) {
            signature_work += interface_work[ancestor.value];
        }
    }
    for (const auto& witness : module.witnesses) {
        for (auto method : witness.methods) {
            if (method) {
                signature_work += 1 + module.functions[method.value].parameters.size();
            }
        }
        for (auto ancestor : witness.ancestors) {
            if (ancestor) {
                signature_work += module.witnesses[ancestor.value].methods.size() - 1;
            }
        }
    }
    if (signature_work > 1048576 && c_.ok()) {
        c_.diagnostics.error("E0252", dynamic_origin_,
                             "dynamic signature verification exceeds 1048576 work steps");
    }
    check_layouts(false);
}
// Frames and the types storing them inline have no layout until their bodies are
// lowered; they are checked again after coroutine layout.
void Instances::check_layouts(bool frames) {
    auto& semantics = c_.semantics;
    auto& types = c_.module.types;
    // Memoized per type: type graphs are DAGs, and a walk per root would repeat
    // shared subgraphs exponentially.
    std::vector<int8_t> memo(types.size(), -1);
    bool any_frame = false;
    for (uint32_t i = 1; i < types.size() && !any_frame; ++i) {
        any_frame = types[mir::TypeId{i}].kind == mir::TypeKind::Coroutine;
    }
    std::function<bool(mir::TypeId, unsigned)> holds_frame = [&](mir::TypeId id, unsigned depth) {
        if (!any_frame || !types.valid(id) || depth > 256) {
            return false;
        }
        if (memo[id.value] >= 0) {
            return memo[id.value] == 1;
        }
        memo[id.value] = 0;
        bool found = false;
        switch (types[id].kind) {
        case mir::TypeKind::Coroutine:
            found = true;
            break;
        case mir::TypeKind::Record:
        case mir::TypeKind::Tuple:
            for (const auto& field : types.record(id).fields) {
                found = found || holds_frame(field.type, depth + 1);
            }
            break;
        case mir::TypeKind::Enum:
            for (const auto& variant : types.enumeration(id).variants) {
                found = found || holds_frame(variant.payload, depth + 1);
            }
            break;
        case mir::TypeKind::Array:
            found = holds_frame(types.array(id).element, depth + 1);
            break;
        case mir::TypeKind::Cell:
            found = holds_frame(types.cell(id).element, depth + 1);
            break;
        case mir::TypeKind::ManualStorage:
            found = holds_frame(types.manual_storage(id).element, depth + 1);
            break;
        default:
            break;
        }
        memo[id.value] = found;
        return found;
    };
    for (uint32_t i = 1; i < types.size() && c_.ok(); ++i) {
        auto id = mir::TypeId{i};
        if (holds_frame(id, 0) != frames) {
            continue;
        }
        if (types[id].kind != mir::TypeKind::Dynamic && types[id].kind != mir::TypeKind::Never &&
            !(types[id].kind == mir::TypeKind::Record && types.record(id).c_layout.opaque) &&
            !types.layout(id, c_.module.target)) {
            SourceSpan span;
            for (auto [source, concrete] : types_) {
                if (concrete == id) {
                    span = c_.ast[semantics.types[sem::TypeId{source}].declaration].span;
                    break;
                }
            }
            c_.diagnostics.error("E0205", span,
                                 "type '" + c_.module.types[id].name +
                                     "' has recursive inline storage or exceeds layout limits");
        }
    }
}
} // namespace yugo::detail

namespace yugo::detail {
mir::FunctionId Instances::callable_entry(sem::TypeId concrete, sem::TypeId contract,
                                          SourceSpan origin, uint32_t parent, bool boxed) {
    auto& semantics = c_.semantics;
    concrete = semantics.types.representation(concrete);
    auto& module = c_.module;
    auto data = semantics.types.dynamic(contract);
    auto signature = semantics.types.function(data.callable_signature);
    bool closure = semantics.types[concrete].kind == sem::TypeKind::Record;
    sem::FunctionId declaration;
    if (closure) {
        declaration = semantics.types.record(concrete).closure;
        auto actual = semantics.types.dynamic(semantics.types.record(concrete).callable);
        if (!boxed && actual.call_mode == data.call_mode) {
            return request(declaration, semantics.types[concrete].arguments, origin, parent);
        }
    }
    // Capability refinements (Send/Sync) never change an adapter; sharing one per
    // signature and mode keeps capability-weakened ancestor witnesses identical.
    auto key = "callable:" + std::to_string(concrete.value) + ":" +
               std::to_string(data.callable_signature.value) + ":" +
               std::to_string(static_cast<int>(data.call_mode)) + ":" + std::to_string(boxed);
    if (auto found = functions_.find(key); found != functions_.end()) {
        return found->second;
    }
    dynamic_origin_ = origin;
    dynamic_budget(1);
    if (specialized_ >= specialization_limit) {
        c_.diagnostics.error("E0252", origin,
                             "callable adapters exceed the instance count limit (" +
                                 std::to_string(specialization_limit) + ")");
        throw std::length_error("callable adapter limit");
    }
    ++specialized_;
    mir::FunctionId id{static_cast<uint32_t>(module.functions.size())};
    functions_[key] = id;
    module.functions.emplace_back();
    auto payload = type(concrete);
    auto receiver = boxed ? module.types.owner(cfg::OwnerKind::Unique, payload) : payload;
    mir::Function generated;
    generated.name = "callable adapter " + semantics.types[concrete].name;
    generated.symbol = unique_symbol(
        stable_symbol("callable_adapter", "callable-adapter:" + identities_.of(concrete) + ":" +
                                              identities_.of(data.callable_signature) + ":" +
                                              std::to_string(static_cast<int>(data.call_mode)) +
                                              ":" + std::to_string(boxed)));
    generated.unit_kind = cfg::UnitKind::Instance;
    generated.artificial = true;
    generated.span = origin;
    generated.result = type(signature.result);
    generated.unsafe = signature.unsafe;
    generated.parameters.push_back({"self", "_", receiver, cfg::call_convention(data.call_mode)});
    generated.borrow_contract = cfg::receiver_contract(signature);
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        generated.parameters.push_back(
            {"", "_", type(signature.parameters[i]), signature.convention(i)});
    }
    for (const auto& parameter : generated.parameters) {
        generated.locals.push_back({parameter.name, parameter.type, origin,
                                    parameter.convention != cfg::Convention::Borrowing, true,
                                    parameter.convention});
    }
    generated.blocks.resize(2);
    auto& instructions = generated.blocks[1].instructions;
    auto temporary = [&](mir::TypeId type) {
        if (type == mir::builtin(mir::Builtin::Void) || type == mir::builtin(mir::Builtin::Never)) {
            return mir::LocalId{};
        }
        auto local = mir::LocalId{static_cast<uint32_t>(generated.locals.size())};
        generated.locals.push_back({"", type, origin, true});
        return local;
    };
    auto access = [&](mir::LocalId local, cfg::Convention mode) {
        mir::Instruction instruction;
        instruction.span = origin;
        auto value = generated.locals[local.value].type;
        instruction.op = mode == cfg::Convention::Owned ? cfg::Op::Move
                         : mode == cfg::Convention::Out ? cfg::Op::OutAddress
                                                        : cfg::Op::Address;
        instruction.result =
            temporary(mode == cfg::Convention::Owned
                          ? value
                          : module.types.pointer(value, cfg::exclusive(mode), true));
        instruction.place = {local, {}};
        instructions.push_back(instruction);
        return instruction.result;
    };
    mir::LocalId environment{1};
    if (boxed) {
        mir::Instruction extract;
        extract.op = cfg::Op::OwnerExtract;
        extract.span = origin;
        extract.result = temporary(payload);
        extract.operands = {access(environment, cfg::Convention::Owned)};
        instructions.push_back(extract);
        environment = extract.result;
    }
    mir::Instruction call;
    call.span = origin;
    call.result = temporary(generated.result);
    if (boxed) {
        call.op = cfg::Op::Call;
        call.callee = callable_entry(concrete, contract, origin, parent);
        call.operands.push_back(access(environment, cfg::Convention::Owned));
    } else if (closure) {
        call.op = cfg::Op::Call;
        call.callee = request(declaration, semantics.types[concrete].arguments, origin, parent);
        auto mode = semantics.functions[declaration.value].parameters[0].convention;
        call.operands.push_back(access(environment, mode));
    } else {
        call.op = cfg::Op::IndirectCall;
        mir::Instruction load;
        load.op = cfg::Op::Load;
        load.span = origin;
        load.result = temporary(payload);
        load.place = {environment, {}};
        instructions.push_back(load);
        call.operands.push_back(load.result);
    }
    for (uint32_t i = 1; i < generated.parameters.size(); ++i) {
        call.operands.push_back(access(mir::LocalId{i + 1}, generated.parameters[i].convention));
    }
    instructions.push_back(call);
    if (generated.result == mir::builtin(mir::Builtin::Never)) {
        generated.blocks[1].terminator = {cfg::TermKind::Unreachable, origin, {}, {}, {}};
        module.functions[id.value] = std::move(generated);
        return id;
    }
    std::vector<mir::LocalId> outs;
    for (uint32_t i = 1; i < generated.parameters.size(); ++i) {
        if (generated.parameters[i].convention == cfg::Convention::Out) {
            outs.push_back(mir::LocalId{i + 1});
        }
    }
    auto commit = [&](std::vector<mir::Instruction>& into, mir::LocalId local, bool tested) {
        mir::Instruction instruction;
        instruction.op = cfg::Op::OutCommit;
        instruction.span = origin;
        instruction.place = {local, {}};
        if (tested) {
            instruction.operands = {call.result};
        }
        into.push_back(std::move(instruction));
    };
    bool fallible = module.types[generated.result].kind == mir::TypeKind::Enum &&
                    module.types.enumeration(generated.result).family == mir::EnumFamily::Result;
    if (!fallible) {
        for (auto local : outs) {
            commit(instructions, local, false);
        }
    }
    for (uint32_t i = static_cast<uint32_t>(generated.locals.size()); --i;) {
        if (i == call.result.value || generated.locals[i].convention != cfg::Convention::Owned) {
            continue;
        }
        mir::Instruction drop;
        drop.op = cfg::Op::Drop;
        drop.span = origin;
        drop.place = {mir::LocalId{i}, {}};
        instructions.push_back(drop);
    }
    if (outs.empty() || !fallible) {
        generated.blocks[1].terminator = {cfg::TermKind::Return, origin, call.result, {}, {}};
        module.functions[id.value] = std::move(generated);
        return id;
    }
    auto tag = temporary(mir::builtin(mir::Builtin::U32));
    auto zero = temporary(mir::builtin(mir::Builtin::U32));
    auto succeeded = temporary(mir::builtin(mir::Builtin::Bool));
    mir::Instruction read;
    read.op = cfg::Op::Tag;
    read.span = origin;
    read.result = tag;
    read.operands = {call.result};
    generated.blocks[1].instructions.push_back(read);
    mir::Instruction constant;
    constant.op = cfg::Op::Constant;
    constant.span = origin;
    constant.result = zero;
    generated.blocks[1].instructions.push_back(constant);
    mir::Instruction test;
    test.op = cfg::Op::Binary;
    test.binary = cfg::Binary::Equal;
    test.checked = false;
    test.span = origin;
    test.result = succeeded;
    test.operands = {tag, zero};
    generated.blocks[1].instructions.push_back(test);
    generated.blocks.resize(4);
    generated.blocks[1].terminator = {cfg::TermKind::Branch, origin, succeeded, cfg::BlockId{2},
                                      cfg::BlockId{3}};
    for (auto local : outs) {
        commit(generated.blocks[2].instructions, local, true);
    }
    generated.blocks[2].terminator = {cfg::TermKind::Return, origin, call.result, {}, {}};
    generated.blocks[3].terminator = {cfg::TermKind::Return, origin, call.result, {}, {}};
    module.functions[id.value] = std::move(generated);
    return id;
}

namespace {
bool device_plain(const mir::Types& types, mir::TypeId type, unsigned depth = 0) {
    if (!types.valid(type) || depth > 64) {
        return false;
    }
    switch (types[type].kind) {
    case mir::TypeKind::Bool:
    case mir::TypeKind::Integer:
    case mir::TypeKind::Float:
    case mir::TypeKind::Char:
        return true;
    case mir::TypeKind::Record:
    case mir::TypeKind::Tuple: {
        const auto& record = types.record(type);
        if (types[type].name.starts_with("gpu.") || record.noncopyable || record.destructor ||
            record.scoped || record.closure || record.union_layout ||
            record.matrix != cfg::MatrixRole::None || record.texture != cfg::TextureFormat::None) {
            return false;
        }
        for (const auto& field : record.fields) {
            if (!device_plain(types, field.type, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    case mir::TypeKind::Enum: {
        const auto& enumeration = types.enumeration(type);
        if (enumeration.noncopyable || enumeration.variants.empty()) {
            return false;
        }
        for (const auto& variant : enumeration.variants) {
            if (variant.payload && !device_plain(types, variant.payload, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    case mir::TypeKind::Array:
        return device_plain(types, types.array(type).element, depth + 1);
    default:
        return false;
    }
}
} // namespace
void Instances::kernel_instance(const sem::Entry& kernel,
                                const std::vector<sem::Argument>& arguments,
                                mir::FunctionId function, SourceSpan origin) {
    auto& module = c_.module;
    if (!function) {
        return;
    }
    for (const auto& entry : module.entries) {
        if (entry.function == function) {
            return;
        }
    }
    const auto& semantics = c_.semantics;
    const auto& declaration = semantics.functions[kernel.function.value];
    sem::Substitution substitution;
    std::string name = declaration.qualified_name + "<";
    for (size_t i = 0; i < declaration.generics.size() && i < arguments.size(); ++i) {
        substitution.emplace(declaration.generics[i].value, arguments[i]);
        name += (i ? ", " : "") + (arguments[i].type ? semantics.types[arguments[i].type].name
                                                     : std::to_string(arguments[i].size.value));
    }
    name += ">";
    mir::Entry entry;
    entry.name = name;
    entry.function = function;
    entry.span = kernel.span;
    entry.arguments = type(kernel.arguments, substitution);
    entry.reference = type(kernel.reference, substitution);
    entry.group_threads = kernel.group_threads;
    entry.info = type(kernel.info);
    // Instances first seen in generic host code were not checked against their arguments.
    auto invalid = [&](const std::string& message) {
        c_.diagnostics.emit({Severity::Error,
                             "E0600",
                             "kernel " + name + " " + message,
                             origin,
                             {{kernel.span, "kernel declared here"}},
                             {"kernels take plain data, views of plain data and group memory"},
                             {}});
    };
    for (const auto& parameter : kernel.parameters) {
        mir::EntryParameter mapped{
            static_cast<mir::EntryParameter::Kind>(parameter.kind),
            parameter.host ? type(parameter.host, substitution) : mir::TypeId{},
            type(parameter.device, substitution), parameter.argument, parameter.count};
        if (parameter.count_parameter) {
            mapped.count =
                c_.semantics.types
                    .substitute(sem::Argument{{}, sem::Size{0, parameter.count_parameter}},
                                substitution)
                    .size.value;
        }
        if (parameter.kind == sem::EntryParameter::Kind::GroupTile && !mapped.count) {
            auto tile = c_.semantics.types.substitute(parameter.device, substitution);
            const auto& sizes = c_.semantics.types[tile].arguments;
            if (sizes.size() == 4) {
                if (auto problem = group_tile_problem(sizes[1].size.value, sizes[2].size.value,
                                                      sizes[3].size.value);
                    !problem.empty()) {
                    invalid("has an invalid group tile: " + problem);
                    return;
                }
                mapped.count = sizes[1].size.value * sizes[3].size.value;
            }
        }
        const auto& types = module.types;
        auto element = mir::TypeId{};
        if (mapped.view()) {
            element = types.span(mir::kernel_span(types, mapped)).element;
        } else if (mapped.group()) {
            element = types.pointer(types.record(mapped.device).fields[0].type).element;
        } else if (mapped.kind == mir::EntryParameter::Kind::ReadSpan ||
                   mapped.kind == mir::EntryParameter::Kind::Matrix) {
            element = types.span(mir::kernel_span(types, mapped)).element;
        }
        bool atomic = mapped.kind == mir::EntryParameter::Kind::AtomicSpan ||
                      mapped.kind == mir::EntryParameter::Kind::GroupAtomics;
        if (mapped.kind == mir::EntryParameter::Kind::Value &&
            !device_plain(types, mapped.device)) {
            invalid("cannot take a value of type '" + types[mapped.device].name + "'");
            return;
        }
        if (element && !device_plain(types, element)) {
            invalid("cannot take elements of type '" + types[element].name + "'");
            return;
        }
        if (atomic && element != mir::builtin(mir::Builtin::I32) &&
            element != mir::builtin(mir::Builtin::U32) &&
            element != mir::builtin(mir::Builtin::F32)) {
            invalid("takes atomic elements of type '" + types[element].name +
                    "'; they are i32, u32 or f32");
            return;
        }
        if (mapped.group() && mapped.count < 1) {
            invalid("has group memory without elements");
            return;
        }
        entry.parameters.push_back(mapped);
    }
    module.functions[function.value].gpu_entry = true;
    module.entries.push_back(std::move(entry));
}
} // namespace yugo::detail
