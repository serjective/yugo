#include "artifacts.h"
#include "backend.h"
#include "certify.h"
#include "collect/column_view.h"
#include "encodings.h"
#include "engine.h"
#include "export/refinements.h"
#include "runs.h"
#include "sexpr.h"
#include "subscripts.h"
#include "yugo/models.h"
#include <algorithm>
#include <chrono>
#include <fstream>

namespace yugo {
std::optional<VerificationEncoding> parse_verification_encoding(std::string_view name) {
    if (name == "auto") {
        return VerificationEncoding::Auto;
    }
    if (name == "integer") {
        return VerificationEncoding::Integer;
    }
    if (name == "cross") {
        return VerificationEncoding::Cross;
    }
    return std::nullopt;
}
}
namespace yugo::proof {
std::vector<std::pair<sem::FunctionId, sem::FunctionId>>
contract_witnesses(const Compilation& c, sem::ParameterId parameter, sem::TypeId argument) {
    std::vector<std::pair<sem::FunctionId, sem::FunctionId>> result;
    const auto& types = c.semantics.types;
    if (!argument || types[argument].kind == sem::TypeKind::Parameter) {
        return result; // still generic: the caller assumes the same bound
    }
    if (types[argument].kind == sem::TypeKind::Dynamic) {
        // `any P` has no witnesses of its own: its conformers are trusted to meet the
        // contracts, an assumption the calling function reports.
        return result;
    }
    std::set<uint32_t> protocols;
    for (auto protocol : types.parameter(parameter).protocols) {
        protocols.insert(protocol.value);
        for (auto parent : c.semantics.protocols[protocol.value].closure) {
            protocols.insert(parent.value);
        }
    }
    for (auto protocol : protocols) {
        for (auto requirement : c.semantics.protocols[protocol].requirements) {
            auto found = c.proofs.executables.find(requirement.value);
            if (found != c.proofs.executables.end() &&
                c.proofs.functions[found->second.value].requirement) {
                result.emplace_back(requirement, c.semantics.witness(argument, requirement));
            }
        }
    }
    return result;
}
std::vector<std::vector<FunctionId>> dependency_groups(Compilation& c) {
    auto& p = c.proofs;
    std::vector<std::vector<uint32_t>> reverse(p.functions.size());
    auto invariant_edges = [&](auto& self, sem::TypeId type, std::vector<FunctionId>& edges,
                               std::set<uint32_t>& seen) -> void {
        if (!type || !c.semantics.types.valid(type) || !seen.insert(type.value).second) {
            return;
        }
        auto& types = c.semantics.types;
        if (auto found = p.invariants.find(type.value); found != p.invariants.end()) {
            edges.push_back(found->second);
        }
        const auto& t = types[type];
        switch (t.kind) {
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple:
            if (auto row = detail::growable_column_element(types, type)) {
                self(self, row, edges, seen);
                break;
            }
            for (const auto& field : types.record(type).fields) {
                self(self, field.type, edges, seen);
            }
            break;
        case sem::TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                self(self, variant.payload, edges, seen);
            }
            break;
        case sem::TypeKind::Array:
            self(self, types.array(type).element, edges, seen);
            break;
        case sem::TypeKind::Span:
            self(self, types.span(type).element, edges, seen);
            break;
        case sem::TypeKind::Reference:
            self(self, types.pointer(type).element, edges, seen);
            break;
        case sem::TypeKind::Owner:
            self(self, types.owner(type).element, edges, seen);
            break;
        default:
            break;
        }
    };
    for (uint32_t i = 1; i < p.functions.size(); ++i) {
        auto& f = p.functions[i];
        if (!p.invariants.empty() && !f.invariant_of) {
            std::set<uint32_t> seen;
            if (f.executable && !f.requirement) {
                for (const auto& local : c.semantics.bodies.at(f.executable.value).locals) {
                    invariant_edges(invariant_edges, local.type, f.dependencies, seen);
                }
            } else if (!f.executable) {
                for (auto parameter : f.parameters) {
                    const auto& type = p.types.at(p.variables[parameter.value].type.value);
                    invariant_edges(invariant_edges, type.native, f.dependencies, seen);
                }
            }
        }
        if (f.executable && !f.requirement) {
            const auto& body = c.semantics.bodies.at(f.executable.value);
            // A closure is used where its environment is built or its type is an argument;
            // a function where its address is taken. These edges make recursion through
            // closures and pointers fail closed.
            auto closure_edge = [&](sem::TypeId type) {
                if (auto shape = callable(c.semantics.types, type); shape && shape->closure) {
                    if (auto found = p.executables.find(shape->closure.value);
                        found != p.executables.end()) {
                        f.dependencies.push_back(found->second);
                    }
                }
            };
            for (const auto& block : body.blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op == cfg::Op::Construct && in.result) {
                        closure_edge(body.locals.at(in.result.value).type);
                    }
                    if (in.op == cfg::Op::FunctionAddress) {
                        if (auto target = c.semantics.definition_of(in.callee)) {
                            if (auto found = p.executables.find(target->value);
                                found != p.executables.end()) {
                                f.dependencies.push_back(found->second);
                            }
                        }
                    }
                    if (in.op != cfg::Op::Call && in.op != cfg::Op::DynamicCall) {
                        continue;
                    }
                    auto canonical = contract_definition(c, in.callee);
                    auto original = c.semantics.body_definitions.at(in.callee.value);
                    if (canonical != original) {
                        auto call = c.semantics.body_generic_calls.at(in.callee.value);
                        const auto& actual = c.semantics.info[call.value].arguments;
                        auto bindings = c.semantics.witness_arguments(
                            actual.front().type, sem::FunctionId{original.value},
                            sem::FunctionId{canonical.value}, actual);
                        p.call_arguments.try_emplace(in.callee.value, std::move(bindings));
                    }
                    if (auto arguments = p.call_arguments.find(in.callee.value);
                        arguments != p.call_arguments.end()) {
                        for (const auto& argument : arguments->second) {
                            closure_edge(argument.type);
                        }
                    }
                    if (auto found = p.executables.find(canonical.value);
                        found != p.executables.end()) {
                        f.dependencies.push_back(found->second);
                    }
                    // A concrete type used under a protocol bound depends on its witnesses.
                    auto arguments = p.call_arguments.find(in.callee.value);
                    if (canonical.value >= c.semantics.functions.size() ||
                        arguments == p.call_arguments.end()) {
                        continue;
                    }
                    const auto& generics = c.semantics.functions[canonical.value].generics;
                    for (size_t g = 0; g < generics.size() && g < arguments->second.size(); ++g) {
                        if (c.semantics.types.parameter(generics[g]).size) {
                            continue;
                        }
                        for (auto [_, witness] :
                             contract_witnesses(c, generics[g], arguments->second[g].type)) {
                            if (auto found = p.executables.find(witness.value);
                                witness && found != p.executables.end()) {
                                f.dependencies.push_back(found->second);
                            }
                        }
                    }
                }
            }
        }
        std::sort(f.dependencies.begin(), f.dependencies.end(),
                  [](auto a, auto b) { return a.value < b.value; });
        f.dependencies.erase(std::unique(f.dependencies.begin(), f.dependencies.end()),
                             f.dependencies.end());
        for (auto dep : f.dependencies) {
            reverse.at(dep.value).push_back(i);
        }
    }
    std::vector<bool> visited(p.functions.size());
    std::vector<uint32_t> order;
    // Explicit stacks keep long call chains off the embedding process's stack.
    for (uint32_t root = 1; root < p.functions.size(); ++root) {
        if (visited[root]) {
            continue;
        }
        visited[root] = true;
        std::vector<std::pair<uint32_t, size_t>> stack{{root, 0}};
        while (!stack.empty()) {
            auto& [id, next] = stack.back();
            const auto& edges = p.functions[id].dependencies;
            if (next < edges.size()) {
                auto dep = edges[next++].value;
                if (!visited[dep]) {
                    visited[dep] = true;
                    stack.emplace_back(dep, 0);
                }
            } else {
                order.push_back(id);
                stack.pop_back();
            }
        }
    }
    std::fill(visited.begin(), visited.end(), false);
    std::vector<std::vector<FunctionId>> groups;
    for (auto it = order.rbegin(); it != order.rend(); ++it) {
        if (visited[*it]) {
            continue;
        }
        std::vector<FunctionId> group;
        std::vector<uint32_t> pending{*it};
        visited[*it] = true;
        while (!pending.empty()) {
            auto id = pending.back();
            pending.pop_back();
            group.push_back(FunctionId{id});
            for (auto next : reverse[id]) {
                if (!visited[next]) {
                    visited[next] = true;
                    pending.push_back(next);
                }
            }
        }
        std::sort(group.begin(), group.end(), [](auto a, auto b) { return a.value < b.value; });
        groups.push_back(std::move(group));
    }
    std::reverse(groups.begin(), groups.end());
    return groups;
}
}

namespace yugo {
namespace {
// A failed inductive obligation can describe an unreachable iteration.
// Show the solver's input bindings as context, separately from execution
// replay. Never let an opaque or oversized model change the proof result.
void explain_asm_bounds(const Compilation& c, const proof::Function& function,
                        FunctionVerification& report) {
    if (!function.executable) {
        return;
    }
    const auto& parameters = c.semantics.bodies.at(function.executable.value).parameters;
    for (auto& obligation : report.obligations) {
        if (obligation.kind != "bounds" || obligation.status != VerificationStatus::Unproven ||
            obligation.model.empty() || obligation.model.size() > 256 * 1024) {
            continue;
        }
        std::vector<proof::sexpr::Node> model;
        try {
            model = proof::sexpr::read(obligation.model);
        } catch (const std::invalid_argument&) {
            return;
        } catch (const std::length_error&) {
            return;
        }
        if (model.size() != 1) {
            return;
        }
        std::unordered_map<std::string_view, const proof::sexpr::Node*> values;
        for (const auto& definition : model.front().items) {
            const auto& fields = definition.items;
            if (fields.size() != 5 || fields[0].atom != "define-fun" ||
                !fields[1].atom.starts_with("input_") || !fields[2].items.empty()) {
                continue;
            }
            std::string_view symbol = fields[1].atom;
            auto end = symbol.rfind('_');
            if (end > 6 && end + 1 < symbol.size() &&
                symbol.find_first_not_of("0123456789", end + 1) == symbol.npos) {
                values.emplace(symbol.substr(6, end - 6), &fields[4]);
            }
        }
        std::string inputs;
        for (const auto& parameter : parameters) {
            auto found = values.find(parameter.name);
            if (found == values.end() || parameter.name.size() > 57 || inputs.size() >= 384) {
                continue;
            }
            auto value = found->second;
            auto type = c.semantics.types[parameter.type].kind;
            bool span = type == sem::TypeKind::Span;
            if (span && value->items.size() == 4 && value->items[0].atom.starts_with("C")) {
                value = &value->items[3]; // Seq(data, offset, count)
            } else if (type != sem::TypeKind::Integer && type != sem::TypeKind::Bool) {
                continue;
            }
            bool negative = value->items.size() == 2 && value->items[0].atom == "-";
            const auto& literal = negative ? value->items[1].atom : value->atom;
            if (literal.empty() || literal.size() > 40 ||
                (literal != "true" && literal != "false" &&
                 literal.find_first_not_of("0123456789") != literal.npos)) {
                continue;
            }
            if (!inputs.empty()) {
                inputs += ", ";
            }
            inputs +=
                parameter.name + (span ? ".count = " : " = ") + (negative ? "-" : "") + literal;
        }
        if (!inputs.empty()) {
            obligation.related.push_back(
                {function.span, "abstract solver inputs (not replayed): " + inputs});
        }
        return;
    }
}

void failure(FunctionVerification& f, VerificationStatus status, std::string reason,
             SourceSpan span = {}) {
    f.status = status;
    VerificationObligation obligation;
    obligation.id = f.name + "/verification";
    obligation.kind = "verification";
    obligation.span = span.file ? span : f.span;
    obligation.status = status;
    obligation.reason = std::move(reason);
    f.obligations.push_back(std::move(obligation));
}
}
const VerificationReport& verify(Compilation& c, const VerificationOptions& supplied,
                                 VerificationSolver* solver, VerificationChecker* checker) {
    const auto options = proof::normalized_options(supplied);
    c.verification.emplace();
    auto& report = *c.verification;
    report.target = c.module.target.triple;
    if (c.models) {
        report.schema_version = 4;
    }
    if (options.proof.backend != proof::Backend::Lean ||
        std::any_of(c.proofs.functions.begin(), c.proofs.functions.end(),
                    [](const auto& function) { return !function.external_proofs.empty(); })) {
        report.schema_version = 5;
        report.proof_backend = proof::backend_name(options.proof.backend);
    }
    report.overflow_checked = c.module.overflow_checked;
    for (uint32_t i = 1; i < c.semantics.functions.size(); ++i) {
        const auto& f = c.semantics.functions[i];
        if (f.syntax && !f.requirement && f.primitive == sem::Primitive::None &&
            !c.proofs.executables.contains(i)) {
            report.unmarked.push_back(f.qualified_name);
        }
    }
    const auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {
        return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start)
            .count();
    };
    try {
        if (auto problem = proof::option_problem(options); !problem.empty()) {
            report.error = std::move(problem);
            report.error_code = "E0408";
            return report;
        }
        if (!c.ok()) {
            report.error = "source compilation must succeed before verification";
            return report;
        }
        if (!c.options.borrow_check) {
            report.error = "verification requires borrow checking";
            return report;
        }
        if (!proof::validate(c.proofs, c.semantics.types, c.diagnostics)) {
            report.error = "malformed logical IR";
            return report;
        }
        for (const auto& [id, metadata] : c.proofs.bodies) {
            const auto& body = c.semantics.bodies.at(id);
            for (const auto& checkpoint : metadata.checkpoints) {
                if (checkpoint.block.value >= body.blocks.size() ||
                    checkpoint.instruction >
                        body.blocks[checkpoint.block.value].instructions.size()) {
                    c.diagnostics.error("E0901", body.span, "malformed logical CFG checkpoint");
                    report.error = "malformed logical CFG checkpoint";
                    return report;
                }
            }
        }
        if (c.proofs.functions.size() == 1) {
            report.error =
                "no verification roots; mark a function @verify or declare a spec/proof function";
            return report;
        }
        const auto& limits = options.limits;
        if (!limits.obligation_ms || !limits.function_ms || !limits.invocation_ms ||
            !limits.solver_resources || limits.terms < 16 || limits.terms > 1000000 ||
            !limits.obligations || limits.obligations > 100000 || limits.output_bytes < 256 ||
            limits.output_bytes > 64 * 1024 * 1024) {
            report.error = "invalid verification budget (terms 16..1000000, obligations 1..100000, "
                           "output 256 bytes..64 MiB)";
            return report;
        }
        auto groups = proof::dependency_groups(c);
        auto hashes = proof::contract_hashes(c);
        const auto environment = proof::manifest_environment(c);
        std::set<uint32_t> requested, selected;
        if (options.only.empty()) {
            for (uint32_t i = 1; i < c.proofs.functions.size(); ++i) {
                if (!proof::library_function(c, i) && !c.proofs.staged_instances.contains(i)) {
                    requested.insert(i);
                }
            }
            if (requested.empty()) {
                report.error = "no verification roots; mark a function @verify or declare a "
                               "spec/proof function";
                return report;
            }
        } else {
            for (const auto& name : options.only) {
                auto roots = proof::verification_roots(c, name);
                if (roots.empty()) {
                    report.error = "unknown verification root: " + name;
                    return report;
                }
                for (auto root : roots) {
                    requested.insert(root.value);
                }
            }
        }
        std::vector<uint32_t> pending(requested.begin(), requested.end());
        for (const auto& name : options.lean.refine) {
            if (!c.models || !c.models->refinement_names.contains(name)) {
                report.error = "unknown DSL refinement: " + name;
                report.error_code = "E0408";
                return report;
            }
            for (auto root : proof::verification_roots(c, name)) {
                requested.insert(root.value);
                pending.push_back(root.value);
            }
        }
        while (!pending.empty()) {
            auto id = pending.back();
            pending.pop_back();
            if (!selected.insert(id).second) {
                continue;
            }
            for (auto dep : c.proofs.functions[id].dependencies) {
                pending.push_back(dep.value);
            }
        }
        for (uint32_t i = 1; i < c.proofs.functions.size(); ++i) {
            if (!selected.contains(i) && !proof::library_function(c, i) &&
                !c.proofs.staged_instances.contains(i)) {
                report.omitted.push_back(c.proofs.functions[i].name);
            }
        }
        if (!options.manifest.empty()) {
            auto expected = proof::read_manifest(options.manifest, environment);
            for (const auto& [name, hash] : expected) {
                auto roots = proof::verification_roots(c, name);
                if (roots.empty() || !hashes.contains(name) || hashes.at(name) != hash ||
                    std::any_of(roots.begin(), roots.end(),
                                [&](auto root) { return !selected.contains(root.value); })) {
                    report.error = "frozen specification changed, missing, or omitted: " + name;
                    return report;
                }
            }
        }
        std::unique_ptr<VerificationSolver> owned;
        if (!solver) {
            owned = make_z3_solver(options);
            solver = owned.get();
        }
        report.solver = solver->identity();
        if (report.solver.empty()) {
            throw std::runtime_error("solver identity is empty");
        }
        for (const auto& directory : {options.cache_directory, options.export_directory}) {
            if (!directory.empty()) {
                std::filesystem::create_directories(directory);
            }
        }
        std::set<uint32_t> proved;
        std::map<uint32_t, size_t> reports;
        const bool certify = options.lean.certify;
        std::vector<proof::CertificationInput> certification;
        std::unique_ptr<VerificationChecker> owned_checker;
        auto lean_checker = [&]() -> VerificationChecker& {
            if (!checker) {
                owned_checker = make_proof_checker(options);
                checker = owned_checker.get();
            }
            return *checker;
        };
        std::set<uint32_t> lemmas;
        for (auto id : selected) {
            if (c.proofs.functions[id].has_external_proof()) {
                lemmas.insert(id);
            }
        }
        std::map<uint32_t, Certificate> lemma_certificates;
        std::set<uint32_t> bound_lemmas;
        for (auto id : lemmas) {
            const auto& function = c.proofs.functions[id];
            if (!function.proof_path(options.proof.backend).empty()) {
                bound_lemmas.insert(id);
                continue;
            }
            auto& certificate = lemma_certificates[id];
            certificate.kind = "external-lemma";
            certificate.backend = proof::backend_name(options.proof.backend);
            certificate.status = CertificateStatus::Unsupported;
            certificate.reason = "no " + std::string(proof::backend_name(options.proof.backend)) +
                                 " proof binding for " + function.name;
        }
        bool lean_toolchain_failed = false;
        if (!bound_lemmas.empty()) {
            try {
                auto certificates = proof::prove_lemmas(c, bound_lemmas, options, lean_checker());
                lemma_certificates.insert(certificates.begin(), certificates.end());
                if (std::any_of(certificates.begin(), certificates.end(), [](const auto& entry) {
                        return entry.second.status == CertificateStatus::Checked;
                    })) {
                    report.checker = lean_checker().identity();
                }
            } catch (const std::exception& error) {
                lean_toolchain_failed = true;
                for (auto id : bound_lemmas) {
                    auto& certificate = lemma_certificates[id];
                    certificate.kind = c.proofs.functions[id].external_proofs.empty()
                                           ? "lean-lemma"
                                           : "external-lemma";
                    certificate.backend = proof::backend_name(options.proof.backend);
                    certificate.status = CertificateStatus::ToolError;
                    certificate.reason = std::string(proof::backend_name(options.proof.backend)) +
                                         ": " + error.what();
                }
            }
        }
        size_t obligation_count = 0, model_bytes = 0;
        std::vector<proof::runs::Target> run_targets;
        std::map<uint32_t, uint32_t> spec_groups;
        for (uint32_t g = 0; g < groups.size(); ++g) {
            const auto& members = groups[g];
            const auto& deps = c.proofs.functions[members.front().value].dependencies;
            if (members.size() == 1 &&
                std::find(deps.begin(), deps.end(), members.front()) == deps.end()) {
                continue;
            }
            for (auto member : members) {
                if (c.proofs.functions[member.value].mode == proof::Mode::Specification) {
                    spec_groups[member.value] = g;
                }
            }
        }
        for (const auto& group : groups) {
            if (!selected.contains(group.front().value)) {
                continue;
            }
            std::set<uint32_t> recursive;
            if (group.size() > 1) {
                for (auto id : group) {
                    recursive.insert(id.value);
                }
            } else {
                const auto& deps = c.proofs.functions[group.front().value].dependencies;
                if (std::find(deps.begin(), deps.end(), group.front()) != deps.end()) {
                    recursive.insert(group.front().value);
                }
            }
            bool group_ok = true;
            for (auto id : group) {
                const auto function_start = elapsed();
                const auto& function = c.proofs.functions[id.value];
                FunctionVerification f;
                f.name = function.name;
                f.span = function.span;
                f.partial = function.partial;
                f.selected = requested.contains(id.value);
                f.contract_hash = hashes.at(f.name);
                if (function.executable) {
                    const auto& functions = c.semantics.functions;
                    if (auto ref = functions.at(function.executable.value).reference) {
                        f.unchecked_reference = functions.at(ref.value).qualified_name;
                    }
                }
                if (c.models) {
                    for (const auto& refinement : c.models->refinements) {
                        for (const auto& binding : refinement.bindings) {
                            if (binding.executable == id) {
                                const auto& op = c.models->operations[binding.operation.value];
                                f.model = c.models->models[op.model.value].name;
                                f.operation = op.name;
                                f.refinement = refinement.name;
                            }
                        }
                    }
                }
                bool blocked = false;
                for (auto dep : function.dependencies) {
                    f.dependencies.push_back(c.proofs.functions[dep.value].name);
                    blocked |= !recursive.contains(dep.value) && !proved.contains(dep.value);
                }
                try {
                    if (blocked) {
                        failure(f, VerificationStatus::Blocked,
                                "a verification dependency did not prove");
                    } else if (elapsed() >= limits.invocation_ms) {
                        failure(f, VerificationStatus::ResourceLimit,
                                "invocation deadline exceeded");
                    } else {
                        const proof::Generating generating{
                            c, id, options, recursive, proved, spec_groups, bool(owned)};
                        auto encoded = proof::generate(generating);
                        auto& generated = encoded.integer;
                        f.obligations = std::move(generated.report.obligations);
                        f.assumptions = std::move(generated.report.assumptions);
                        proof::CertificationInput* lean = nullptr;
                        if (certify) {
                            certification.push_back({report.functions.size(),
                                                     id.value,
                                                     std::move(generated.lean_declarations),
                                                     std::move(generated.lean_goals),
                                                     std::move(generated.vocabulary),
                                                     std::vector<std::string>(f.obligations.size()),
                                                     {},
                                                     {}});
                            lean = &certification.back();
                        }
                        obligation_count += f.obligations.size();
                        if (obligation_count > limits.obligations) {
                            throw std::length_error("invocation obligation budget exceeded");
                        }
                        auto spent = elapsed();
                        if (spent >= limits.invocation_ms ||
                            spent - function_start >= limits.function_ms) {
                            throw std::length_error("deadline exceeded during proof generation");
                        }
                        std::vector<size_t> solved;
                        if (function.has_external_proof()) {
                            f.proof = proof::backend_name(options.proof.backend);
                        }
                        for (size_t i = 0; i < generated.queries.size(); ++i) {
                            if (proof::external_obligation(f.obligations[i].kind)) {
                                // Established by the checked Lean theorem, not the solver.
                                const auto& certificate = lemma_certificates.at(id.value);
                                auto& obligation = f.obligations[i];
                                obligation.certificate = certificate;
                                obligation.reason = certificate.reason;
                                obligation.status =
                                    certificate.status == CertificateStatus::Checked
                                        ? VerificationStatus::Proved
                                    : certificate.status == CertificateStatus::Failed
                                        ? VerificationStatus::Unproven
                                    : certificate.status == CertificateStatus::Unsupported
                                        ? VerificationStatus::Unsupported
                                    : certificate.status == CertificateStatus::ResourceLimit
                                        ? VerificationStatus::ResourceLimit
                                        : VerificationStatus::ToolError;
                                obligation.replay = function.proof_path(options.proof.backend);
                                continue;
                            }
                            solved.push_back(i);
                        }
                        proof::Decision decision{
                            *solver,
                            options,
                            environment,
                            report.solver,
                            certify,
                            [&]() -> std::optional<VerificationLimits> {
                                auto now = elapsed();
                                if (now >= limits.invocation_ms ||
                                    now - function_start >= limits.function_ms) {
                                    return std::nullopt;
                                }
                                auto remaining = limits;
                                remaining.function_ms =
                                    std::min(static_cast<unsigned>(limits.function_ms -
                                                                   (now - function_start)),
                                             static_cast<unsigned>(limits.invocation_ms - now));
                                return remaining;
                            },
                            model_bytes};
                        proof::decide(decision, generating, f, encoded, solved,
                                      lean ? &lean->witnesses : nullptr);
                        if (generated.asm_block) {
                            explain_asm_bounds(c, function, f);
                        }
                        if (lean) {
                            lean->bit_declarations = std::move(encoded.bit_declarations);
                            lean->bit_goals = std::move(encoded.bit_goals);
                        }
                        f.status = VerificationStatus::Proved;
                        for (const auto& obligation : f.obligations) {
                            if (obligation.status != VerificationStatus::Proved) {
                                f.status = obligation.status;
                                break;
                            }
                        }
                        if (elapsed() > limits.invocation_ms ||
                            elapsed() - function_start > limits.function_ms) {
                            failure(f, VerificationStatus::ResourceLimit,
                                    "verification deadline exceeded");
                        }
                    }
                } catch (const proof::UnsupportedProof& error) {
                    failure(f, VerificationStatus::Unsupported, error.what(), error.span);
                } catch (const std::length_error& error) {
                    failure(f, VerificationStatus::ResourceLimit, error.what());
                } catch (const std::exception& error) {
                    failure(f, VerificationStatus::ToolError, error.what());
                }
                group_ok &= f.status == VerificationStatus::Proved;
                reports[id.value] = report.functions.size();
                if (options.runs.count && f.selected && function.mode == proof::Mode::Executable &&
                    !function.requirement && f.status != VerificationStatus::Unsupported &&
                    f.status != VerificationStatus::Blocked) {
                    run_targets.push_back({id, recursive, proved, report.functions.size()});
                }
                report.functions.push_back(std::move(f));
            }
            for (auto id : group) {
                if (group_ok) {
                    proved.insert(id.value);
                } else if (report.functions[reports.at(id.value)].status ==
                           VerificationStatus::Proved) {
                    failure(report.functions[reports.at(id.value)], VerificationStatus::Blocked,
                            "another member of the recursive group did not prove");
                }
            }
        }
        report.complete = proved.size() == selected.size();
        if (!run_targets.empty()) {
            proof::runs::execute(c, report, run_targets, options, spec_groups, *solver);
        }
        if (report.error_code == "E0415") {
            report.complete = false;
        } else if (!report.complete) {
            report.error_code = "E0402";
            for (auto id : lemmas) {
                if (lemma_certificates[id].status != CertificateStatus::Checked) {
                    report.error_code = lean_toolchain_failed ? "E0406" : "E0405";
                }
            }
        }
        if (certify) {
            if (!report.complete) {
                report.certify = true;
                for (auto& function : report.functions) {
                    for (auto& obligation : function.obligations) {
                        if (proof::external_obligation(obligation.kind)) {
                            continue;
                        }
                        obligation.certificate.status = CertificateStatus::NotApplicable;
                        obligation.certificate.reason = "verification did not complete";
                    }
                }
            } else {
                try {
                    proof::certify(report, certification, options, lean_checker(), environment);
                } catch (const std::exception& error) {
                    report.complete = false;
                    report.error = std::string(proof::backend_name(options.proof.backend)) +
                                   " certification: " + error.what();
                    report.error_code = "E0406";
                    return report;
                }
                for (const auto& function : report.functions) {
                    for (const auto& obligation : function.obligations) {
                        if (obligation.certificate.status != CertificateStatus::Checked) {
                            report.complete = false;
                            report.error_code = "E0407";
                        }
                    }
                }
            }
        }
        if (!options.lean.translate.empty() || !options.lean.theorems.empty() ||
            !options.lean.refine.empty() || !options.lean.agreements.empty()) {
            try {
                if (options.proof.backend == proof::Backend::Hol4) {
                    proof::hol4_translate_and_check(c, report, options);
                } else {
                    proof::translate_and_check(c, report, options, lean_checker);
                }
                // A HOL4 translation that failed closed started no proof tool and needs none.
                const bool checked = options.proof.backend != proof::Backend::Hol4 ||
                                     report.translation_error.empty();
                if (checked && (!options.lean.theorems.empty() || !options.lean.refine.empty() ||
                                !options.lean.agreements.empty())) {
                    report.checker = lean_checker().identity();
                }
            } catch (const std::exception& error) {
                report.complete = false;
                report.error =
                    std::string(proof::backend_name(options.proof.backend)) + ": " + error.what();
                report.error_code = "E0406";
                return report;
            }
            bool theorems_ok = !report.theorems.empty() || options.lean.theorems.empty();
            for (const auto& theorem : report.theorems) {
                theorems_ok &= theorem.certificate.status == CertificateStatus::Checked;
            }
            theorems_ok &= !report.refinements.empty() || options.lean.refine.empty();
            for (const auto& refinement : report.refinements) {
                theorems_ok &= refinement.certificate.status == CertificateStatus::Checked;
            }
            if (!report.translation_error.empty()) {
                report.complete = false;
                report.error_code = "E0408";
            } else if (!theorems_ok) {
                if (report.complete) {
                    report.error_code = "E0405";
                }
                report.complete = false;
            }
        }
    } catch (const std::exception& error) {
        report.error = error.what();
        if (report.error_code.empty()) {
            report.error_code = "E0402";
        }
    }
    return report;
}
}
