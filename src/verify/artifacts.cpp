#include "artifacts.h"
#include "yugo/models.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <array>
#include <bit>
#include <functional>
#include <set>
#include <sstream>

namespace yugo::proof {
namespace {
struct FingerprintDepth {
    unsigned& depth;
    explicit FingerprintDepth(unsigned& depth) : depth(depth) {
        if (++depth > 512) {
            throw std::length_error("contract fingerprint nesting exceeds 512");
        }
    }
    ~FingerprintDepth() {
        --depth;
    }
};
}
std::string digest(std::string_view text) {
    return sha256_hex(text);
}
std::string manifest_environment(const Compilation& c) {
    return digest("yugo-proof-1;primitive-model-16;" + c.module.target.triple + ";" +
                  c.module.target.layout.identity() + ";" +
                  std::to_string(c.module.target.uses_libc()) + ";" +
                  std::to_string(c.module.overflow_checked) +
                  ";borrow=" + std::to_string(c.options.borrow_check) + ";asm-references=" +
                  std::to_string(c.options.asm_references) + "/gpu=" + c.module.device_identity());
}
bool library_function(const Compilation& c, uint32_t function) {
    auto declaration = c.proofs.functions.at(function).declaration;
    if (!declaration) {
        return false;
    }
    auto file = c.ast[declaration].span.file;
    if (!file || file.value >= c.file_scopes.size()) {
        return false;
    }
    auto module = c.file_scopes[file.value].module.value;
    return module != 1 && module < c.source_modules.size() &&
           standard_module_name(c.source_modules[module].name);
}
std::vector<FunctionId> verification_roots(const Compilation& c, std::string_view name) {
    if (auto found = c.proofs.names.find(std::string(name)); found != c.proofs.names.end()) {
        if (auto group = c.proofs.staged_instances.find(found->second.value);
            group != c.proofs.staged_instances.end()) {
            return group->second;
        }
        return {found->second};
    }
    if (!c.models) {
        return {};
    }
    std::vector<FunctionId> roots;
    if (auto found = c.models->names.find(std::string(name)); found != c.models->names.end()) {
        const auto& model = c.models->models[found->second.value];
        roots.push_back(model.invariant);
        roots.insert(roots.end(), model.predicates.begin(), model.predicates.end());
        for (auto operation : model.operations) {
            const auto& op = c.models->operations[operation.value];
            roots.push_back(op.relation);
            roots.push_back(c.proofs.names.at(model.name + "." + op.name + ".preserves"));
        }
    }
    for (const auto& refinement : c.models->refinements) {
        if (refinement.name == name ||
            (refinement.model && c.models->models[refinement.model.value].name == name)) {
            for (const auto& binding : refinement.bindings) {
                roots.push_back(binding.executable);
            }
        }
    }
    return roots;
}
std::map<std::string, std::string> contract_hashes(const Compilation& c) {
    const auto& p = c.proofs;
    std::map<std::string, std::string> result;
    size_t total_work = 0, total_bytes = 0;
    for (uint32_t root = 1; root < p.functions.size(); ++root) {
        std::set<uint32_t> seen_functions, seen_native;
        size_t work = 0;
        unsigned depth = 0;
        std::string canonical;
        auto append = [&](std::string_view text) {
            total_bytes += text.size();
            if (++work > 1000000 || ++total_work > 4000000 || total_bytes > 64 * 1024 * 1024 ||
                canonical.size() + text.size() > 16 * 1024 * 1024) {
                throw std::length_error("contract fingerprint budget exceeded");
            }
            canonical += std::to_string(text.size()) + ":" + std::string(text);
        };
        std::set<uint32_t> spec_dependencies;
        std::function<void(sem::TypeId)> native_type;
        native_type = [&](sem::TypeId type) {
            FingerprintDepth guard(depth);
            if (!type) {
                append("none");
                return;
            }
            const auto& t = c.semantics.types[type];
            append(t.name);
            if (!seen_native.insert(type.value).second) {
                return;
            }
            append(std::to_string(static_cast<int>(t.kind)));
            if (t.definition) {
                // Applications may have been lazily expanded by an implementation
                // use. Hash the declaration and arguments, independent of that cache.
                native_type(t.definition);
                for (const auto& argument : t.arguments) {
                    if (argument.type) {
                        native_type(argument.type);
                    } else {
                        append(
                            argument.size.parameter
                                ? c.semantics.types.parameter(argument.size.parameter).display_name
                                : std::to_string(argument.size.value));
                    }
                }
                return;
            }
            if (t.kind == sem::TypeKind::Record || t.kind == sem::TypeKind::Tuple) {
                const auto& record = std::get<sem::RecordType>(t.data);
                append(std::to_string(record.noncopyable) +
                       std::to_string(bool(record.destructor)));
                if (record.immovable) {
                    append("immovable"); // Only when set: existing digests stay unchanged.
                }
                for (const auto& field : record.fields) {
                    append(field.name);
                    append(std::to_string(field.mutable_field));
                    native_type(field.type);
                }
            } else if (t.kind == sem::TypeKind::Enum) {
                for (const auto& variant : std::get<sem::EnumType>(t.data).variants) {
                    append(variant.name);
                    native_type(variant.payload);
                }
            } else if (t.kind == sem::TypeKind::Array) {
                const auto& array = std::get<sem::ArrayType>(t.data);
                native_type(array.element);
                append(array.count.parameter
                           ? c.semantics.types.parameter(array.count.parameter).display_name
                           : std::to_string(array.count.value));
            } else if (t.kind == sem::TypeKind::Owner) {
                const auto owner = c.semantics.types.owner(type);
                append(std::string(cfg::owner_name(owner.kind)));
                native_type(owner.element);
            } else if (t.kind == sem::TypeKind::Reference || t.kind == sem::TypeKind::Pointer) {
                const auto& pointer = std::get<sem::PointerType>(t.data);
                append(std::to_string(pointer.writable));
                native_type(pointer.element);
            } else if (t.kind == sem::TypeKind::Span) {
                const auto& span = std::get<sem::SpanType>(t.data);
                append(std::to_string(span.writable));
                native_type(span.element);
            } else if (t.kind == sem::TypeKind::Parameter) {
                const auto& g = c.semantics.types.parameter(std::get<sem::ParameterId>(t.data));
                append(g.display_name);
                append(std::to_string(g.size) + std::to_string(g.unsized) +
                       std::to_string(g.maybe_scoped) + std::to_string(g.copyable) +
                       std::to_string(g.bitwise_copyable) + std::to_string(g.send) +
                       std::to_string(g.sync));
                if (g.maybe_immovable) {
                    append("?Movable");
                }
                native_type(g.callable);
                native_type(g.equivalent);
                native_type(g.projection_base);
                append(c.atoms.get(g.projection_name));
                for (auto protocol : g.protocols) {
                    append(c.semantics.protocols.at(protocol.value).name);
                    // A bound's requirement contracts are part of what callers rely on.
                    std::vector<sem::ProtocolId> closure{protocol};
                    const auto& parents = c.semantics.protocols.at(protocol.value).closure;
                    closure.insert(closure.end(), parents.begin(), parents.end());
                    for (auto bound : closure) {
                        for (auto requirement :
                             c.semantics.protocols.at(bound.value).requirements) {
                            if (auto found = p.executables.find(requirement.value);
                                found != p.executables.end()) {
                                spec_dependencies.insert(found->second.value);
                            }
                        }
                    }
                }
            }
            for (const auto& constraint : t.constraints) {
                native_type(constraint.lhs);
                native_type(constraint.rhs);
                if (constraint.bound) {
                    native_type(c.semantics.types.parameter(constraint.bound).type);
                }
            }
            for (const auto& argument : t.arguments) {
                if (argument.type) {
                    native_type(argument.type);
                } else {
                    append(argument.size.parameter
                               ? c.semantics.types.parameter(argument.size.parameter).display_name
                               : std::to_string(argument.size.value));
                }
            }
        };
        std::function<void(TypeId)> type;
        type = [&](TypeId id) {
            FingerprintDepth guard(depth);
            const auto& t = p.types.at(id.value);
            append(std::to_string(static_cast<int>(t.kind)));
            if (t.native) {
                native_type(t.native);
            }
            if (t.element) {
                type(t.element);
            }
            if (t.kind == TypeKind::Record) {
                const auto& record = p.records.at(t.aggregate);
                append(record.name);
                for (const auto& field : record.fields) {
                    append(field.name);
                    type(field.type);
                }
            }
            if (t.kind == TypeKind::Enum) {
                const auto& enumeration = p.enumerations.at(t.aggregate);
                append(enumeration.name);
                for (const auto& variant : enumeration.variants) {
                    append(variant.name);
                    type(variant.payload);
                }
            }
        };
        std::function<void(ExprId)> expression;
        expression = [&](ExprId id) {
            FingerprintDepth guard(depth);
            if (!id) {
                append("none");
                return;
            }
            const auto& e = p.expressions.at(id.value);
            append(std::to_string(static_cast<int>(e.kind)));
            type(e.type);
            append(std::string(spelling(e.op)));
            append(e.literal);
            append(e.kind == ExprKind::Size
                       ? c.semantics.types.parameter(sem::ParameterId{e.index}).display_name
                       : std::to_string(e.index));
            if (e.variable) {
                append(p.variables[e.variable.value].name);
                type(p.variables[e.variable.value].type);
            }
            if (e.function) {
                append(p.functions[e.function.value].name);
                spec_dependencies.insert(e.function.value);
            }
            for (auto argument : e.type_arguments) {
                append("type-argument");
                native_type(argument);
            }
            for (auto argument : e.arguments) {
                expression(argument);
            }
        };
        std::function<void(StmtId)> statement;
        statement = [&](StmtId id) {
            FingerprintDepth guard(depth);
            if (!id) {
                return;
            }
            const auto& s = p.statements.at(id.value);
            append(std::to_string(static_cast<int>(s.kind)));
            if (s.variable) {
                append(p.variables[s.variable.value].name);
                type(p.variables[s.variable.value].type);
            }
            expression(s.expression);
            for (auto invariant : s.invariants) {
                expression(invariant);
            }
            for (auto measure : s.decreases) {
                expression(measure);
            }
            for (auto child : s.children) {
                statement(child);
            }
        };
        auto function = [&](uint32_t id) {
            const auto& f = p.functions[id];
            append(f.name);
            append(std::to_string(static_cast<int>(f.mode)));
            append(f.partial ? "partial" : "total");
            type(f.result);
            if (f.executable) {
                const auto& native = c.semantics.functions[f.executable.value];
                append(native.unsafe ? "unsafe" : "safe");
                for (auto source : native.borrow_contract.sources) {
                    append("from");
                    append(std::to_string(source.input) + source.suffix());
                }
                if (!native.borrow_contract.components.empty() ||
                    native.borrow_contract.independent ||
                    !native.borrow_contract.referent_sources.empty() ||
                    !native.borrow_contract.lending_sources.empty()) {
                    append(native.borrow_contract.describe(
                        [](uint32_t source) { return std::to_string(source); }));
                }
                for (const auto& parameter : native.parameters) {
                    append(parameter.name);
                    append(parameter.label);
                    append(std::to_string(static_cast<int>(parameter.convention)));
                    native_type(parameter.type);
                }
                for (auto parameter : native.generics) {
                    const auto& g = c.semantics.types.parameter(parameter);
                    append(g.display_name);
                    append(std::to_string(g.size));
                    native_type(g.type);
                }
                for (const auto& constraint : native.constraints) {
                    native_type(constraint.lhs);
                    native_type(constraint.rhs);
                    if (constraint.bound) {
                        native_type(c.semantics.types.parameter(constraint.bound).type);
                    }
                }
            } else {
                for (size_t i = 0; i < f.parameters.size(); ++i) {
                    append(p.variables[f.parameters[i].value].name);
                    append(f.labels[i]);
                    type(p.variables[f.parameters[i].value].type);
                }
            }
            append("requires");
            for (auto clause : f.preconditions) {
                expression(clause);
            }
            append("ensures");
            for (auto clause : f.postconditions) {
                expression(clause);
            }
            if (!f.admissibility.empty()) {
                append("model-domain");
                for (auto clause : f.admissibility) {
                    expression(clause);
                }
            }
            append("modifies");
            for (auto clause : f.modifies) {
                expression(clause);
            }
            // A Lean-proved lemma is reviewed as such; its proof file is implementation.
            if (!f.lean_proof.empty()) {
                append("proof=lean");
            } else if (!f.external_proofs.empty()) {
                append("proof=external");
            }
            for (auto generic : f.generics) {
                append("generic");
                append(c.semantics.types.parameter(generic).display_name);
            }
            if (f.requirement) {
                append("requirement");
            }
            if (f.inherits) {
                append("inherits");
                append(p.functions[f.inherits.value].name);
                native_type(f.self_type);
                spec_dependencies.insert(f.inherits.value);
                for (auto [required, own] : f.inherited_generics) {
                    const auto& parameter = c.semantics.types.parameter(own);
                    append(parameter.size ? "inherits-size" : "inherits-type");
                    append(c.semantics.types.parameter(required).display_name);
                    append(parameter.display_name);
                }
            }
            // Decreasing measures are proof hints. The total/partial claim is protected.
            if (f.mode == Mode::Specification) {
                statement(f.body);
            }
        };
        function(root);
        seen_functions.insert(root);
        while (!spec_dependencies.empty()) {
            auto next = *spec_dependencies.begin();
            spec_dependencies.erase(spec_dependencies.begin());
            if (seen_functions.insert(next).second) {
                function(next);
            }
        }
        result[p.functions[root].name] = digest(canonical);
    }
    for (const auto& [id, instances] : p.staged_instances) {
        auto& group = result.at(p.functions[id].name);
        std::vector<std::string> members;
        for (auto instance : instances) {
            const auto& name = p.functions[instance.value].name;
            members.push_back(name + ":" + result.at(name));
        }
        std::sort(members.begin(), members.end());
        for (const auto& member : members) {
            group = digest(group + ":" + member);
        }
    }
    if (c.models) {
        for (const auto& refinement : c.models->refinements) {
            for (const auto& binding : refinement.bindings) {
                const auto& op = c.models->operations[binding.operation.value];
                const auto& executable = p.functions[binding.executable.value].name;
                result[executable] =
                    digest(result.at(executable) + ":model-binding-1:" + refinement.name + ":" +
                           result.at(p.functions[op.relation.value].name));
            }
        }
        auto fingerprint = [&](const std::string& name) {
            std::string canonical = "yugo-model-1:" + name;
            for (auto root : verification_roots(c, name)) {
                const auto& function = p.functions[root.value].name;
                canonical += ":" + function + ":" + result.at(function);
            }
            result[name] = digest(canonical);
        };
        for (size_t i = 1; i < c.models->models.size(); ++i) {
            fingerprint(c.models->models[i].name);
        }
        for (size_t i = 1; i < c.models->refinements.size(); ++i) {
            const auto& refinement = c.models->refinements[i];
            fingerprint(refinement.name);
            if (refinement.trace) {
                result[refinement.name] = digest(result.at(refinement.name) + ":finite-trace-1:" +
                                                 p.functions[refinement.trace.value].name);
            }
        }
    }
    return result;
}
namespace {
class ManifestReader {
    std::string_view text_;
    size_t position_ = 0;

  public:
    explicit ManifestReader(std::string_view text) : text_(text) {
        if (text.size() > 4 * 1024 * 1024) {
            throw std::runtime_error("manifest exceeds 4 MiB");
        }
    }
    void spaces() {
        while (position_ < text_.size() && (text_[position_] == ' ' || text_[position_] == '\n' ||
                                            text_[position_] == '\r' || text_[position_] == '\t')) {
            ++position_;
        }
    }
    bool accept(char ch) {
        spaces();
        if (position_ < text_.size() && text_[position_] == ch) {
            ++position_;
            return true;
        }
        return false;
    }
    void expect(char ch) {
        if (!accept(ch)) {
            throw std::runtime_error("invalid verification manifest");
        }
    }
    std::string string() {
        expect('"');
        std::string result;
        while (position_ < text_.size()) {
            char ch = text_[position_++];
            if (ch == '"') {
                return result;
            }
            if (static_cast<unsigned char>(ch) < 32) {
                break;
            }
            if (ch == '\\') {
                if (position_ == text_.size()) {
                    break;
                }
                ch = text_[position_++];
                if (ch != '"' && ch != '\\' && ch != '/') {
                    throw std::runtime_error("manifest keys must use canonical identifier strings");
                }
            }
            result += ch;
        }
        throw std::runtime_error("unterminated manifest string");
    }
    void key(std::string_view key) {
        if (string() != key) {
            throw std::runtime_error("unknown or reordered verification manifest field");
        }
        expect(':');
    }
    void end() {
        spaces();
        if (position_ != text_.size()) {
            throw std::runtime_error("trailing verification manifest content");
        }
    }
};
}
std::map<std::string, std::string> read_manifest(std::string_view text,
                                                 std::string_view environment) {
    ManifestReader reader(text);
    reader.expect('{');
    reader.key("schemaVersion");
    if (!reader.accept('2')) {
        reader.expect('1');
    }
    reader.expect(',');
    reader.key("environment");
    if (reader.string() != environment) {
        throw std::runtime_error(
            "manifest target, arithmetic, borrowing or trusted-model environment changed");
    }
    reader.expect(',');
    reader.key("roots");
    reader.expect('[');
    std::map<std::string, std::string> result;
    if (!reader.accept(']')) {
        do {
            reader.expect('{');
            reader.key("name");
            auto name = reader.string();
            reader.expect(',');
            reader.key("contract");
            auto hash = reader.string();
            reader.expect('}');
            if (hash.size() != 64 ||
                hash.find_first_not_of("0123456789abcdef") != std::string::npos ||
                !result.emplace(name, hash).second) {
                throw std::runtime_error("invalid or duplicate manifest root");
            }
        } while (reader.accept(','));
        reader.expect(']');
    }
    reader.expect('}');
    reader.end();
    if (result.empty()) {
        throw std::runtime_error("verification manifest has no required roots");
    }
    return result;
}
}

namespace yugo {
std::string verification_manifest(const Compilation& c, const std::vector<std::string>& roots) {
    if (!c.ok() || !c.options.borrow_check) {
        throw std::runtime_error("manifest requires successful compilation with borrow checking");
    }
    auto hashes = proof::contract_hashes(c);
    if (hashes.empty()) {
        throw std::runtime_error("verification manifest has no required roots");
    }
    for (const auto& root : roots) {
        if (!hashes.contains(root)) {
            throw std::runtime_error("unknown manifest root: " + root);
        }
    }
    std::string result = "{\"schemaVersion\":" + std::string(c.models ? "2" : "1") +
                         ",\"environment\":" + json_quote(proof::manifest_environment(c)) +
                         ",\"roots\":[";
    bool comma = false;
    for (const auto& [name, hash] : hashes) {
        auto function = c.proofs.names.find(name);
        if (roots.empty() ? function != c.proofs.names.end() &&
                                proof::library_function(c, function->second.value)
                          : std::find(roots.begin(), roots.end(), name) == roots.end()) {
            continue;
        }
        if (comma) {
            result += ',';
        }
        comma = true;
        result += "\n{\"name\":" + json_quote(name) + ",\"contract\":" + json_quote(hash) + "}";
    }
    return result + "\n]}\n";
}
std::string_view certificate_status_name(CertificateStatus status) {
    switch (status) {
    case CertificateStatus::NotRequested:
        return "not-requested";
    case CertificateStatus::NotApplicable:
        return "not-applicable";
    case CertificateStatus::Checked:
        return "checked";
    case CertificateStatus::Failed:
        return "failed";
    case CertificateStatus::Unsupported:
        return "unsupported";
    case CertificateStatus::ResourceLimit:
        return "resource-limit";
    case CertificateStatus::ToolError:
        return "tool-error";
    }
    return "unknown";
}
std::string verification_json(const VerificationReport& report, const Sources& sources) {
    bool cached = false, certificate_cached = false, lean_lemma = false;
    size_t obligations = 0, checked = 0, failed = 0;
    for (const auto& function : report.functions) {
        lean_lemma |= function.proof != "solver";
        for (const auto& obligation : function.obligations) {
            ++obligations;
            cached |= obligation.cached;
            certificate_cached |= obligation.certificate.cached;
            if (obligation.certificate.status == CertificateStatus::Checked) {
                ++checked;
            } else if (obligation.certificate.status != CertificateStatus::NotRequested &&
                       obligation.certificate.status != CertificateStatus::NotApplicable) {
                ++failed;
            }
        }
    }
    const bool all_checked = report.certify && obligations && checked == obligations;
    const bool lean = report.certify || lean_lemma;
    const auto backend = report.proof_backend.empty() ? std::string("lean") : report.proof_backend;
    std::string trust = all_checked ? backend + (report.native ? "-kernel+native" : "-kernel")
                        : lean      ? "solver+" + backend
                                    : "solver";
    std::string components = "\"frontend\",\"borrow-validation\",\"VC-generator\","
                             "\"primitive-models\"";
    if (!all_checked) {
        components += ",\"solver\"";
    }
    if (lean) {
        components += "," + json_quote(backend + "-statement-printer") + "," +
                      json_quote(backend + "-elaborator") + "," + json_quote(backend + "-kernel") +
                      "," + json_quote("yugo-" + backend + "-checker");
    }
    if (report.native) {
        components += ",\"lean-compiler\"";
    }
    if (cached || certificate_cached) {
        components += ",\"local-result-cache\"";
    }
    // Calls through `any P` trust every conforming type to meet the requirement contracts
    // (each function's `assumes`).
    if (std::any_of(report.functions.begin(), report.functions.end(),
                    [](const FunctionVerification& f) { return !f.assumptions.empty(); })) {
        components += ",\"dynamic-conformance\"";
    }
    auto span = [&](SourceSpan span) {
        auto location = span.file && span.file.value <= sources.size()
                            ? sources.file(span.file).name
                            : std::string{};
        return "{\"fileId\":" + std::to_string(span.file.value) +
               ",\"file\":" + json_quote(location) + ",\"begin\":" + std::to_string(span.begin) +
               ",\"end\":" + std::to_string(span.end) + "}";
    };
    auto execution = [&](const Execution& run) {
        return "{\"call\":" + json_quote(run.call) + ",\"outcome\":" + json_quote(run.outcome) +
               ",\"detail\":" + json_quote(run.detail) + ",\"span\":" + span(run.span) + "}";
    };
    std::string result =
        "{\"schemaVersion\":" + std::to_string(report.schema_version) +
        ",\"semantics\":" + json_quote(report.semantics_version) +
        ",\"trust\":" + json_quote(trust) + ",\"trustedComponents\":[" + components +
        "],\"solver\":" + json_quote(report.solver) + ",\"checker\":" + json_quote(report.checker) +
        ",\"certification\":{\"requested\":" + (report.certify ? "true" : "false") +
        ",\"native\":" + (report.native ? "true" : "false") +
        ",\"checked\":" + std::to_string(checked) + ",\"failed\":" + std::to_string(failed) +
        ",\"obligations\":" + std::to_string(obligations) +
        "},\"target\":" + json_quote(report.target) +
        ",\"overflowChecked\":" + (report.overflow_checked ? "true" : "false") +
        ",\"complete\":" + (report.complete ? "true" : "false") +
        ",\"error\":" + json_quote(report.error) +
        ",\"errorCode\":" + json_quote(report.ok() ? std::string() : report.error_code) +
        ",\"runs\":{\"count\":" + std::to_string(report.runs) +
        ",\"seed\":" + std::to_string(report.run_seed) + "},\"omitted\":[";
    for (size_t i = 0; i < report.omitted.size(); ++i) {
        if (i) {
            result += ',';
        }
        result += json_quote(report.omitted[i]);
    }
    result += "]";
    if (!report.proof_backend.empty()) {
        result += ",\"proofBackend\":" + json_quote(report.proof_backend);
    }
    result += ",\"unmarked\":[";
    for (size_t i = 0; i < report.unmarked.size(); ++i) {
        if (i) {
            result += ',';
        }
        result += json_quote(report.unmarked[i]);
    }
    result += "],\"functions\":[";
    for (size_t i = 0; i < report.functions.size(); ++i) {
        if (i) {
            result += ',';
        }
        const auto& f = report.functions[i];
        result +=
            "{\"name\":" + json_quote(f.name) + ",\"selected\":" + (f.selected ? "true" : "false") +
            ",\"contractHash\":" + json_quote(f.contract_hash) + ",\"span\":" + span(f.span) +
            ",\"claim\":" + json_quote(f.partial ? "partial-correctness" : "total-correctness") +
            ",\"proof\":" + json_quote(f.proof) +
            ",\"status\":" + json_quote(verification_status_name(f.status)) + ",\"dependencies\":[";
        for (size_t j = 0; j < f.dependencies.size(); ++j) {
            if (j) {
                result += ',';
            }
            result += json_quote(f.dependencies[j]);
        }
        result += "]";
        if (!f.bit_vector.empty()) {
            result += ",\"bitVectorEncoding\":" + json_quote(f.bit_vector);
        }
        if (!f.unchecked_reference.empty()) {
            result += ",\"uncheckedReference\":" + json_quote(f.unchecked_reference);
        }
        if (!f.assumptions.empty()) {
            result += ",\"assumes\":[";
            for (size_t j = 0; j < f.assumptions.size(); ++j) {
                result += (j ? "," : "") + json_quote(f.assumptions[j]);
            }
            result += "]";
        }
        if (!f.model.empty()) {
            result += ",\"model\":" + json_quote(f.model) +
                      ",\"operation\":" + json_quote(f.operation) +
                      ",\"refinement\":" + json_quote(f.refinement);
        }
        if (report.runs) {
            const auto& runs = f.runs;
            result += ",\"runs\":{\"requested\":" + std::to_string(runs.requested) +
                      ",\"passed\":" + std::to_string(runs.passed) +
                      ",\"failed\":" + std::to_string(runs.failed) +
                      ",\"inconclusive\":" + std::to_string(runs.inconclusive) +
                      ",\"untestable\":" + json_quote(runs.untestable) + ",\"failures\":[";
            for (size_t j = 0; j < runs.failures.size(); ++j) {
                result += (j ? "," : "") + execution(runs.failures[j]);
            }
            result += "]}";
        }
        result += ",\"obligations\":[";
        for (size_t j = 0; j < f.obligations.size(); ++j) {
            if (j) {
                result += ',';
            }
            const auto& o = f.obligations[j];
            result += "{\"id\":" + json_quote(o.id) + ",\"kind\":" + json_quote(o.kind) +
                      ",\"span\":" + span(o.span) + ",\"goal\":" + json_quote(o.goal) +
                      ",\"status\":" + json_quote(verification_status_name(o.status)) +
                      ",\"reason\":" + json_quote(o.reason) +
                      ",\"modelScope\":" + json_quote(o.model_scope) +
                      ",\"model\":" + json_quote(o.model) +
                      ",\"milliseconds\":" + std::to_string(o.milliseconds) +
                      ",\"replay\":" + json_quote(o.replay) +
                      ",\"cached\":" + (o.cached ? "true" : "false");
            if (!o.encoding.empty()) {
                result += ",\"encoding\":" + json_quote(o.encoding);
            }
            const auto& certificate = o.certificate;
            result += ",\"certificate\":{\"status\":" +
                      json_quote(certificate_status_name(certificate.status)) +
                      ",\"kind\":" + json_quote(certificate.kind) +
                      ",\"reason\":" + json_quote(certificate.reason) + ",\"axioms\":[";
            for (size_t k = 0; k < certificate.axioms.size(); ++k) {
                result += (k ? "," : "") + json_quote(certificate.axioms[k]);
            }
            result += "]";
            if (!report.proof_backend.empty()) {
                result +=
                    ",\"backend\":" + json_quote(certificate.backend.empty() ? report.proof_backend
                                                                             : certificate.backend);
            }
            if (!certificate.encoding.empty()) {
                result += ",\"encoding\":" + json_quote(certificate.encoding);
            }
            result += ",\"replay\":" + json_quote(certificate.replay) +
                      ",\"milliseconds\":" + std::to_string(certificate.milliseconds) +
                      ",\"cached\":" + (certificate.cached ? "true" : "false") + "},\"related\":[";
            for (size_t k = 0; k < o.related.size(); ++k) {
                if (k) {
                    result += ',';
                }
                result += "{\"span\":" + span(o.related[k].span) +
                          ",\"message\":" + json_quote(o.related[k].message) + "}";
            }
            result += "]";
            if (o.execution) {
                const auto& replay = *o.execution;
                result += ",\"execution\":{\"status\":" + json_quote(replay.status) +
                          ",\"hint\":" + json_quote(replay.hint) +
                          ",\"reason\":" + json_quote(replay.reason) +
                          ",\"run\":" + execution(replay.execution) +
                          ",\"test\":" + json_quote(replay.test) + "}";
            }
            result += "}";
        }
        result += "]}";
    }
    result += "],\"translation\":{\"functions\":[";
    for (size_t i = 0; i < report.translated.size(); ++i) {
        result += (i ? "," : "") + json_quote(report.translated[i]);
    }
    result += "],\"error\":" + json_quote(report.translation_error) + "},\"theorems\":[";
    for (size_t i = 0; i < report.theorems.size(); ++i) {
        const auto& t = report.theorems[i];
        result += std::string(i ? "," : "") + "{\"file\":" + json_quote(t.file) +
                  ",\"name\":" + json_quote(t.name) + ",\"digest\":" + json_quote(t.digest) +
                  ",\"status\":" + json_quote(certificate_status_name(t.certificate.status)) +
                  ",\"reason\":" + json_quote(t.certificate.reason) + ",\"axioms\":[";
        for (size_t k = 0; k < t.certificate.axioms.size(); ++k) {
            result += (k ? "," : "") + json_quote(t.certificate.axioms[k]);
        }
        result += "]";
        if (!t.goal.empty()) {
            result +=
                ",\"claim\":" + json_quote(t.certificate.kind) + ",\"goal\":" + json_quote(t.goal);
        }
        result += "}";
    }
    result += "]";
    if (report.schema_version >= 4 || !report.refinements.empty()) {
        result += ",\"refinements\":[";
        for (size_t i = 0; i < report.refinements.size(); ++i) {
            const auto& r = report.refinements[i];
            result += std::string(i ? "," : "") + "{\"name\":" + json_quote(r.name) +
                      ",\"claim\":" + json_quote(r.certificate.kind) +
                      ",\"executable\":" + json_quote(r.executable) +
                      ",\"model\":" + json_quote(r.model) +
                      ",\"operation\":" + json_quote(r.operation) +
                      ",\"goal\":" + json_quote(r.goal) + ",\"digest\":" + json_quote(r.digest) +
                      ",\"status\":" + json_quote(certificate_status_name(r.certificate.status)) +
                      ",\"reason\":" + json_quote(r.certificate.reason) + ",\"axioms\":[";
            for (size_t k = 0; k < r.certificate.axioms.size(); ++k) {
                result += (k ? "," : "") + json_quote(r.certificate.axioms[k]);
            }
            result += "]}";
        }
        result += "]";
    }
    (void)sources;
    return result + "}\n";
}
}
